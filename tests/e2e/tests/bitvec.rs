//! `BitVec w` at the boundary: `u8`..`u128` for 8 to 128 bits, `[u64; w/64]` for wider ones.
//! Arithmetic, shifts, comparisons and conversions of every width against Lean, values near
//! the boundaries, bit vectors inside structures, pairs, options, arrays and map keys, and a
//! leak check of every case.

use inlean::Nat;
use inlean_e2e::bitvec::*;
use std::collections::HashMap;
use std::fmt::Debug;
use std::fmt::Write as _;
use std::hash::Hash;
use std::path::PathBuf;
use std::process::Command;

/// SplitMix64, fixed seed.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

/// The Rust type of a `BitVec` of some width.
trait Word: Copy + PartialEq + Eq + Hash + Debug + 'static {
    const BITS: usize;
    /// The value whose limbs are these, reduced modulo 2^BITS.
    fn of_limbs(limbs: &[u64]) -> Self;
    fn to_nat(self) -> Nat;
}

macro_rules! narrow {
    ($($t:ty),*) => {$(
        impl Word for $t {
            const BITS: usize = <$t>::BITS as usize;
            fn of_limbs(limbs: &[u64]) -> $t {
                limbs.first().copied().unwrap_or(0) as $t
            }
            fn to_nat(self) -> Nat {
                Nat::from(self)
            }
        }
    )*};
}

narrow!(u8, u16, u32, u64);

impl Word for u128 {
    const BITS: usize = 128;
    fn of_limbs(limbs: &[u64]) -> u128 {
        (limbs.get(1).copied().unwrap_or(0) as u128) << 64 | limbs.first().copied().unwrap_or(0) as u128
    }
    fn to_nat(self) -> Nat {
        Nat::from(self)
    }
}

impl<const N: usize> Word for [u64; N] {
    const BITS: usize = 64 * N;
    fn of_limbs(limbs: &[u64]) -> [u64; N] {
        std::array::from_fn(|i| limbs.get(i).copied().unwrap_or(0))
    }
    fn to_nat(self) -> Nat {
        Nat::from(self)
    }
}

/// The value as a Lean term.
fn lean<W: Word>(x: W) -> String {
    format!("(BitVec.ofNat {} {})", W::BITS, x.to_nat())
}

fn show<W: Word>(x: W) -> String {
    x.to_nat().to_string()
}

fn show_all<W: Word>(xs: &[W]) -> String {
    xs.iter().map(|x| show(*x)).collect::<Vec<_>>().join(",")
}

/// Values near the edges of a width: zero, one, around 2^63 and 2^64, all ones, the top bit
/// alone, and random ones.
fn edges<W: Word>(rng: &mut Rng) -> Vec<W> {
    let bits = W::BITS;
    let limbs = bits.div_ceil(64);
    let mut out: Vec<Vec<u64>> = vec![vec![0], vec![1], vec![2], vec![(1 << 63) - 1], vec![1 << 63], vec![u64::MAX], vec![0, 1], vec![u64::MAX - 1]];
    out.push(vec![u64::MAX; limbs]);
    let mut minus_one = vec![u64::MAX; limbs];
    minus_one[0] -= 1;
    out.push(minus_one);
    let mut top = vec![0u64; limbs];
    top[(bits - 1) / 64] = 1 << ((bits - 1) % 64);
    out.push(top);
    for _ in 0..2 {
        out.push((0..limbs).map(|_| rng.next()).collect());
    }
    let mut seen = Vec::new();
    for limbs in out {
        let x = W::of_limbs(&limbs);
        if !seen.contains(&x) {
            seen.push(x);
        }
    }
    seen
}

struct Case {
    lean: String,
    rust: Box<dyn Fn() -> String>,
}

struct Exports<W> {
    name: u32,
    ops: fn(W, W, &Nat) -> Vec<W>,
    cmp: fn(W, W) -> (bool, (bool, (bool, (Nat, Nat)))),
    of_nat: fn(&Nat) -> W,
    id: fn(W) -> W,
    checked_add: fn(W, W) -> Option<W>,
}

fn width_cases<W: Word>(rng: &mut Rng, e: Exports<W>, out: &mut Vec<Case>) {
    let w = e.name;
    assert_eq!(W::BITS, w as usize);
    let values = edges::<W>(rng);
    let shifts: Vec<u64> = vec![0, 1, 7, 63, 64, 65, w as u64 - 1, w as u64, w as u64 + 1, 1000];
    let mut i = 0usize;
    for &a in &values {
        // Identity: the value crosses both ways unchanged.
        let id = e.id;
        out.push(Case { lean: format!("toString (id{w} {}).toNat", lean(a)), rust: Box::new(move || show(id(a))) });
        for &b in &values {
            let k = shifts[i % shifts.len()];
            i += 1;
            let ops = e.ops;
            out.push(Case {
                lean: format!("showAll (ops{w} {} {} {k})", lean(a), lean(b)),
                rust: Box::new(move || show_all(&ops(a, b, &Nat::from(k)))),
            });
            let cmp = e.cmp;
            out.push(Case {
                lean: format!("toString (cmp{w} {} {})", lean(a), lean(b)),
                rust: Box::new(move || {
                    let (lt, (eq, (le, (nat, sum)))) = cmp(a, b);
                    format!("({lt}, ({eq}, ({le}, ({nat}, {sum}))))")
                }),
            });
            let checked = e.checked_add;
            out.push(Case {
                lean: format!("match checkedAdd{w} {} {} with | some x => toString x.toNat | none => \"none\"", lean(a), lean(b)),
                rust: Box::new(move || checked(a, b).map_or("none".to_owned(), show)),
            });
        }
    }
    // `ofNat` reduces modulo 2^w: numbers below, at and far above it.
    let two_w = format!("{}", Nat::from_limbs(&{
        let mut l = vec![0u64; w as usize / 64 + 1];
        l[w as usize / 64] = 1 << (w % 64);
        l
    }));
    let mut naturals = vec!["0".to_owned(), "1".to_owned(), "9223372036854775808".to_owned(), "18446744073709551615".to_owned()];
    naturals.extend([format!("{two_w} - 1"), two_w.clone(), format!("{two_w} + 5"), format!("{two_w} * {two_w} + 3")]);
    naturals.push(format!("2 ^ 1000 + {}", rng.next()));
    for n in naturals {
        let of_nat = e.of_nat;
        let value: Nat = eval_nat(&n);
        out.push(Case { lean: format!("toString (ofNat{w} ({n})).toNat"), rust: Box::new(move || show(of_nat(&value))) });
    }
}

/// `f` of the runtime applied to two numbers.
fn nat_op(f: unsafe fn(inlean::__rt::Obj, inlean::__rt::Obj) -> inlean::__rt::Obj, a: &Nat, b: &Nat) -> Nat {
    unsafe { Nat::from_raw(f(a.as_raw(), b.as_raw())) }
}

/// A small arithmetic expression of the forms `width_cases` uses: `x`, `x - y`, `x + y`,
/// `x * y + c`, `2 ^ e + c`.
fn eval_nat(text: &str) -> Nat {
    use inlean::__rt::nat::{nat_add, nat_mul, nat_pow, nat_sub};
    let words: Vec<&str> = text.split_whitespace().collect();
    let n = |s: &str| s.parse::<Nat>().unwrap();
    match words.as_slice() {
        [x] => n(x),
        [x, "-", y] => nat_op(nat_sub, &n(x), &n(y)),
        [x, "+", y] => nat_op(nat_add, &n(x), &n(y)),
        [x, "*", y, "+", c] => nat_op(nat_add, &nat_op(nat_mul, &n(x), &n(y)), &n(c)),
        [x, "^", e, "+", c] => nat_op(nat_add, &nat_op(nat_pow, &n(x), &n(e)), &n(c)),
        _ => panic!("cannot evaluate {text}"),
    }
}

fn reg_lean(r: &Reg) -> String {
    format!(
        "({{ flags := {}, pc := {}, acc := {}, tag := {}, wide := {}, big := {} }} : Reg)",
        lean(r.flags),
        lean(r.pc),
        lean(r.acc),
        r.tag,
        lean(r.wide),
        lean(r.big)
    )
}

fn reg_show(r: &Reg) -> String {
    format!("{}/{}/{}/{}/{}/{}", show(r.flags), show(r.pc), show(r.acc), r.tag, show(r.wide), show(r.big))
}

fn sorted(mut xs: Vec<String>) -> String {
    xs.sort();
    format!("{{{}}}", xs.join(","))
}

fn compound_cases(rng: &mut Rng, out: &mut Vec<Case>) {
    // A structure built in Rust, stepped in Lean, read back field by field.
    let mut regs = vec![Reg { flags: 0, pc: 0, acc: [0; 4], tag: 0, wide: 0, big: [0; 8] }];
    regs.push(Reg { flags: u8::MAX, pc: u64::MAX, acc: [u64::MAX; 4], tag: u8::MAX, wide: u128::MAX, big: [u64::MAX; 8] });
    regs.push(Reg { flags: 0x80, pc: 1 << 63, acc: [0, 0, 0, 1 << 63], tag: 1, wide: 1 << 127, big: [0, 0, 0, 0, 0, 0, 0, 1 << 63] });
    for _ in 0..3 {
        regs.push(Reg {
            flags: rng.next() as u8,
            pc: rng.next(),
            acc: [rng.next(), rng.next(), rng.next(), rng.next()],
            tag: rng.next() as u8,
            wide: (rng.next() as u128) << 64 | rng.next() as u128,
            big: std::array::from_fn(|_| rng.next()),
        });
    }
    for r in &regs {
        let r2 = r.clone();
        out.push(Case { lean: format!("(regStep {}).show", reg_lean(r)), rust: Box::new(move || reg_show(&bv_reg_step(&r2))) });
        let r2 = r.clone();
        out.push(Case { lean: format!("regShow {}", reg_lean(r)), rust: Box::new(move || bv_reg_show(&r2)) });
    }
    for n in [0u64, 1, 255, 256, 1 << 40, u64::MAX] {
        out.push(Case { lean: format!("(regOf {n}).show"), rust: Box::new(move || reg_show(&bv_reg_of(&Nat::from(n)))) });
    }
    // Structures as map keys, both directions.
    let map: HashMap<Reg, Nat> = regs.iter().enumerate().map(|(i, r)| (r.clone(), Nat::from(i as u64 * 10))).collect();
    for probe in [regs[0].clone(), regs[3].clone(), Reg { tag: 77, ..regs[1].clone() }] {
        let lean_map = format!("(Std.HashMap.ofList [{}])", map.iter().map(|(k, v)| format!("({}, {v})", reg_lean(k))).collect::<Vec<_>>().join(", "));
        let (m, p) = (map.clone(), probe.clone());
        out.push(Case {
            lean: format!(
                "let r := regSet {lean_map} {}; sortedShow (r.1.toList.map (fun p => p.1.show ++ \"=\" ++ toString p.2)) ++ \";\" ++ toString r.2",
                reg_lean(&probe)
            ),
            rust: Box::new(move || {
                let (m2, found) = bv_reg_set(&m, &p);
                format!("{};{found}", sorted(m2.iter().map(|(k, v)| format!("{}={v}", reg_show(k))).collect()))
            }),
        });
    }

    // Pairs.
    for (a, b) in [(0u32, [0u64; 8]), (u32::MAX, [u64::MAX; 8]), (1 << 31, [1, 0, 0, 0, 0, 0, 0, 1 << 63]), (rng.next() as u32, std::array::from_fn(|_| rng.next()))] {
        out.push(Case {
            lean: format!("let r := swap ({}, {}); toString r.1.toNat ++ \",\" ++ toString r.2.toNat", lean(a), lean(b)),
            rust: Box::new(move || {
                let (x, y) = bv_swap((a, b));
                format!("{},{}", show(x), show(y))
            }),
        });
    }

    // Arrays, empty and long.
    for len in [0usize, 1, 3, 40] {
        let xs: Vec<[u64; 4]> = (0..len).map(|i| if i % 5 == 0 { [u64::MAX; 4] } else { [rng.next(), rng.next(), 0, rng.next()] }).collect();
        let lean_xs = format!("#[{}]", xs.iter().map(|x| lean(*x)).collect::<Vec<_>>().join(", "));
        out.push(Case {
            lean: format!("let r := sum256 {lean_xs}; toString r.1.toNat ++ \";\" ++ showAll r.2"),
            rust: Box::new(move || {
                let (sum, doubled) = bv_sum_256(&xs);
                format!("{};{}", show(sum), show_all(&doubled))
            }),
        });
    }

    // Options inside an array.
    let options: Vec<Option<u128>> = vec![None, Some(0), Some(u128::MAX), None, Some(1 << 64), Some((1 << 64) - 1), Some(1 << 63)];
    for len in [0usize, 1, 4, options.len()] {
        let xs = options[..len].to_vec();
        let lean_xs = format!("#[{}]", xs.iter().map(|x| x.map_or("none".to_owned(), |v| format!("some {}", lean(v)))).collect::<Vec<_>>().join(", "));
        out.push(Case { lean: format!("showAll (options128 {lean_xs})"), rust: Box::new(move || show_all(&bv_options_128(&xs))) });
    }

    // Maps keyed by 256-bit vectors, with 64-bit values.
    let mut keys: Vec<[u64; 4]> = vec![[0; 4], [1, 0, 0, 0], [u64::MAX; 4], [0, 0, 0, 1 << 63], [0, 1, 0, 0]];
    for _ in 0..20 {
        keys.push([rng.next(), rng.next(), rng.next(), rng.next()]);
    }
    for len in [0usize, 1, 5, keys.len()] {
        let map: HashMap<[u64; 4], u64> = keys[..len].iter().enumerate().map(|(i, k)| (*k, if i % 2 == 0 { u64::MAX - i as u64 } else { i as u64 })).collect();
        for (probe, value) in [([u64::MAX; 4], 7u64), ([9, 9, 9, 9], u64::MAX)] {
            let lean_map = format!("(Std.HashMap.ofList [{}])", map.iter().map(|(k, v)| format!("({}, {})", lean(*k), lean(*v))).collect::<Vec<_>>().join(", "));
            let m = map.clone();
            out.push(Case {
                lean: format!(
                    "let r := map256 {lean_map} {} {}; sortedShow (r.1.toList.map (fun p => toString p.1.toNat ++ \"=\" ++ toString p.2.toNat)) ++ \";\" ++ (match r.2.1 with | some v => toString v.toNat | none => \"none\") ++ \";\" ++ toString r.2.2",
                    lean(probe),
                    lean(value)
                ),
                rust: Box::new(move || {
                    let (m2, (found, total)) = bv_map_256(&m, probe, value);
                    format!(
                        "{};{};{total}",
                        sorted(m2.iter().map(|(k, v)| format!("{}={}", show(*k), show(*v))).collect()),
                        found.map_or("none".to_owned(), show)
                    )
                }),
            });
        }
    }
    // A map built in Lean, keyed by 8-bit vectors that wrap around.
    for n in [0u64, 1, 37, 300] {
        out.push(Case {
            lean: format!("sortedShow ((map8 {n}).toList.map (fun p => toString p.1.toNat ++ \"=\" ++ toString p.2.toNat))"),
            rust: Box::new(move || sorted(bv_map_8(&Nat::from(n)).iter().map(|(k, v)| format!("{}={}", show(*k), show(*v))).collect())),
        });
    }
}

fn cases() -> Vec<Case> {
    let mut rng = Rng(0xb17_7ec);
    let mut out = Vec::new();
    width_cases::<u8>(&mut rng, Exports { name: 8, ops: |a, b, k| bv_ops_8(a, b, k), cmp: bv_cmp_8, of_nat: |n| bv_of_nat_8(n), id: bv_id_8, checked_add: bv_checked_add_8 }, &mut out);
    width_cases::<u16>(&mut rng, Exports { name: 16, ops: |a, b, k| bv_ops_16(a, b, k), cmp: bv_cmp_16, of_nat: |n| bv_of_nat_16(n), id: bv_id_16, checked_add: bv_checked_add_16 }, &mut out);
    width_cases::<u32>(&mut rng, Exports { name: 32, ops: |a, b, k| bv_ops_32(a, b, k), cmp: bv_cmp_32, of_nat: |n| bv_of_nat_32(n), id: bv_id_32, checked_add: bv_checked_add_32 }, &mut out);
    width_cases::<u64>(&mut rng, Exports { name: 64, ops: |a, b, k| bv_ops_64(a, b, k), cmp: bv_cmp_64, of_nat: |n| bv_of_nat_64(n), id: bv_id_64, checked_add: bv_checked_add_64 }, &mut out);
    width_cases::<u128>(&mut rng, Exports { name: 128, ops: |a, b, k| bv_ops_128(a, b, k), cmp: bv_cmp_128, of_nat: |n| bv_of_nat_128(n), id: bv_id_128, checked_add: bv_checked_add_128 }, &mut out);
    width_cases::<[u64; 4]>(&mut rng, Exports { name: 256, ops: |a, b, k| bv_ops_256(a, b, k), cmp: bv_cmp_256, of_nat: |n| bv_of_nat_256(n), id: bv_id_256, checked_add: bv_checked_add_256 }, &mut out);
    width_cases::<[u64; 8]>(&mut rng, Exports { name: 512, ops: |a, b, k| bv_ops_512(a, b, k), cmp: bv_cmp_512, of_nat: |n| bv_of_nat_512(n), id: bv_id_512, checked_add: bv_checked_add_512 }, &mut out);
    compound_cases(&mut rng, &mut out);
    out
}

fn lean_binary() -> PathBuf {
    let toolchain = match std::env::var_os("INLEAN_LEAN_TOOLCHAIN") {
        Some(dir) => PathBuf::from(dir),
        None => inlean_codegen::lean::toolchain()
            .unwrap_or_else(|e| panic!("no Lean toolchain: INLEAN_LEAN_TOOLCHAIN is not set, and inlean-codegen has none: {e}")),
    };
    toolchain.join("bin").join("lean")
}

#[test]
fn bit_vectors_agree_with_lean_without_leaks() {
    let mut source = std::fs::read_to_string(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lean/bitvec.lean")).unwrap();
    source.push_str("\n-- Generated by tests/bitvec.rs\n");
    source.push_str("def showAll {w : Nat} (xs : Array (BitVec w)) : String := \",\".intercalate (xs.toList.map (fun x => toString x.toNat))\n");
    source.push_str("def sortedShow (xs : List String) : String := \"{\" ++ \",\".intercalate (xs.mergeSort (· ≤ ·)) ++ \"}\"\n");
    let cases = cases();
    for case in &cases {
        let _ = writeln!(source, "#eval IO.println (\"@@\\n\" ++ ({}))", case.lean);
    }
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("bitvec-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("Oracle.lean");
    std::fs::write(&file, &source).unwrap();
    let output = Command::new(lean_binary()).arg(&file).output().expect("cannot run lean");
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    assert!(output.status.success(), "lean failed on {}:\n{}", file.display(), stdout.lines().filter(|l| l.contains("error")).take(5).collect::<Vec<_>>().join("\n"));
    let _ = std::fs::remove_dir_all(&dir);
    let lean: Vec<&str> = stdout.split("@@\n").skip(1).map(|s| s.trim_end_matches('\n')).collect();
    assert_eq!(lean.len(), cases.len());
    let mut failures = Vec::new();
    for (i, (case, lean)) in cases.iter().zip(&lean).enumerate() {
        let rust = (case.rust)();
        if rust != *lean {
            failures.push(format!("case {i}: {}\n    Rust {}\n    Lean {}", &case.lean[..case.lean.len().min(200)], &rust[..rust.len().min(300)], &lean[..lean.len().min(300)]));
            continue;
        }
        let start = inlean::__rt::live_objects();
        let _ = (case.rust)();
        let leaked = inlean::__rt::live_objects() - start;
        if leaked != 0 {
            failures.push(format!("case {i}: {leaked} objects leaked: {}", &case.lean[..case.lean.len().min(200)]));
        }
    }
    assert!(failures.is_empty(), "{} failures of {}:\n{}", failures.len(), cases.len(), failures.iter().take(30).cloned().collect::<Vec<_>>().join("\n"));
}

/// The operations on the native widths against Rust's own wrapping arithmetic, without Lean.
#[test]
fn native_widths_match_wrapping_arithmetic() {
    fn check<T, W: Word>(values: &[T], ops: fn(T, T, &Nat) -> Vec<T>, bits: u32)
    where
        T: Copy + PartialEq + Debug + Into<u128>,
    {
        let mask = if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 };
        for &a in values {
            for &b in values {
                for k in [0u32, 1, bits - 1, bits, bits + 3] {
                    let r: Vec<u128> = ops(a, b, &Nat::from(k)).into_iter().map(Into::into).collect();
                    let (x, y) = (a.into(), b.into());
                    let expected = [
                        x.wrapping_add(y) & mask,
                        x.wrapping_sub(y) & mask,
                        x.wrapping_mul(y) & mask,
                        if k < bits { (x << k) & mask } else { 0 },
                        if k < bits { x >> k } else { 0 },
                        x.checked_div(y).unwrap_or(0),
                        x.checked_rem(y).unwrap_or(x),
                        x.wrapping_neg() & mask,
                        !x & mask,
                        x & y,
                        x | y,
                        x ^ y,
                    ];
                    assert_eq!(&r[..12], &expected[..], "{bits} bits: {x} {y} {k}");
                }
            }
        }
    }
    check::<u8, u8>(&[0, 1, 2, 0x7f, 0x80, 0xfe, 0xff], |a, b, k| bv_ops_8(a, b, k), 8);
    check::<u16, u16>(&[0, 1, 0x7fff, 0x8000, 0xffff], |a, b, k| bv_ops_16(a, b, k), 16);
    check::<u32, u32>(&[0, 1, 0x8000_0000, u32::MAX], |a, b, k| bv_ops_32(a, b, k), 32);
    check::<u64, u64>(&[0, 1, (1 << 63) - 1, 1 << 63, u64::MAX - 1, u64::MAX], |a, b, k| bv_ops_64(a, b, k), 64);
    check::<u128, u128>(&[0, 1, 1 << 63, (1 << 64) - 1, 1 << 64, 1 << 127, u128::MAX], |a, b, k| bv_ops_128(a, b, k), 128);
    // Values cross unchanged; comparisons are unsigned.
    for x in [0u64, 1, (1 << 63) - 1, 1 << 63, u64::MAX] {
        assert_eq!(bv_id_64(x), x);
        assert_eq!(bv_cmp_64(x, u64::MAX).0, x < u64::MAX);
    }
    assert_eq!(bv_id_256([u64::MAX; 4]), [u64::MAX; 4]);
    assert_eq!(bv_id_512([0, 0, 0, 0, 0, 0, 0, 1]), [0, 0, 0, 0, 0, 0, 0, 1]);
    assert_eq!(bv_checked_add_256([u64::MAX; 4], [1, 0, 0, 0]), None);
    assert_eq!(bv_checked_add_256([u64::MAX, 0, 0, 0], [1, 0, 0, 0]), Some([0, 1, 0, 0]));
    assert_eq!(bv_of_nat_256(&Nat::from_limbs(&[1, 2, 3, 4, 5])), [1, 2, 3, 4]);
}

/// The derives of a structure with bit vector fields.
#[test]
fn structures_with_bit_vectors_are_keys() {
    fn assert_key<T: Eq + Hash + Clone + Debug>() {}
    assert_key::<Reg>();
}

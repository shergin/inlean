//! `Inlean.UInt w` against its definition. Every operation of `Inlean.UInt` is defined by a
//! `BitVec` operation and runs as native code in the runtime (`uint.rs`); `lean/uint.lean`
//! exports each operation both ways, and this compares the two on edge values and thousands
//! of random ones at 8, 32, 64, 128, 256 and 512 bits, with a leak check of every call. The
//! `Inlean.UInt` side is also checked against Lean itself (the library with its `@[extern]`
//! attributes removed, so that Lean runs the definitions), against Rust's arithmetic at 64
//! bits, and with `Inlean.UInt` inside structures, options, arrays and map keys.

use inlean::Nat;
use inlean_e2e::uint::*;
use std::collections::HashMap;
use std::fmt::Debug;
use std::fmt::Write as _;
use std::hash::Hash;
use std::path::PathBuf;
use std::process::Command;

/// Xorshift64*, fixed seed.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
}

/// The Rust type of an `Inlean.UInt` (and a `BitVec`) of some width.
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

narrow!(u8, u32, u64);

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

/// A value at every width that crosses the boundary, and the value back at its own width
/// after passing through 100 bits.
type Resized<W> = (u8, (u32, (u64, (u128, ([u64; 4], ([u64; 8], W))))));

/// The exports of one width: each operation as `Inlean.UInt` and as `BitVec`.
struct Exports<W> {
    ops: fn(W, W, &Nat) -> Vec<W>,
    bops: fn(W, W, &Nat) -> Vec<W>,
    preds: fn(W, W) -> Vec<bool>,
    bpreds: fn(W, W) -> Vec<bool>,
    nats: fn(W, W) -> Vec<Nat>,
    bnats: fn(W, W) -> Vec<Nat>,
    checked: fn(W, W) -> Vec<Option<W>>,
    bchecked: fn(W, W) -> Vec<Option<W>>,
    mul_div: fn(W, W, W) -> Option<W>,
    bmul_div: fn(W, W, W) -> Option<W>,
    of_nat: fn(&Nat) -> W,
    bof_nat: fn(&Nat) -> W,
    resize: fn(W) -> Resized<W>,
    bresize: fn(W) -> Resized<W>,
    chain: fn(&[W]) -> (W, Option<W>),
    bchain: fn(&[W]) -> (W, Option<W>),
}

/// The exports of one width, by their names in the order of the fields of `Exports`.
macro_rules! exports {
    ($w:literal: $ops:ident, $bops:ident, $preds:ident, $bpreds:ident, $nats:ident, $bnats:ident, $checked:ident,
     $bchecked:ident, $mul_div:ident, $bmul_div:ident, $of_nat:ident, $bof_nat:ident, $resize:ident, $bresize:ident,
     $chain:ident, $bchain:ident) => {
        Exports {
            ops: |a, b, k| $ops(a, b, k),
            bops: |a, b, k| $bops(a, b, k),
            preds: |a, b| $preds(a, b),
            bpreds: |a, b| $bpreds(a, b),
            nats: |a, b| $nats(a, b),
            bnats: |a, b| $bnats(a, b),
            checked: |a, b| $checked(a, b),
            bchecked: |a, b| $bchecked(a, b),
            mul_div: |a, b, c| $mul_div(a, b, c),
            bmul_div: |a, b, c| $bmul_div(a, b, c),
            of_nat: |n| $of_nat(n),
            bof_nat: |n| $bof_nat(n),
            resize: |a| $resize(a),
            bresize: |a| $bresize(a),
            chain: |xs| $chain(xs),
            bchain: |xs| $bchain(xs),
        }
    };
}

/// 2^k.
fn pow2(k: usize) -> Nat {
    let mut limbs = vec![0u64; k / 64 + 1];
    limbs[k / 64] = 1 << (k % 64);
    Nat::from_limbs(&limbs)
}

/// Values near the edges of a width: zero, one, two, around 2^63 and 2^64, all ones, the top
/// bit alone and its neighbours, values whose middle limbs are zero, and two random ones.
/// Values that a narrow width cannot tell apart appear once.
fn edges<W: Word>(rng: &mut Rng) -> Vec<W> {
    let bits = W::BITS;
    let limbs = bits.div_ceil(64);
    let mut out: Vec<Vec<u64>> = vec![
        vec![0],
        vec![1],
        vec![2],
        vec![(1 << 63) - 1],
        vec![1 << 63],
        vec![u64::MAX - 1],
        vec![u64::MAX],
        vec![0, 1],
        vec![1, 1],
        vec![u64::MAX, 0, 0, 1],
        vec![1, 0, 0, 0, 0, 0, 0, 1],
        vec![0, 0, 1 << 63],
    ];
    out.push(vec![u64::MAX; limbs]);
    let mut minus_one = vec![u64::MAX; limbs];
    minus_one[0] -= 1;
    out.push(minus_one);
    let mut top = vec![0u64; limbs];
    top[(bits - 1) / 64] = 1 << ((bits - 1) % 64);
    out.push(top.clone());
    top[0] |= 1;
    out.push(top);
    let mut below_top = vec![u64::MAX; limbs];
    below_top[(bits - 1) / 64] = (1 << ((bits - 1) % 64)) - 1;
    out.push(below_top);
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

/// A random value of a random length, so that small ones (scalars in Lean) come up too.
fn random<W: Word>(rng: &mut Rng) -> W {
    let limbs = W::BITS.div_ceil(64);
    let len = 1 + (rng.next() as usize) % limbs;
    let mut out: Vec<u64> = (0..len).map(|_| rng.next()).collect();
    match rng.next() % 6 {
        0 => out[len - 1] >>= rng.next() % 64,
        1 if len > 2 => out[1] = 0,
        2 => out[0] = 0,
        _ => {}
    }
    W::of_limbs(&out)
}

/// The shift amounts for a width: around the limbs and the width, and numbers that do not
/// fit a word (and so are not scalars in Lean).
fn shifts(bits: usize) -> Vec<Nat> {
    let mut out: Vec<Nat> = [0usize, 1, 7, 63, 64, 65, 127, 128, bits - 1, bits, bits + 1, 2 * bits]
        .into_iter()
        .map(|k| Nat::from(k as u64))
        .collect();
    out.extend([Nat::from((1u64 << 62) + 3), Nat::from(u64::MAX), pow2(100)]);
    out
}

/// The `Inlean.UInt` and `BitVec` results of every operation on `a`, `b` (and `c` for
/// `mulDiv`) are equal, and computing them leaves no object alive.
fn agree<W: Word>(e: &Exports<W>, a: W, b: W, c: W, k: &Nat, failures: &mut Vec<String>) {
    let mut check = |what: &str, same: bool, detail: &dyn Fn() -> String| {
        if !same {
            failures.push(format!("{} bits, {what}: a = {}, b = {}, c = {}, k = {k}: {}", W::BITS, a.to_nat(), b.to_nat(), c.to_nat(), detail()));
        }
    };
    // `BitVec` shifts by computing the shifted number in full, which for a shift amount
    // of 2^62 or more does not fit in memory; `Inlean.UInt` clears the value at once. The
    // reference shifts instead by the smallest amount of at least the width that is the
    // same modulo 7, as `ops` also uses the amount modulo 7.
    let start = inlean::__rt::live_objects();
    let reference = match u64::try_from(&*k).ok().filter(|&k| k < 1 << 20) {
        Some(_) => k.clone(),
        None => {
            let residue = u64::try_from(&nat_mod(k, &Nat::from(7u8))).unwrap();
            let bits = W::BITS as u64;
            Nat::from(bits + (residue + 7 - bits % 7) % 7)
        }
    };
    let (u, v) = ((e.ops)(a, b, k), (e.bops)(a, b, &reference));
    check("ops", u == v, &|| format!("{u:?} against {v:?}"));
    let (u, v) = ((e.preds)(a, b), (e.bpreds)(a, b));
    check("predicates", u == v, &|| format!("{u:?} against {v:?}"));
    {
        // Numbers of 63 bits or more are objects: compared and freed before the leak check.
        let (u, v) = ((e.nats)(a, b), (e.bnats)(a, b));
        check("naturals", u == v, &|| format!("{u:?} against {v:?}"));
    }
    let (u, v) = ((e.checked)(a, b), (e.bchecked)(a, b));
    check("checked", u == v, &|| format!("{u:?} against {v:?}"));
    let (u, v) = ((e.mul_div)(a, b, c), (e.bmul_div)(a, b, c));
    check("mulDiv", u == v, &|| format!("{u:?} against {v:?}"));
    let leaked = inlean::__rt::live_objects() - start;
    check("leak", leaked == 0, &|| format!("{leaked} objects"));
}

/// Conversions of one value.
fn agree_one<W: Word>(e: &Exports<W>, a: W, failures: &mut Vec<String>) {
    let start = inlean::__rt::live_objects();
    let (u, v) = ((e.resize)(a), (e.bresize)(a));
    if u != v {
        failures.push(format!("{} bits, resize {}: {u:?} against {v:?}", W::BITS, a.to_nat()));
    }
    let n = a.to_nat();
    let (u, v) = ((e.of_nat)(&n), (e.bof_nat)(&n));
    if u != a || v != a {
        failures.push(format!("{} bits, ofNat of {n}: {u:?} and {v:?}", W::BITS));
    }
    drop(n);
    let leaked = inlean::__rt::live_objects() - start;
    if leaked != 0 {
        failures.push(format!("{} bits, conversions of {} leak {leaked} objects", W::BITS, a.to_nat()));
    }
}

fn width<W: Word>(e: Exports<W>, rng: &mut Rng) -> Vec<String> {
    let mut failures = Vec::new();
    let values = edges::<W>(rng);
    let shifts = shifts(W::BITS);
    let zero = W::of_limbs(&[]);
    // Every pair of edge values with every shift amount, and with each edge value as the
    // divisor of `mulDiv`.
    for &a in &values {
        agree_one(&e, a, &mut failures);
        for &b in &values {
            for (i, k) in shifts.iter().enumerate() {
                let c = values[i % values.len()];
                agree(&e, a, b, c, k, &mut failures);
            }
            for &c in &values {
                agree(&e, a, b, c, &shifts[0], &mut failures);
            }
        }
    }
    // Random values, with random shifts and divisors, zero among them.
    for i in 0..3000 {
        let (a, b) = (random::<W>(rng), random::<W>(rng));
        let c = match i % 10 {
            0 => zero,
            1 => W::of_limbs(&[1]),
            2 => a,
            _ => random::<W>(rng),
        };
        let k = Nat::from(rng.next() % (2 * W::BITS as u64 + 2));
        agree(&e, a, b, c, &k, &mut failures);
        if i % 10 == 0 {
            agree_one(&e, a, &mut failures);
        }
    }
    // `ofNat` of numbers far above the width: the result is the low bits.
    for len in [1usize, 2, 3, 4, 5, 8, 9, 16, 17] {
        let limbs: Vec<u64> = (0..len).map(|_| rng.next()).collect();
        let n = Nat::from_limbs(&limbs);
        let (u, v) = ((e.of_nat)(&n), (e.bof_nat)(&n));
        if u != W::of_limbs(&limbs) || v != u {
            failures.push(format!("{} bits, ofNat of {n}: {u:?} and {v:?}", W::BITS));
        }
    }
    // Loops in Lean over arrays of values, the results passing from one operation to the
    // next without crossing the boundary.
    for len in [0usize, 1, 2, 5, 40] {
        for round in 0..4 {
            let xs: Vec<W> = (0..len).map(|i| if (i + round) % 7 == 0 { values[i % values.len()] } else { random::<W>(rng) }).collect();
            let start = inlean::__rt::live_objects();
            let (u, v) = ((e.chain)(&xs), (e.bchain)(&xs));
            if u != v {
                failures.push(format!("{} bits, chain of {len}: {u:?} against {v:?}", W::BITS));
            }
            if inlean::__rt::live_objects() != start {
                failures.push(format!("{} bits, chain of {len} leaks", W::BITS));
            }
        }
    }
    failures
}

#[test]
fn uint_agrees_with_bit_vectors_without_leaks() {
    warm_up();
    let mut rng = Rng(0x0123_4567_89ab_cdef);
    let mut failures = Vec::new();
    failures.extend(width::<u8>(
        exports!(8: ui_ops_8, ui_bops_8, ui_preds_8, ui_bpreds_8, ui_nats_8, ui_bnats_8, ui_checked_8, ui_bchecked_8,
            ui_mul_div_8, ui_bmul_div_8, ui_of_nat_8, ui_bof_nat_8, ui_resize_8, ui_bresize_8, ui_chain_8, ui_bchain_8),
        &mut rng,
    ));
    failures.extend(width::<u32>(
        exports!(32: ui_ops_32, ui_bops_32, ui_preds_32, ui_bpreds_32, ui_nats_32, ui_bnats_32, ui_checked_32, ui_bchecked_32,
            ui_mul_div_32, ui_bmul_div_32, ui_of_nat_32, ui_bof_nat_32, ui_resize_32, ui_bresize_32, ui_chain_32, ui_bchain_32),
        &mut rng,
    ));
    failures.extend(width::<u64>(
        exports!(64: ui_ops_64, ui_bops_64, ui_preds_64, ui_bpreds_64, ui_nats_64, ui_bnats_64, ui_checked_64, ui_bchecked_64,
            ui_mul_div_64, ui_bmul_div_64, ui_of_nat_64, ui_bof_nat_64, ui_resize_64, ui_bresize_64, ui_chain_64, ui_bchain_64),
        &mut rng,
    ));
    failures.extend(width::<u128>(
        exports!(128: ui_ops_128, ui_bops_128, ui_preds_128, ui_bpreds_128, ui_nats_128, ui_bnats_128, ui_checked_128,
            ui_bchecked_128, ui_mul_div_128, ui_bmul_div_128, ui_of_nat_128, ui_bof_nat_128, ui_resize_128, ui_bresize_128,
            ui_chain_128, ui_bchain_128),
        &mut rng,
    ));
    failures.extend(width::<[u64; 4]>(
        exports!(256: ui_ops_256, ui_bops_256, ui_preds_256, ui_bpreds_256, ui_nats_256, ui_bnats_256, ui_checked_256,
            ui_bchecked_256, ui_mul_div_256, ui_bmul_div_256, ui_of_nat_256, ui_bof_nat_256, ui_resize_256, ui_bresize_256,
            ui_chain_256, ui_bchain_256),
        &mut rng,
    ));
    failures.extend(width::<[u64; 8]>(
        exports!(512: ui_ops_512, ui_bops_512, ui_preds_512, ui_bpreds_512, ui_nats_512, ui_bnats_512, ui_checked_512,
            ui_bchecked_512, ui_mul_div_512, ui_bmul_div_512, ui_of_nat_512, ui_bof_nat_512, ui_resize_512, ui_bresize_512,
            ui_chain_512, ui_bchain_512),
        &mut rng,
    ));
    assert!(failures.is_empty(), "{} failures:\n{}", failures.len(), failures.iter().take(30).cloned().collect::<Vec<_>>().join("\n"));
}

/// Calls every export once. A function's constants are created on its first call and then
/// persist, counted as live by the thread that created them; tests call this before they
/// count objects, so that only leaks show.
fn warm_up() {
    fn all<W: Word>(e: Exports<W>) {
        let (a, b) = (W::of_limbs(&[u64::MAX; 8]), W::of_limbs(&[3]));
        let k = Nat::from(5u8);
        let _ = ((e.ops)(a, b, &k), (e.bops)(a, b, &k), (e.preds)(a, b), (e.bpreds)(a, b), (e.nats)(a, b), (e.bnats)(a, b));
        let _ = ((e.checked)(a, b), (e.bchecked)(a, b), (e.mul_div)(a, b, b), (e.bmul_div)(a, b, b));
        let _ = ((e.of_nat)(&k), (e.bof_nat)(&k), (e.resize)(a), (e.bresize)(a), (e.chain)(&[a, b]), (e.bchain)(&[a, b]));
    }
    all::<u8>(exports!(8: ui_ops_8, ui_bops_8, ui_preds_8, ui_bpreds_8, ui_nats_8, ui_bnats_8, ui_checked_8, ui_bchecked_8,
        ui_mul_div_8, ui_bmul_div_8, ui_of_nat_8, ui_bof_nat_8, ui_resize_8, ui_bresize_8, ui_chain_8, ui_bchain_8));
    all::<u32>(exports!(32: ui_ops_32, ui_bops_32, ui_preds_32, ui_bpreds_32, ui_nats_32, ui_bnats_32, ui_checked_32, ui_bchecked_32,
        ui_mul_div_32, ui_bmul_div_32, ui_of_nat_32, ui_bof_nat_32, ui_resize_32, ui_bresize_32, ui_chain_32, ui_bchain_32));
    all::<u64>(exports!(64: ui_ops_64, ui_bops_64, ui_preds_64, ui_bpreds_64, ui_nats_64, ui_bnats_64, ui_checked_64, ui_bchecked_64,
        ui_mul_div_64, ui_bmul_div_64, ui_of_nat_64, ui_bof_nat_64, ui_resize_64, ui_bresize_64, ui_chain_64, ui_bchain_64));
    all::<u128>(exports!(128: ui_ops_128, ui_bops_128, ui_preds_128, ui_bpreds_128, ui_nats_128, ui_bnats_128, ui_checked_128,
        ui_bchecked_128, ui_mul_div_128, ui_bmul_div_128, ui_of_nat_128, ui_bof_nat_128, ui_resize_128, ui_bresize_128,
        ui_chain_128, ui_bchain_128));
    all::<[u64; 4]>(exports!(256: ui_ops_256, ui_bops_256, ui_preds_256, ui_bpreds_256, ui_nats_256, ui_bnats_256, ui_checked_256,
        ui_bchecked_256, ui_mul_div_256, ui_bmul_div_256, ui_of_nat_256, ui_bof_nat_256, ui_resize_256, ui_bresize_256,
        ui_chain_256, ui_bchain_256));
    all::<[u64; 8]>(exports!(512: ui_ops_512, ui_bops_512, ui_preds_512, ui_bpreds_512, ui_nats_512, ui_bnats_512, ui_checked_512,
        ui_bchecked_512, ui_mul_div_512, ui_bmul_div_512, ui_of_nat_512, ui_bof_nat_512, ui_resize_512, ui_bresize_512,
        ui_chain_512, ui_bchain_512));
    inside_other_types();
    use inlean_e2e::uint_proofs::*;
    let _ = (uip_native_out([1; 4], [1; 4], [1; 4]), uip_spend(1, 1), uip_share([1; 4], [1; 4], [1; 4]));
}

/// The cases the definitions single out, by value: division by zero, `mulDiv` with a zero
/// divisor, a quotient that does not fit and a product that does not fit while the
/// quotient does, and resizing both ways.
#[test]
fn defined_corner_cases() {
    const MAX: [u64; 4] = [u64::MAX; 4];
    const ZERO: [u64; 4] = [0; 4];
    const ONE: [u64; 4] = [1, 0, 0, 0];
    let top = [0, 0, 0, 1 << 63];
    warm_up();
    let start = inlean::__rt::live_objects();
    {
        // Division by zero is zero, and the remainder is the dividend.
        let ops = ui_ops_256(MAX, ZERO, &Nat::from(0u8));
        assert_eq!(ops[3], ZERO);
        assert_eq!(ops[4], MAX);
        let ops = ui_ops_256(top, ZERO, &Nat::from(0u8));
        assert_eq!((ops[3], ops[4]), (ZERO, top));
        assert_eq!(ui_checked_256(MAX, ZERO)[3], None);
        assert_eq!(ui_checked_256(ZERO, ZERO)[3], None);
        assert_eq!(ui_checked_256(MAX, ONE)[3], Some(MAX));

        // `mulDiv`: a zero divisor, a quotient that does not fit, and a product that does
        // not fit but a quotient that does.
        assert_eq!(ui_mul_div_256(MAX, MAX, ZERO), None);
        assert_eq!(ui_mul_div_256(ZERO, ZERO, ZERO), None);
        assert_eq!(ui_mul_div_256(MAX, [2, 0, 0, 0], ONE), None);
        assert_eq!(ui_mul_div_256(top, [2, 0, 0, 0], ONE), None);
        assert_eq!(ui_mul_div_256(top, [2, 0, 0, 0], [2, 0, 0, 0]), Some(top));
        assert_eq!(ui_mul_div_256(MAX, MAX, MAX), Some(MAX));
        assert_eq!(ui_mul_div_256(MAX, [3, 0, 0, 0], [6, 0, 0, 0]), Some([u64::MAX, u64::MAX, u64::MAX, u64::MAX >> 1]));
        assert_eq!(ui_mul_div_256(top, [4, 0, 0, 0], [8, 0, 0, 0]), Some([0, 0, 0, 1 << 62]));
        // (2^256 - 1)^2 / 2^255 = 2^257 - 4 + something below one: does not fit.
        assert_eq!(ui_mul_div_256(MAX, MAX, top), None);
        // (2^256 - 1)^2 / (2^256 - 2) is just above 2^256 - 1: does not fit.
        assert_eq!(ui_mul_div_256(MAX, MAX, [u64::MAX - 1, u64::MAX, u64::MAX, u64::MAX]), None);
        assert_eq!(ui_bmul_div_256(MAX, MAX, [u64::MAX - 1, u64::MAX, u64::MAX, u64::MAX]), None);
        // The wrapping product would give another answer.
        assert_eq!(ui_mul_div_64(u64::MAX, u64::MAX, u64::MAX), Some(u64::MAX));
        assert_eq!(ui_mul_div_64(1 << 40, 1 << 40, 1 << 20), Some(1 << 60));
        assert_eq!(ui_mul_div_8(200, 200, 255), Some(156));
        assert_eq!(ui_mul_div_8(200, 200, 156), None);

        // Resizing: narrowing keeps the low bits, widening keeps the value.
        let a = [0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210, 7, 1 << 63];
        let (r8, (r32, (r64, (r128, (r256, (r512, back)))))) = ui_resize_256(a);
        assert_eq!((r8, r32, r64), (0xef, 0x89ab_cdef, 0x0123_4567_89ab_cdef));
        assert_eq!(r128, 0xfedc_ba98_7654_3210_0123_4567_89ab_cdef);
        assert_eq!(r256, a);
        assert_eq!(r512, [a[0], a[1], a[2], a[3], 0, 0, 0, 0]);
        // Through 100 bits: the low 100 bits.
        assert_eq!(back, [a[0], a[1] & ((1 << 36) - 1), 0, 0]);
        let (r8, (_, (r64, (r128, (r256, (r512, back)))))) = ui_resize_8(0xa5);
        assert_eq!((r8, r64, r128, back), (0xa5, 0xa5, 0xa5, 0xa5));
        assert_eq!((r256, r512), ([0xa5, 0, 0, 0], [0xa5, 0, 0, 0, 0, 0, 0, 0]));
        let (_, (_, (_, (r128, (r256, _))))) = ui_resize_512([1, 2, 3, 4, 5, 6, 7, 8]);
        assert_eq!((r128, r256), (2u128 << 64 | 1, [1, 2, 3, 4]));

        // Shifts by the width and more clear the value; by huge amounts too.
        for k in [Nat::from(256u64), Nat::from(257u64), Nat::from(u64::MAX), pow2(100)] {
            let ops = ui_ops_256(MAX, ONE, &k);
            assert_eq!((ops[10], ops[11]), (ZERO, ZERO), "shift by {k}");
        }
        let ops = ui_ops_256(MAX, ONE, &Nat::from(255u64));
        assert_eq!((ops[10], ops[11]), (top, ONE));
    }
    assert_eq!(inlean::__rt::live_objects(), start);
}

/// At 64 bits against Rust's own arithmetic, with `u128` for the full products.
#[test]
fn sixty_four_bits_agree_with_rust() {
    let mut rng = Rng(0x64);
    let mut values = vec![0u64, 1, 2, 3, (1 << 32) - 1, 1 << 32, (1 << 63) - 1, 1 << 63, u64::MAX - 1, u64::MAX];
    for _ in 0..40 {
        values.push(rng.next() >> (rng.next() % 64));
    }
    warm_up();
    let start = inlean::__rt::live_objects();
    for &a in &values {
        for &b in &values {
            let k = rng.next() % 70;
            let ops = ui_ops_64(a, b, &Nat::from(k));
            let expected = [
                a.wrapping_add(b),
                a.wrapping_sub(b),
                a.wrapping_mul(b),
                a.checked_div(b).unwrap_or(0),
                a.checked_rem(b).unwrap_or(a),
                a & b,
                a | b,
                a ^ b,
                !a,
                a.wrapping_neg(),
                if k < 64 { a << k } else { 0 },
                if k < 64 { a >> k } else { 0 },
            ];
            assert_eq!(&ops[..12], &expected, "{a} {b} {k}");
            let preds = ui_preds_64(a, b);
            assert_eq!(&preds[..6], &[a.checked_add(b).is_none(), a.checked_mul(b).is_none(), a < b, a <= b, a == b, a > b]);
            assert_eq!(ui_checked_64(a, b), vec![a.checked_add(b), a.checked_sub(b), a.checked_mul(b), a.checked_div(b)]);
            let c = values[(a ^ b) as usize % values.len()];
            let expected = (a as u128 * b as u128).checked_div(c as u128).and_then(|q| u64::try_from(q).ok());
            assert_eq!(ui_mul_div_64(a, b, c), expected, "mulDiv {a} {b} {c}");
        }
    }
    assert_eq!(inlean::__rt::live_objects(), start);
}

/// Structures with `Inlean.UInt` fields, options, arrays and maps keyed by `Inlean.UInt`,
/// and the abbreviations `UInt128`, `UInt256` and `UInt512`.
#[test]
fn uint_inside_other_types() {
    warm_up();
    let start = inlean::__rt::live_objects();
    inside_other_types();
    assert_eq!(inlean::__rt::live_objects(), start);
}

fn inside_other_types() {
    // Literals at every width, through the abbreviations.
    let (wide, (sum, less)) = ui_literals([5, 0, 0, 0], 0);
    // 5 * (2^128 + 1)
    assert_eq!(wide, [5, 0, 5, 0, 0, 0, 0, 0]);
    assert_eq!(sum, [4, 0, 0, 0]);
    assert_eq!(less, u128::MAX);

    let account = Account {
        balance: [100, 0, 0, 1],
        nonce: u64::MAX,
        flags: 3,
        name: "alice".to_owned(),
        limit: Some(u128::MAX),
        history: vec![[1, 2, 3, 4, 5, 6, 7, 8]],
    };
    assert_eq!(ui_account_show(&account), format!("{}/18446744073709551615/3/alice/{}/{}", Nat::from(account.balance), u128::MAX, Nat::from(account.history[0])));
    let (next, paid) = ui_account_step(&account, [101, 0, 0, 0]);
    assert_eq!(paid, Some([u64::MAX, u64::MAX, u64::MAX, 0]));
    assert_eq!(next.balance, [u64::MAX, u64::MAX, u64::MAX, 0]);
    assert_eq!((next.nonce, next.flags, next.name.as_str(), next.limit), (0, 0x83, "alice!", Some(u128::MAX >> 1)));
    assert_eq!(next.history, vec![[1, 2, 3, 4, 5, 6, 7, 8], [100, 0, 0, 1, 101, 0, 0, 0]]);
    let (same, paid) = ui_account_step(&Account { limit: None, history: vec![], ..account.clone() }, [0, 0, 0, 2]);
    assert_eq!((paid, same.balance, same.limit), (None, account.balance, None));

    // Structures as map keys, both ways.
    let mut map: HashMap<Account, Nat> = HashMap::new();
    map.insert(account.clone(), Nat::from(7u8));
    map.insert(next.clone(), Nat::from(8u8));
    let (m, found) = ui_account_set(&map, &account);
    assert_eq!((m.len(), found), (2, Nat::from(7u8)));
    assert_eq!(m[&account], Nat::from(3u8));
    let (m, found) = ui_account_set(&map, &same);
    assert_eq!((m.len(), found), (3, Nat::from(0u8)));

    // Options in an array, and a sum that overflows.
    let xs = vec![None, Some(0), Some(u128::MAX), Some(1 << 64), None];
    let (filled, total) = ui_options(&xs, 9);
    assert_eq!(filled, vec![9, 0, u128::MAX, 1 << 64, 9]);
    assert_eq!(total, None);
    let (_, total) = ui_options(&[Some(1 << 127), Some((1 << 127) - 1)], 0);
    assert_eq!(total, Some(u128::MAX));
    let (_, total) = ui_options(&[Some(1 << 127), Some(1 << 127)], 0);
    assert_eq!(total, None);

    // A map keyed by 256-bit values.
    let mut rng = Rng(0x3a9);
    let keys: Vec<[u64; 4]> = (0..30).map(|i| if i < 3 { [i, 0, 0, i << 62] } else { random(&mut rng) }).collect();
    let map: HashMap<[u64; 4], u64> = keys.iter().enumerate().map(|(i, k)| (*k, i as u64 * 1000 + u64::MAX / 2)).collect();
    for (probe, value) in [(keys[0], 1u64), (keys[17], u64::MAX), ([9; 4], 5)] {
        let (m, (found, total)) = ui_map(&map, probe, value);
        let mut expected = map.clone();
        expected.insert(probe, value);
        assert_eq!(m, expected);
        assert_eq!(found, map.get(&probe).copied());
        let mut sum = Nat::from(0u8);
        for (k, v) in &map {
            sum = nat_add(&nat_add(&sum, &Nat::from(*k)), &Nat::from(*v));
        }
        assert_eq!(total, sum);
    }
}

fn nat_mod(a: &Nat, b: &Nat) -> Nat {
    unsafe { Nat::from_raw(inlean::__rt::nat::nat_mod(a.as_raw(), b.as_raw())) }
}

fn nat_add(a: &Nat, b: &Nat) -> Nat {
    unsafe { Nat::from_raw(inlean::__rt::nat::nat_add(a.as_raw(), b.as_raw())) }
}

/// The exported functions that the proofs in `uint_proofs` are about.
#[test]
fn proved_functions_run() {
    use inlean_e2e::uint_proofs::*;
    warm_up();
    let start = inlean::__rt::live_objects();
    {
        let n = |x: u64| [x, 0, 0, 0];
        // 1000 in, reserves 1_000_000 and 2_000_000: 1000 * 997 * 2e6 / (1e9 + 997000).
        let expected = 1000u128 * 997 * 2_000_000 / (1_000_000 * 1000 + 1000 * 997);
        assert_eq!(uip_native_out(n(1000), n(1_000_000), n(2_000_000)), Some(n(expected as u64)));
        // Overflow in the product, and a zero denominator.
        assert_eq!(uip_native_out([0, 0, 0, 1 << 60], n(1), n(1)), None);
        assert_eq!(uip_native_out(n(0), n(0), n(5)), None);
        assert_eq!(uip_spend(5, 7), None);
        assert_eq!(uip_spend(u128::MAX, 7), Some(u128::MAX - 7));
        // (2^256 - 1) * 3 / 4 = 3 * 2^254 - 1, with a product of 258 bits.
        assert_eq!(uip_share([u64::MAX; 4], n(3), n(4)), Some([u64::MAX, u64::MAX, u64::MAX, (3 << 62) - 1]));
        assert_eq!(uip_share(n(10), n(1), n(0)), None);
    }
    assert_eq!(inlean::__rt::live_objects(), start);
}

fn lean_binary() -> PathBuf {
    let toolchain = match std::env::var_os("INLEAN_LEAN_TOOLCHAIN") {
        Some(dir) => PathBuf::from(dir),
        None => inlean_codegen::lean::toolchain()
            .unwrap_or_else(|e| panic!("no Lean toolchain: INLEAN_LEAN_TOOLCHAIN is not set, and inlean-codegen has none: {e}")),
    };
    toolchain.join("bin").join("lean")
}

/// The library with its `@[extern]` attributes removed, so that Lean runs the definitions.
fn model_library() -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../crates/inlean-codegen/lean/Inlean.lean");
    let library = std::fs::read_to_string(&path).unwrap();
    let stripped: Vec<&str> = library.lines().filter(|l| !l.trim_start().starts_with("@[extern")).collect();
    assert!(stripped.iter().all(|l| !l.contains("inlean_uint_")), "an `@[extern]` attribute of `Inlean.UInt` is not on a line of its own");
    stripped.join("\n")
}

struct Case {
    lean: String,
    rust: Box<dyn Fn() -> String>,
}

fn show<W: Word>(x: W) -> String {
    x.to_nat().to_string()
}

fn show_option<W: Word>(x: Option<W>) -> String {
    x.map_or("none".to_owned(), show)
}

fn join<T>(xs: &[T], f: impl Fn(&T) -> String) -> String {
    xs.iter().map(f).collect::<Vec<_>>().join(",")
}

/// The value as a Lean term.
fn lean<W: Word>(x: W) -> String {
    format!("(UInt.ofNat {} {})", W::BITS, x.to_nat())
}

fn oracle_cases<W: Word>(e: Exports<W>, rng: &mut Rng, out: &mut Vec<Case>) {
    let w = W::BITS;
    let values = edges::<W>(rng);
    let shifts = shifts(w);
    let mut i = 0;
    for &a in &values {
        let resize = e.resize;
        out.push(Case {
            lean: format!("let r := uresize{w} {}; s!\"{{r.1}},{{r.2.1}},{{r.2.2.1}},{{r.2.2.2.1}},{{r.2.2.2.2.1}},{{r.2.2.2.2.2.1}},{{r.2.2.2.2.2.2}}\"", lean(a)),
            rust: Box::new(move || {
                let (a8, (a32, (a64, (a128, (a256, (a512, back)))))) = resize(a);
                format!("{},{},{},{},{},{},{}", show(a8), show(a32), show(a64), show(a128), show(a256), show(a512), show(back))
            }),
        });
        for &b in &values {
            // Lean's definitions cannot shift by the amounts that do not fit a word.
            let k = shifts[i % (shifts.len() - 3)].clone();
            let c = values[(i * 7) % values.len()];
            i += 1;
            let lean_k = k.to_string();
            let (ops, preds, nats, checked, mul_div) = (e.ops, e.preds, e.nats, e.checked, e.mul_div);
            let (la, lb, lc) = (lean(a), lean(b), lean(c));
            out.push(Case {
                lean: format!(
                    "showAll (uops{w} {la} {lb} {lean_k}) ++ \";\" ++ showBools (upreds{w} {la} {lb}) ++ \";\" ++ showNats (unats{w} {la} {lb}) ++ \";\" ++ showOpts (uchecked{w} {la} {lb}) ++ \";\" ++ showOpt (umulDiv{w} {la} {lb} {lc})"
                ),
                rust: Box::new(move || {
                    format!(
                        "{};{};{};{};{}",
                        join(&ops(a, b, &k), |x| show(*x)),
                        join(&preds(a, b), |x| x.to_string()),
                        join(&nats(a, b), |x| x.to_string()),
                        join(&checked(a, b), |x| show_option(*x)),
                        show_option(mul_div(a, b, c))
                    )
                }),
            });
        }
    }
    let xs: Vec<W> = (0..12).map(|i| if i % 4 == 0 { values[i % values.len()] } else { random::<W>(rng) }).collect();
    let chain = e.chain;
    out.push(Case {
        lean: format!("let r := uchain{w} #[{}]; showU r.1 ++ \";\" ++ showOpt r.2", xs.iter().map(|x| lean(*x)).collect::<Vec<_>>().join(", ")),
        rust: Box::new(move || {
            let (r, c) = chain(&xs);
            format!("{};{}", show(r), show_option(c))
        }),
    });
}

/// The `Inlean.UInt` functions of the fixture against Lean running their definitions.
#[test]
fn uint_agrees_with_lean() {
    let fixture = std::fs::read_to_string(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lean/uint.lean")).unwrap();
    let mut source = String::from("import Std.Data.HashMap\n");
    source.push_str(&model_library());
    source.push('\n');
    source.push_str(&fixture.lines().filter(|l| !l.starts_with("import ")).collect::<Vec<_>>().join("\n"));
    source.push_str(
        "\n-- Generated by tests/uint.rs\n\
         def showU {w : Nat} (x : UInt w) : String := toString x.toNat\n\
         def showOpt {w : Nat} (x : Option (UInt w)) : String := match x with | some v => showU v | none => \"none\"\n\
         def showAll {w : Nat} (xs : Array (UInt w)) : String := \",\".intercalate (xs.toList.map showU)\n\
         def showOpts {w : Nat} (xs : Array (Option (UInt w))) : String := \",\".intercalate (xs.toList.map showOpt)\n\
         def showBools (xs : Array Bool) : String := \",\".intercalate (xs.toList.map toString)\n\
         def showNats (xs : Array Nat) : String := \",\".intercalate (xs.toList.map toString)\n",
    );
    let mut rng = Rng(0x1ea7);
    let mut cases = Vec::new();
    oracle_cases::<u8>(exports!(8: ui_ops_8, ui_bops_8, ui_preds_8, ui_bpreds_8, ui_nats_8, ui_bnats_8, ui_checked_8, ui_bchecked_8,
        ui_mul_div_8, ui_bmul_div_8, ui_of_nat_8, ui_bof_nat_8, ui_resize_8, ui_bresize_8, ui_chain_8, ui_bchain_8), &mut rng, &mut cases);
    oracle_cases::<u32>(exports!(32: ui_ops_32, ui_bops_32, ui_preds_32, ui_bpreds_32, ui_nats_32, ui_bnats_32, ui_checked_32, ui_bchecked_32,
        ui_mul_div_32, ui_bmul_div_32, ui_of_nat_32, ui_bof_nat_32, ui_resize_32, ui_bresize_32, ui_chain_32, ui_bchain_32), &mut rng, &mut cases);
    oracle_cases::<u64>(exports!(64: ui_ops_64, ui_bops_64, ui_preds_64, ui_bpreds_64, ui_nats_64, ui_bnats_64, ui_checked_64, ui_bchecked_64,
        ui_mul_div_64, ui_bmul_div_64, ui_of_nat_64, ui_bof_nat_64, ui_resize_64, ui_bresize_64, ui_chain_64, ui_bchain_64), &mut rng, &mut cases);
    oracle_cases::<u128>(exports!(128: ui_ops_128, ui_bops_128, ui_preds_128, ui_bpreds_128, ui_nats_128, ui_bnats_128, ui_checked_128,
        ui_bchecked_128, ui_mul_div_128, ui_bmul_div_128, ui_of_nat_128, ui_bof_nat_128, ui_resize_128, ui_bresize_128,
        ui_chain_128, ui_bchain_128), &mut rng, &mut cases);
    oracle_cases::<[u64; 4]>(exports!(256: ui_ops_256, ui_bops_256, ui_preds_256, ui_bpreds_256, ui_nats_256, ui_bnats_256, ui_checked_256,
        ui_bchecked_256, ui_mul_div_256, ui_bmul_div_256, ui_of_nat_256, ui_bof_nat_256, ui_resize_256, ui_bresize_256,
        ui_chain_256, ui_bchain_256), &mut rng, &mut cases);
    oracle_cases::<[u64; 8]>(exports!(512: ui_ops_512, ui_bops_512, ui_preds_512, ui_bpreds_512, ui_nats_512, ui_bnats_512, ui_checked_512,
        ui_bchecked_512, ui_mul_div_512, ui_bmul_div_512, ui_of_nat_512, ui_bof_nat_512, ui_resize_512, ui_bresize_512,
        ui_chain_512, ui_bchain_512), &mut rng, &mut cases);
    for case in &cases {
        let _ = writeln!(source, "#eval IO.println (\"@@\\n\" ++ ({}))", case.lean);
    }
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("uint-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("Oracle.lean");
    std::fs::write(&file, &source).unwrap();
    let output = Command::new(lean_binary()).arg(&file).output().expect("cannot run lean");
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    assert!(
        output.status.success(),
        "lean failed on {} (the definitions, with `@[extern]` removed):\n{}",
        file.display(),
        stdout.lines().filter(|l| l.contains("error")).take(5).collect::<Vec<_>>().join("\n")
    );
    let _ = std::fs::remove_dir_all(&dir);
    let lean: Vec<&str> = stdout.split("@@\n").skip(1).map(|s| s.trim_end_matches('\n')).collect();
    assert_eq!(lean.len(), cases.len());
    let mut failures = Vec::new();
    warm_up();
    for (i, (case, lean)) in cases.iter().zip(&lean).enumerate() {
        let start = inlean::__rt::live_objects();
        let rust = (case.rust)();
        if rust != *lean {
            failures.push(format!("case {i}: {}\n    Rust {}\n    Lean {}", &case.lean[..case.lean.len().min(300)], &rust[..rust.len().min(400)], &lean[..lean.len().min(400)]));
        } else if inlean::__rt::live_objects() != start {
            failures.push(format!("case {i} leaks: {}", &case.lean[..case.lean.len().min(200)]));
        }
    }
    assert!(failures.is_empty(), "{} failures of {}:\n{}", failures.len(), cases.len(), failures.iter().take(20).cloned().collect::<Vec<_>>().join("\n"));
}


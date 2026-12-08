//! The `Nat` primitives against Lean itself: the same operations on the same numbers, in
//! one `lean` process with `#eval`, must print the same results.

use inlean_runtime::nat;
use inlean_runtime::{live_objects, Nat, Obj};
use std::fmt::Write as _;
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

fn pow2(k: u32) -> Nat {
    shl(&Nat::from(1u8), k as usize)
}

fn binop(f: unsafe fn(Obj, Obj) -> Obj, a: &Nat, b: &Nat) -> Nat {
    unsafe { Nat::from_raw(f(a.as_raw(), b.as_raw())) }
}

fn add(a: &Nat, b: &Nat) -> Nat {
    binop(nat::nat_add, a, b)
}

fn sub(a: &Nat, b: &Nat) -> Nat {
    binop(nat::nat_sub, a, b)
}

fn shl(a: &Nat, k: usize) -> Nat {
    binop(nat::nat_shiftl, a, &Nat::from(k))
}

/// A number with `bits` random bits (the top one set).
fn random_bits(rng: &mut Rng, bits: u32) -> Nat {
    if bits == 0 {
        return Nat::from(0u8);
    }
    let mut x = Nat::from(0u8);
    let mut remaining = bits;
    while remaining > 0 {
        let take = remaining.min(64);
        let chunk = if take == 64 { rng.next() } else { rng.next() & ((1u64 << take) - 1) };
        x = add(&shl(&x, take as usize), &Nat::from(chunk));
        remaining -= take;
    }
    // Set the top bit so that the size is what was asked for.
    binop(nat::nat_lor, &x, &pow2(bits - 1))
}

/// Numbers of mixed sizes: zero, small, around 2^63 and 2^64 (the edges of the
/// pointer-bits representation and of one limb), around 2^128, and a few hundred bits.
fn numbers(rng: &mut Rng) -> Vec<Nat> {
    let mut v: Vec<Nat> = Vec::new();
    for x in [0u64, 1, 2, 3, 7, 10, 255, 256, 1000, 65535, 65536, u32::MAX as u64, 1 << 32] {
        v.push(Nat::from(x));
    }
    for k in [63u32, 64, 65, 127, 128, 129, 192, 256, 300] {
        let p = pow2(k);
        for d in [0u8, 1, 2] {
            v.push(add(&p, &Nat::from(d)));
            v.push(sub(&p, &Nat::from(d)));
        }
    }
    v.push(Nat::from(u128::MAX));
    for bits in [5u32, 20, 40, 62, 63, 64, 65, 100, 128, 129, 200, 333, 450, 512] {
        v.push(random_bits(rng, bits));
        v.push(random_bits(rng, bits));
    }
    v
}

fn pairs() -> Vec<(Nat, Nat)> {
    let mut rng = Rng(2026);
    let nums = numbers(&mut rng);
    let mut out = Vec::new();
    // Every number against a spread of others, including itself and zero.
    for (i, a) in nums.iter().enumerate() {
        out.push((a.clone(), a.clone()));
        out.push((a.clone(), Nat::from(0u8)));
        for step in [1usize, 3, 7, 13, 29] {
            out.push((a.clone(), nums[(i * step + 5) % nums.len()].clone()));
        }
    }
    // Quotients with a known exact divisor, and multi-limb divisors close to the dividend.
    for _ in 0..40 {
        let bits_b = 65 + (rng.next() % 200) as u32;
        let b = random_bits(&mut rng, bits_b);
        let bits_q = 1 + (rng.next() % 200) as u32;
        let q = random_bits(&mut rng, bits_q);
        let bits_r = (rng.next() % bits_b as u64) as u32;
        let r = random_bits(&mut rng, bits_r);
        let a = add(&binop(nat::nat_mul, &b, &q), &r);
        out.push((a, b));
    }
    // Products of two small numbers on each side of 2^63 and 2^64: 2^63 - 1, 2^63, 2^63 + 1,
    // 2^64 - 1, 2^64 and 2^64 + 1.
    for (a, b) in [
        (7u64, 1_317_624_576_693_539_401u64),
        (1 << 31, 1 << 32),
        (3, 3_074_457_345_618_258_603),
        ((1 << 32) - 1, (1 << 32) + 1),
        (1 << 32, 1 << 32),
        (274_177, 67_280_421_310_721),
    ] {
        out.push((Nat::from(a), Nat::from(b)));
    }
    out
}

fn lean_binary() -> PathBuf {
    let toolchain = match std::env::var_os("INLEAN_LEAN_TOOLCHAIN") {
        Some(dir) => PathBuf::from(dir),
        None => inlean_codegen::lean::toolchain().unwrap_or_else(|e| {
            panic!(
                "no Lean toolchain: this test compares against Lean 4.36.0, but INLEAN_LEAN_TOOLCHAIN is not set, and \
                 inlean-codegen has none: {e}"
            )
        }),
    };
    let lean = toolchain.join("bin").join("lean");
    assert!(lean.exists(), "no Lean binary at {}", lean.display());
    lean
}

fn run_lean(source: &str, name: &str) -> String {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("Oracle.lean");
    std::fs::write(&file, source).unwrap();
    let output = Command::new(lean_binary()).arg(&file).env_remove("LEAN_PATH").output().expect("cannot run lean");
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    assert!(output.status.success(), "lean failed on {}:\n{stdout}\n{}", file.display(), String::from_utf8_lossy(&output.stderr));
    let _ = std::fs::remove_dir_all(&dir);
    stdout
}

const FIELDS: &[&str] = &[
    "add", "sub", "mul", "div", "mod", "land", "lor", "lxor", "shiftl", "shiftr", "pow", "log2", "dec_eq",
    "dec_lt", "dec_le", "succ", "pred", "uint8_of_nat", "uint16_of_nat", "uint32_of_nat", "uint64_of_nat",
    "usize_of_nat", "int8_of_nat", "int16_of_nat", "int32_of_nat", "int64_of_nat", "isize_of_nat", "float_of_nat",
    "div_exact",
];

/// What Rust computes for one pair, in the order of `FIELDS`; a field whose computation
/// panics reads `PANIC`.
fn rust_row(a: &Nat, b: &Nat) -> Vec<String> {
    (0..FIELDS.len())
        .map(|i| {
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| rust_field(a, b, i))).unwrap_or_else(|_| "PANIC".to_owned())
        })
        .collect()
}

fn rust_field(a: &Nat, b: &Nat, i: usize) -> String {
    rust_fields(a, b, i).swap_remove(0)
}

/// Field `i` only (the others are not computed), as a one-element vector.
fn rust_fields(a: &Nat, b: &Nat, i: usize) -> Vec<String> {
    let shift = binop(nat::nat_mod, b, &Nat::from(300u32));
    let exponent = binop(nat::nat_mod, b, &Nat::from(20u32));
    let bit = |x: u8| if x != 0 { "true".to_owned() } else { "false".to_owned() };
    let un = |f: unsafe fn(Obj) -> Obj| unsafe { Nat::from_raw(f(a.as_raw())) }.to_string();
    // `div_exact` needs a divisor: a * (b + 1) / (b + 1).
    let b1 = add(b, &Nat::from(1u8));
    let ab1 = binop(nat::nat_mul, a, &b1);
    vec![unsafe {
        match i {
            0 => add(a, b).to_string(),
            1 => sub(a, b).to_string(),
            2 => binop(nat::nat_mul, a, b).to_string(),
            3 => binop(nat::nat_div, a, b).to_string(),
            4 => binop(nat::nat_mod, a, b).to_string(),
            5 => binop(nat::nat_land, a, b).to_string(),
            6 => binop(nat::nat_lor, a, b).to_string(),
            7 => binop(nat::nat_lxor, a, b).to_string(),
            8 => binop(nat::nat_shiftl, a, &shift).to_string(),
            9 => binop(nat::nat_shiftr, a, &shift).to_string(),
            10 => binop(nat::nat_pow, a, &exponent).to_string(),
            11 => un(nat::nat_log2),
            12 => bit(nat::nat_dec_eq(a.as_raw(), b.as_raw())),
            13 => bit(nat::nat_dec_lt(a.as_raw(), b.as_raw())),
            14 => bit(nat::nat_dec_le(a.as_raw(), b.as_raw())),
            15 => un(nat::nat_succ),
            16 => un(nat::nat_pred),
            17 => nat::uint8_of_nat(a.as_raw()).to_string(),
            18 => nat::uint16_of_nat(a.as_raw()).to_string(),
            19 => nat::uint32_of_nat(a.as_raw()).to_string(),
            20 => nat::uint64_of_nat(a.as_raw()).to_string(),
            21 => nat::usize_of_nat(a.as_raw()).to_string(),
            22 => (nat::int8_of_nat(a.as_raw()) as i8).to_string(),
            23 => (nat::int16_of_nat(a.as_raw()) as i16).to_string(),
            24 => (nat::int32_of_nat(a.as_raw()) as i32).to_string(),
            25 => (nat::int64_of_nat(a.as_raw()) as i64).to_string(),
            26 => (nat::isize_of_nat(a.as_raw()) as isize).to_string(),
            27 => nat::float_of_nat(a.as_raw()).to_bits().to_string(),
            28 => binop(nat::nat_div_exact, &ab1, &b1).to_string(),
            _ => unreachable!(),
        }
    }]
}

#[test]
fn nat_primitives_agree_with_lean() {
    let start = live_objects();
    let pairs = pairs();
    let rows: Vec<String> = pairs.iter().map(|(a, b)| format!("{a},{b}")).collect();
    let mut source = String::new();
    let _ = writeln!(source, "#eval show IO Unit from do");
    let _ = writeln!(source, "  for row in \"{}\".splitOn \";\" do", rows.join(";"));
    let _ = writeln!(source, "    let ns := (row.splitOn \",\").map String.toNat!");
    let _ = writeln!(source, "    let a := ns[0]!");
    let _ = writeln!(source, "    let b := ns[1]!");
    let _ = writeln!(source, "    let s := b % 300");
    let _ = writeln!(source, "    let e := b % 20");
    let _ = writeln!(source, "    let fields : List String := [");
    let exprs = [
        "toString (a + b)",
        "toString (a - b)",
        "toString (a * b)",
        "toString (a / b)",
        "toString (a % b)",
        "toString (a &&& b)",
        "toString (a ||| b)",
        "toString (a ^^^ b)",
        "toString (a <<< s)",
        "toString (a >>> s)",
        "toString (a ^ e)",
        "toString (Nat.log2 a)",
        "toString (decide (a = b))",
        "toString (decide (a < b))",
        "toString (decide (a <= b))",
        "toString (a.succ)",
        "toString (a.pred)",
        "toString a.toUInt8",
        "toString a.toUInt16",
        "toString a.toUInt32",
        "toString a.toUInt64",
        "toString a.toUSize",
        "toString (Int8.ofNat a)",
        "toString (Int16.ofNat a)",
        "toString (Int32.ofNat a)",
        "toString (Int64.ofNat a)",
        "toString (ISize.ofNat a)",
        "toString (Float.ofNat a).toBits",
        "toString (a * (b + 1) / (b + 1))",
    ];
    assert_eq!(exprs.len(), FIELDS.len());
    let _ = writeln!(source, "      {}]", exprs.join(",\n      "));
    let _ = writeln!(source, "    IO.println (\" \".intercalate fields)");
    let stdout = run_lean(&source, "nat-oracle");
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines.len(), pairs.len(), "lean printed {} lines for {} pairs:\n{stdout}", lines.len(), pairs.len());

    // Each pair runs on its own thread with a deadline, so that a primitive that does not
    // terminate shows up as `TIMEOUT` instead of hanging the test.
    let texts: Vec<(String, String)> = pairs.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect();
    drop(pairs);
    assert_eq!(live_objects(), start, "objects leaked while making the inputs");
    let mut leaked = 0;
    let mut rust_rows = Vec::new();
    for (a, b) in &texts {
        let (tx, rx) = std::sync::mpsc::channel();
        let (a, b) = (a.clone(), b.clone());
        std::thread::spawn(move || {
            let start = live_objects();
            let row = {
                let (a, b): (Nat, Nat) = (a.parse().unwrap(), b.parse().unwrap());
                rust_row(&a, &b)
            };
            let _ = tx.send((row, live_objects() - start));
        });
        match rx.recv_timeout(std::time::Duration::from_secs(2)) {
            Ok((row, leak)) => {
                leaked += leak;
                rust_rows.push(row);
            }
            Err(_) => rust_rows.push(vec!["TIMEOUT".to_owned(); FIELDS.len()]),
        }
    }
    let mut failures = Vec::new();
    let mut checked = 0;
    for (((a, b), line), rust) in texts.iter().zip(&lines).zip(rust_rows) {
        let lean: Vec<&str> = line.split(' ').collect();
        for ((field, l), r) in FIELDS.iter().zip(&lean).zip(&rust) {
            checked += 1;
            if l != r {
                failures.push(format!("{field}({a}, {b}): Rust {r}, Lean {l}"));
            }
        }
    }
    eprintln!("checked {checked} results for {} pairs against Lean", texts.len());
    assert!(failures.is_empty(), "{} disagreements with Lean:\n{}", failures.len(), failures.iter().take(40).cloned().collect::<Vec<_>>().join("\n"));
    assert_eq!(leaked, 0, "objects leaked by the Nat primitives");
}

/// Right shifts by whole amounts, which the test above keeps below 300, and `u64` and `usize`
/// to `Nat` and back, against Lean. A shift of 2^32 or 2^32 + 1 is 0 or 1 in a `u32`.
#[test]
fn far_shifts_and_words_agree_with_lean() {
    let numbers = numbers(&mut Rng(2026));
    let mut shifts: Vec<Nat> = [0u64, 1, 62, 63, 64, 65, 127, 128, 1 << 32, (1 << 32) + 1].map(Nat::from).into();
    for k in [33u32, 63, 64] {
        shifts.extend([sub(&pow2(k), &Nat::from(1u8)), pow2(k)]);
    }
    let list = |v: &[Nat]| v.iter().map(Nat::to_string).collect::<Vec<_>>().join(",");
    let source = format!(
        "#eval show IO Unit from do\n  let shifts := (\"{}\".splitOn \",\").map String.toNat!\n  for a in (\"{}\".splitOn \",\").map String.toNat! do\n    \
         IO.println s!\"{{a.toUInt64.toNat}} {{a.toUSize.toNat}} {{shifts.map (a >>> ·)}}\"\n",
        list(&shifts),
        list(&numbers)
    );
    let stdout = run_lean(&source, "far-shifts");
    assert_eq!(stdout.lines().count(), numbers.len(), "{stdout}");
    for (a, lean) in numbers.iter().zip(stdout.lines()) {
        let (word, size) = unsafe {
            let (word, size) = (nat::uint64_of_nat(a.as_raw()), nat::usize_of_nat(a.as_raw()));
            (Nat::from_raw(nat::uint64_to_nat(word)), Nat::from_raw(nat::usize_to_nat(size)))
        };
        let shifted: Vec<String> = shifts.iter().map(|b| binop(nat::nat_shiftr, a, b).to_string()).collect();
        assert_eq!(format!("{word} {size} [{}]", shifted.join(", ")), lean, "{a}");
    }
}

/// `float_of_nat` above 2^64 against Lean's `Float.ofNat`: round to nearest, ties to even,
/// at the edge of every rounding case, up to and beyond the largest finite double.
#[test]
fn float_of_nat_rounding_agrees_with_lean() {
    let mut cases: Vec<Nat> = Vec::new();
    for k in [53u32, 54, 63, 64, 65, 100, 127, 128, 200, 500, 1000, 1023, 1024, 1025, 1100] {
        let p = pow2(k);
        // The ulp at 2^k is 2^(k-52); probe half an ulp and its neighbours.
        let half = if k >= 53 { pow2(k - 53) } else { Nat::from(0u8) };
        let ulp = if k >= 52 { pow2(k - 52) } else { Nat::from(1u8) };
        cases.push(p.clone());
        cases.push(sub(&p, &Nat::from(1u8)));
        cases.push(add(&p, &Nat::from(1u8)));
        cases.push(add(&p, &half));
        cases.push(add(&add(&p, &half), &Nat::from(1u8)));
        cases.push(sub(&add(&p, &half), &Nat::from(1u8)));
        cases.push(add(&add(&p, &ulp), &half)); // tie with an odd mantissa: rounds up
        cases.push(sub(&p, &binop(nat::nat_div, &half, &Nat::from(2u8))));
    }
    // Just below and at the overflow threshold 2^1024 - 2^970 (half an ulp above f64::MAX).
    let threshold = sub(&pow2(1024), &pow2(970));
    cases.push(sub(&threshold, &Nat::from(1u8)));
    cases.push(threshold.clone());
    cases.push(add(&threshold, &Nat::from(1u8)));
    let mut rng = Rng(7);
    for _ in 0..100 {
        let bits = 65 + (rng.next() % 1000) as u32;
        cases.push(random_bits(&mut rng, bits));
    }
    let rows: Vec<String> = cases.iter().map(|a| a.to_string()).collect();
    let source = format!(
        "#eval show IO Unit from do\n  for row in \"{}\".splitOn \";\" do\n    IO.println (toString (Float.ofNat row.toNat!).toBits)\n",
        rows.join(";")
    );
    let stdout = run_lean(&source, "float-of-nat");
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines.len(), cases.len());
    let mut failures = Vec::new();
    for (a, lean) in cases.iter().zip(lines) {
        let rust = unsafe { nat::float_of_nat(a.as_raw()) };
        if rust.to_bits().to_string() != lean {
            let lean_value = f64::from_bits(lean.parse().unwrap());
            failures.push(format!("float_of_nat({a}) [{} bits]: Rust {rust:e}, Lean {lean_value:e}", a.to_string().len()));
        }
    }
    assert!(failures.is_empty(), "{} disagreements with Lean:\n{}", failures.len(), failures.join("\n"));
}

/// A remainder must be in canonical form: zero is the scalar zero, a small number is in the
/// pointer bits. Divisors whose top limb has its top bit set exercise the path where the
/// division does not normalize.
#[test]
fn remainders_are_canonical() {
    let x = pow2(127); // limbs [0, 2^63]: already normalized
    let r = binop(nat::nat_mod, &x, &x);
    assert_eq!(r, Nat::from(0u8), "2^127 % 2^127 must equal 0");
    assert_eq!(unsafe { nat::nat_dec_eq(r.as_raw(), Nat::from(0u8).as_raw()) }, 1);
    let y = add(&pow2(127), &Nat::from(5u8));
    let r = binop(nat::nat_mod, &y, &x);
    assert_eq!(r, Nat::from(5u8));
    assert_eq!(u64::try_from(&r), Ok(5));
}

/// `Nat.gcd` of two multi-limb numbers whose remainders cross the normalized-divisor case.
#[test]
fn gcd_terminates() {
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let cases = [
            ("170141183460469231731687303715884105728", "170141183460469231731687303715884105728", "170141183460469231731687303715884105728"),
            ("93273761520842639235353855801971267368793008328886545690072226438203490", "4626757416901545310939561953939586613984130032251239014555", "5"),
        ];
        for (a, b, expected) in cases {
            let r = std::panic::catch_unwind(|| binop(nat::nat_gcd, &a.parse().unwrap(), &b.parse().unwrap()).to_string());
            let _ = tx.send((a, b, r.map_err(|_| ()), expected));
        }
    });
    for _ in 0..2 {
        let (a, b, r, expected) = rx.recv_timeout(std::time::Duration::from_secs(10)).expect("Nat.gcd did not terminate within 10 s");
        assert_eq!(r.as_deref(), Ok(expected), "gcd({a}, {b})");
    }
}

/// `Nat.gcd` against Lean on the same pairs, on one worker thread with a deadline: a
/// non-terminating `gcd` fails the test instead of hanging it.
#[test]
fn gcd_agrees_with_lean() {
    let texts: Vec<(String, String)> = pairs().iter().map(|(a, b)| (a.to_string(), b.to_string())).collect();
    let rows: Vec<String> = texts.iter().map(|(a, b)| format!("{a},{b}")).collect();
    let source = format!(
        "#eval show IO Unit from do\n  for row in \"{}\".splitOn \";\" do\n    let ns := (row.splitOn \",\").map String.toNat!\n    IO.println (toString (Nat.gcd ns[0]! ns[1]!))\n",
        rows.join(";")
    );
    let stdout = run_lean(&source, "gcd-oracle");
    let lean: Vec<String> = stdout.lines().map(str::to_owned).collect();
    assert_eq!(lean.len(), texts.len());
    let (tx, rx) = std::sync::mpsc::channel();
    let work = texts.clone();
    std::thread::spawn(move || {
        for (a, b) in &work {
            let r = std::panic::catch_unwind(|| binop(nat::nat_gcd, &a.parse().unwrap(), &b.parse().unwrap()).to_string());
            if tx.send(r.unwrap_or_else(|_| "PANIC".to_owned())).is_err() {
                return;
            }
        }
    });
    let mut failures = Vec::new();
    for ((a, b), lean) in texts.iter().zip(&lean) {
        match rx.recv_timeout(std::time::Duration::from_secs(5)) {
            Ok(rust) if &rust == lean => {}
            Ok(rust) => failures.push(format!("gcd({a}, {b}): Rust {rust}, Lean {lean}")),
            Err(_) => {
                failures.push(format!("gcd({a}, {b}): did not terminate within 5 s (Lean {lean}); later pairs not checked"));
                break;
            }
        }
    }
    assert!(failures.is_empty(), "{} disagreements with Lean:\n{}", failures.len(), failures.iter().take(20).cloned().collect::<Vec<_>>().join("\n"));
}

//! Differential test: the Rust translation of `lean/diff.lean` and `lean/math.lean` against
//! Lean itself. Floats are compared bit for bit (any NaN equals any NaN).
//!
//! For every case, the inputs are run through the generated Rust function and, in one
//! `lean` process, through the same Lean definition with `#eval`. Lean is the oracle: a
//! disagreement is a bug in the translation or the runtime, never in this test.

use inlean_e2e::diff::*;
use inlean_e2e::math::*;
use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::Command;

// ---------------------------------------------------------------------------------------
// Values on both sides
// ---------------------------------------------------------------------------------------

trait Val: Copy + std::fmt::Debug {
    /// The value's bits as a natural number, which is how inputs are passed to Lean: long
    /// lists of typed literals take Lean far too long to elaborate.
    fn nat(self) -> String;
    /// Lean code converting the `Nat` named `n` back to the value.
    fn of_nat(n: &str) -> String;
    /// The value as the Lean side prints it (see `show_expr`).
    fn show(self) -> String;
    /// Lean code printing `e` in the format of `show`.
    fn show_expr(e: &str) -> String {
        format!("toString ({e})")
    }
}

macro_rules! int_val {
    ($($t:ty, $u:ty => $of_nat:literal),*) => {$(
        impl Val for $t {
            fn nat(self) -> String { (self as $u).to_string() }
            fn of_nat(n: &str) -> String { format!($of_nat, n = n) }
            fn show(self) -> String { self.to_string() }
        }
    )*};
}

// `IntN.ofNat` reduces modulo 2^N, so the unsigned bits come back as the signed value.
int_val!(u8, u8 => "{n}.toUInt8", u16, u16 => "{n}.toUInt16", u32, u32 => "{n}.toUInt32",
         u64, u64 => "{n}.toUInt64", usize, usize => "{n}.toUSize",
         i8, u8 => "Int8.ofNat {n}", i16, u16 => "Int16.ofNat {n}", i32, u32 => "Int32.ofNat {n}",
         i64, u64 => "Int64.ofNat {n}", isize, usize => "ISize.ofNat {n}");

impl Val for bool {
    fn nat(self) -> String {
        (self as u8).to_string()
    }
    fn of_nat(n: &str) -> String {
        format!("({n} != 0)")
    }
    fn show(self) -> String {
        self.to_string()
    }
}

impl Val for char {
    fn nat(self) -> String {
        (self as u32).to_string()
    }
    fn of_nat(n: &str) -> String {
        format!("Char.ofNat {n}")
    }
    fn show(self) -> String {
        (self as u32).to_string()
    }
    fn show_expr(e: &str) -> String {
        format!("toString ({e}).val")
    }
}

impl Val for f64 {
    fn nat(self) -> String {
        self.to_bits().to_string()
    }
    fn of_nat(n: &str) -> String {
        format!("Float.ofBits {n}.toUInt64")
    }
    fn show(self) -> String {
        if self.is_nan() { "nan".to_owned() } else { self.to_bits().to_string() }
    }
    fn show_expr(e: &str) -> String {
        format!("(let r := ({e}); if r.isNaN then \"nan\" else toString r.toBits)")
    }
}

impl Val for f32 {
    fn nat(self) -> String {
        self.to_bits().to_string()
    }
    fn of_nat(n: &str) -> String {
        format!("Float32.ofBits {n}.toUInt32")
    }
    fn show(self) -> String {
        if self.is_nan() { "nan".to_owned() } else { self.to_bits().to_string() }
    }
    fn show_expr(e: &str) -> String {
        format!("(let r := ({e}); if r.isNaN then \"nan\" else toString r.toBits)")
    }
}

// ---------------------------------------------------------------------------------------
// Inputs
// ---------------------------------------------------------------------------------------

/// SplitMix64: a fixed-seed generator, so failures reproduce.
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

trait Gen: Val {
    /// Boundary values worth testing for this type.
    fn edges() -> Vec<Self>;
    fn random(rng: &mut Rng) -> Self;
}

macro_rules! int_gen {
    ($($t:ty),*) => {$(
        impl Gen for $t {
            fn edges() -> Vec<Self> {
                let bits = <$t>::BITS as i128;
                let mut v: Vec<i128> = vec![0, 1, 2, 3, 7, 8, 9, 15, 16, 31, 32, 33, 63, 64, 65, 100, 127, 128, 255, 256];
                v.extend([-1, -2, -3, -7, -8, -9, -16, -32, -64, -128]);
                v.extend([bits - 1, bits, bits + 1, 2 * bits, -bits, -bits - 1]);
                v.extend([<$t>::MIN as i128, <$t>::MAX as i128, <$t>::MIN as i128 + 1, <$t>::MAX as i128 - 1]);
                let mut out: Vec<$t> = v.into_iter().filter_map(|x| <$t>::try_from(x).ok()).collect();
                out.sort();
                out.dedup();
                out
            }
            fn random(rng: &mut Rng) -> Self {
                // Mostly full-width values, sometimes small ones, so that shifts and
                // divisions by small numbers are well covered.
                let r = rng.next();
                match r % 4 {
                    0 => (rng.next() % 70) as $t,
                    1 => (rng.next() as i8) as $t,
                    _ => rng.next() as $t,
                }
            }
        }
    )*};
}

int_gen!(u8, u16, u32, u64, usize, i8, i16, i32, i64, isize);

impl Gen for bool {
    fn edges() -> Vec<Self> {
        vec![false, true]
    }
    fn random(rng: &mut Rng) -> Self {
        rng.next() % 2 == 0
    }
}

impl Gen for char {
    fn edges() -> Vec<Self> {
        vec!['\0', 'a', 'Z', '\u{7f}', '\u{ff}', '\u{d7ff}', '\u{e000}', '\u{ffff}', '\u{10000}', '\u{10ffff}']
    }
    fn random(rng: &mut Rng) -> Self {
        loop {
            let limit = if rng.next() % 2 == 0 { 0x80 } else { 0x11_0000 };
            if let Some(c) = char::from_u32((rng.next() % limit) as u32) {
                return c;
            }
        }
    }
}

impl Gen for f64 {
    fn edges() -> Vec<Self> {
        vec![
            0.0, -0.0, 1.0, -1.0, 0.5, -0.5, 1.5, -1.5, 2.5, 127.5, 128.0, -128.5, -129.0, 255.0, 255.5, 256.0,
            65535.5, 65536.0, 2147483647.5, 2147483648.0, -2147483648.5, -2147483649.0, 4294967295.5, 4294967296.0,
            9223372036854774784.0, 9223372036854775808.0, -9223372036854775808.0, -9223372036854777856.0,
            18446744073709549568.0, 18446744073709551616.0, 1e300, -1e300, f64::MAX, f64::MIN, f64::MIN_POSITIVE,
            5e-324, f64::EPSILON, f64::INFINITY, f64::NEG_INFINITY, f64::NAN,
        ]
    }
    fn random(rng: &mut Rng) -> Self {
        match rng.next() % 3 {
            0 => f64::from_bits(rng.next()),
            1 => (rng.next() as i64 as f64) / 1024.0,
            _ => (rng.next() % 2_000_000) as f64 / 7.0 - 100_000.0,
        }
    }
}

impl Gen for f32 {
    fn edges() -> Vec<Self> {
        vec![
            0.0, -0.0, 1.0, -1.0, 0.5, 1.5, 255.5, 256.0, 16777216.0, 16777217.0, 3.0e38, -3.0e38, f32::MAX,
            f32::MIN_POSITIVE, 1e-45, f32::INFINITY, f32::NEG_INFINITY, f32::NAN,
        ]
    }
    fn random(rng: &mut Rng) -> Self {
        match rng.next() % 2 {
            0 => f32::from_bits(rng.next() as u32),
            _ => (rng.next() % 2_000_000) as f32 / 7.0 - 100_000.0,
        }
    }
}

const RANDOM_INPUTS: usize = 250;

fn inputs1<A: Gen>(seed: u64) -> Vec<A> {
    let mut rng = Rng(seed);
    let mut v = A::edges();
    v.extend((0..RANDOM_INPUTS).map(|_| A::random(&mut rng)));
    v
}

fn inputs2<A: Gen, B: Gen>(seed: u64) -> Vec<(A, B)> {
    let mut rng = Rng(seed);
    let mut v = Vec::new();
    for a in A::edges() {
        for b in B::edges() {
            v.push((a, b));
        }
    }
    v.extend((0..RANDOM_INPUTS).map(|_| (A::random(&mut rng), B::random(&mut rng))));
    v
}

fn inputs3<A: Gen, B: Gen, C: Gen>(seed: u64) -> Vec<(A, B, C)> {
    let mut rng = Rng(seed);
    let (ea, eb, ec) = (A::edges(), B::edges(), C::edges());
    let mut v = Vec::new();
    // Edges of each argument with random others, then all-random triples.
    for a in &ea {
        v.push((*a, B::random(&mut rng), C::random(&mut rng)));
    }
    for b in &eb {
        v.push((A::random(&mut rng), *b, C::random(&mut rng)));
    }
    for c in &ec {
        v.push((A::random(&mut rng), B::random(&mut rng), *c));
    }
    for (i, a) in ea.iter().enumerate() {
        v.push((*a, eb[i % eb.len()], ec[(i * 7) % ec.len()]));
    }
    v.extend((0..RANDOM_INPUTS).map(|_| (A::random(&mut rng), B::random(&mut rng), C::random(&mut rng))));
    v
}

// ---------------------------------------------------------------------------------------
// Cases
// ---------------------------------------------------------------------------------------

struct Case {
    /// The Lean function.
    lean: &'static str,
    /// Lean code printing one line per input.
    eval: String,
    /// What Rust computed, one entry per input.
    rust: Vec<String>,
    /// The inputs, for messages.
    inputs: Vec<String>,
}

/// Lean code that prints `@@ lean`, then one line per input: `call` applied to the
/// arguments decoded with `decoders` from the comma-separated `Nat`s of `rows`.
fn eval_block<R: Val>(lean: &str, decoders: &[String], rows: Vec<String>) -> String {
    let names = ["a", "b", "c"];
    let mut s = String::new();
    let _ = writeln!(s, "#eval show IO Unit from do");
    let _ = writeln!(s, "  IO.println \"@@ {lean}\"");
    let _ = writeln!(s, "  for row in \"{}\".splitOn \";\" do", rows.join(";"));
    let _ = writeln!(s, "    let ns := (row.splitOn \",\").map String.toNat!");
    for (i, decode) in decoders.iter().enumerate() {
        let _ = writeln!(s, "    let {} := {decode}", names[i], decode = decode.replace("{n}", &format!("ns[{i}]!")));
    }
    let call = format!("{lean} {}", names[..decoders.len()].join(" "));
    let _ = writeln!(s, "    IO.println ({})", R::show_expr(&call));
    s
}

fn decoder<A: Val>() -> String {
    format!("({})", A::of_nat("({n})"))
}

fn case1<A: Val, R: Val>(lean: &'static str, f: fn(A) -> R, inputs: Vec<A>) -> Case {
    Case {
        lean,
        eval: eval_block::<R>(lean, &[decoder::<A>()], inputs.iter().map(|a| a.nat()).collect()),
        rust: inputs.iter().map(|a| f(*a).show()).collect(),
        inputs: inputs.iter().map(|a| format!("{a:?}")).collect(),
    }
}

fn case2<A: Val, B: Val, R: Val>(lean: &'static str, f: fn(A, B) -> R, inputs: Vec<(A, B)>) -> Case {
    Case {
        lean,
        eval: eval_block::<R>(
            lean,
            &[decoder::<A>(), decoder::<B>()],
            inputs.iter().map(|(a, b)| format!("{},{}", a.nat(), b.nat())).collect(),
        ),
        rust: inputs.iter().map(|(a, b)| f(*a, *b).show()).collect(),
        inputs: inputs.iter().map(|x| format!("{x:?}")).collect(),
    }
}

fn case3<A: Val, B: Val, C: Val, R: Val>(lean: &'static str, f: fn(A, B, C) -> R, inputs: Vec<(A, B, C)>) -> Case {
    Case {
        lean,
        eval: eval_block::<R>(
            lean,
            &[decoder::<A>(), decoder::<B>(), decoder::<C>()],
            inputs.iter().map(|(a, b, c)| format!("{},{},{}", a.nat(), b.nat(), c.nat())).collect(),
        ),
        rust: inputs.iter().map(|(a, b, c)| f(*a, *b, *c).show()).collect(),
        inputs: inputs.iter().map(|x| format!("{x:?}")).collect(),
    }
}

fn cases() -> Vec<Case> {
    let collatz_inputs: Vec<(u64, u32)> = {
        let mut rng = Rng(77);
        let mut v = vec![(0, 0), (1, 0), (2, 0), (3, 0), (27, 0), (97, 0), (871, 0), (27, 990), (27, 1000), (5, u32::MAX)];
        v.extend((0..RANDOM_INPUTS).map(|_| (rng.next() % 1_000_000, (rng.next() % 1100) as u32)));
        v
    };
    vec![
        case2("dU8Mix", d_u8_mix, inputs2(1)),
        case2("dU16Mix", d_u16_mix, inputs2(2)),
        case2("dU32Mix", d_u32_mix, inputs2(3)),
        case2("dU64Mix", d_u64_mix, inputs2(4)),
        case2("dUSizeMix", d_usize_mix, inputs2(5)),
        case2("dI8Mix", d_i8_mix, inputs2(6)),
        case2("dI16Mix", d_i16_mix, inputs2(7)),
        case2("dI32Mix", d_i32_mix, inputs2(8)),
        case2("dI64Mix", d_i64_mix, inputs2(9)),
        case2("dISizeMix", d_isize_mix, inputs2(10)),
        case2("dI32Div", d_i32_div, inputs2(11)),
        case2("dI32Mod", d_i32_mod, inputs2(12)),
        case2("dI8Shl", d_i8_shl, inputs2(13)),
        case2("dI8Shr", d_i8_shr, inputs2(14)),
        case2("dI64Shr", d_i64_shr, inputs2(15)),
        case2("dU64Shl", d_u64_shl, inputs2(16)),
        case1("dU32Log2", d_u32_log2, inputs1(17)),
        case3("dI16Cmp", d_i16_cmp, inputs3(18)),
        case3("dU64Between", d_u64_between, inputs3(19)),
        case1("dI64ToI8", d_i64_to_i8, inputs1(20)),
        case1("dI8ToI64", d_i8_to_i64, inputs1(21)),
        case1("dU64ToU16", d_u64_to_u16, inputs1(22)),
        case1("dU8ToU64", d_u8_to_u64, inputs1(23)),
        case3("dF64Fma", d_f64_fma, inputs3(24)),
        case2("dF64Div", d_f64_div, inputs2(25)),
        case2("dF64Lt", d_f64_lt, inputs2(26)),
        case1("dF64ToU8", d_f64_to_u8, inputs1(27)),
        case1("dF64ToU64", d_f64_to_u64, inputs1(28)),
        case1("dF64ToI32", d_f64_to_i32, inputs1(29)),
        case1("dU64ToF64", d_u64_to_f64, inputs1(30)),
        case2("dF32Mul", d_f32_mul, inputs2(31)),
        case1("dF32ToF64", d_f32_to_f64, inputs1(32)),
        case2("dCharPick", d_char_pick, inputs2(33)),
        case1("dCharCode", d_char_code, inputs1(34)),
        case2("dCollatz", d_collatz, collatz_inputs),
        case2("dGcd", d_gcd, inputs2(35)),
        case1("dClassify", d_classify, inputs1(36)),
        case1("mSqrt", m_sqrt, inputs1(100)),
        case1("mFloor", m_floor, inputs1(101)),
        case1("mCeil", m_ceil, inputs1(102)),
        case1("mRound", m_round, inputs1(103)),
        case1("mAbs", m_abs, inputs1(104)),
        case1("mSin", m_sin, inputs1(105)),
        case1("mCos", m_cos, inputs1(106)),
        case1("mTan", m_tan, inputs1(107)),
        case1("mExp", m_exp, inputs1(108)),
        case1("mExp2", m_exp2, inputs1(109)),
        case1("mLog", m_log, inputs1(110)),
        case1("mLog2", m_log2, inputs1(111)),
        case1("mLog10", m_log10, inputs1(112)),
        case1("mCbrt", m_cbrt, inputs1(113)),
        case1("mAtan", m_atan, inputs1(114)),
        case1("mTanh", m_tanh, inputs1(115)),
        case2("mPow", m_pow, inputs2(116)),
        case2("mAtan2", m_atan2, inputs2(117)),
        case1("m32Sqrt", m32_sqrt, inputs1(118)),
        case1("m32Floor", m32_floor, inputs1(119)),
        case1("m32Ceil", m32_ceil, inputs1(120)),
        case1("m32Round", m32_round, inputs1(121)),
        case1("m32Sin", m32_sin, inputs1(122)),
        case1("m32Cos", m32_cos, inputs1(123)),
        case1("m32Exp", m32_exp, inputs1(124)),
        case1("m32Log", m32_log, inputs1(125)),
        case2("m32Pow", m32_pow, inputs2(126)),
        case2("m32Atan2", m32_atan2, inputs2(127)),
    ]
}

// ---------------------------------------------------------------------------------------
// Running Lean
// ---------------------------------------------------------------------------------------

/// The `lean` binary: `INLEAN_LEAN_TOOLCHAIN` if set, otherwise the toolchain the codegen
/// crate resolved when it was built (the one the macros use).
fn lean_binary() -> PathBuf {
    let toolchain = match std::env::var_os("INLEAN_LEAN_TOOLCHAIN") {
        Some(dir) => PathBuf::from(dir),
        None => match inlean_codegen::lean::toolchain() {
            Some(dir) => dir.to_path_buf(),
            None => panic!(
                "no Lean toolchain: the differential test compares against Lean 4.36.0, but INLEAN_LEAN_TOOLCHAIN is \
                 not set and inlean-codegen found no toolchain when it was built"
            ),
        },
    };
    let lean = toolchain.join("bin").join("lean");
    assert!(lean.exists(), "no Lean binary at {}", lean.display());
    lean
}

fn run_lean(source: &str) -> String {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("differential-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("Oracle.lean");
    std::fs::write(&file, source).unwrap();
    let output = Command::new(lean_binary())
        .arg(&file)
        .env_remove("LEAN_PATH")
        .output()
        .expect("cannot run lean");
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    assert!(
        output.status.success(),
        "lean failed on the oracle file {}:\n{stdout}\n{}",
        file.display(),
        String::from_utf8_lossy(&output.stderr)
    );
    let _ = std::fs::remove_dir_all(&dir);
    stdout
}

#[test]
fn rust_agrees_with_lean() {
    let fixture = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lean/diff.lean");
    let mut source = std::fs::read_to_string(&fixture).unwrap();
    source.push_str(&std::fs::read_to_string(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lean/math.lean")).unwrap());
    let cases = cases();
    source.push_str("\n\n-- Generated by tests/differential.rs\n\n");
    for case in &cases {
        source.push_str(&case.eval);
        source.push('\n');
    }
    let stdout = run_lean(&source);

    // Split Lean's output into sections, one per case.
    let mut sections: Vec<(String, Vec<String>)> = Vec::new();
    for line in stdout.lines() {
        if let Some(name) = line.strip_prefix("@@ ") {
            sections.push((name.to_owned(), Vec::new()));
        } else if let Some((_, lines)) = sections.last_mut() {
            lines.push(line.to_owned());
        } else {
            panic!("unexpected output from lean before the first case: {line}");
        }
    }
    assert_eq!(
        sections.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>(),
        cases.iter().map(|c| c.lean).collect::<Vec<_>>(),
        "lean did not print every case; output:\n{stdout}"
    );

    let mut failures = Vec::new();
    let mut checked = 0;
    for (case, (_, lean)) in cases.iter().zip(&sections) {
        assert_eq!(lean.len(), case.rust.len(), "{}: lean printed {} results for {} inputs", case.lean, lean.len(), case.rust.len());
        for ((input, rust), lean) in case.inputs.iter().zip(&case.rust).zip(lean) {
            checked += 1;
            if rust != lean {
                failures.push(format!("{} {input}: Rust {rust}, Lean {lean}", case.lean));
            }
        }
    }
    eprintln!("checked {checked} results in {} functions against Lean", cases.len());
    assert!(
        failures.is_empty(),
        "{} disagreements between the Rust translation and Lean:\n{}",
        failures.len(),
        failures.iter().take(60).cloned().collect::<Vec<_>>().join("\n")
    );
}

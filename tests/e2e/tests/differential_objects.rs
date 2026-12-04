//! Differential test of the object runtime: the Rust translation of `lean/objects.lean`
//! against Lean itself, with `Nat` inputs of up to several hundred bits, and a leak check
//! for every function.
//!
//! Each function runs on its own thread with a deadline, so that a primitive that does not
//! terminate fails the test instead of hanging it.

use inlean::Nat;
use inlean_e2e::objects::*;
use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::Command;
use std::time::Duration;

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

    /// A number of up to `max_bits` bits, as decimal digits.
    fn nat(&mut self, max_bits: u32) -> String {
        let bits = (self.next() % (max_bits as u64 + 1)) as u32;
        let mut digits = String::from("0");
        let mut remaining = bits;
        // Build the number in Rust with `Nat` arithmetic done by hand: multiply-add on decimal strings.
        while remaining > 0 {
            let take = remaining.min(32);
            let chunk = self.next() & ((1u64 << take) - 1);
            digits = add_decimal(&mul_decimal(&digits, 1u64 << take), chunk);
            remaining -= take;
        }
        digits
    }
}

fn mul_decimal(digits: &str, m: u64) -> String {
    let mut out = Vec::new();
    let mut carry = 0u128;
    for d in digits.bytes().rev() {
        let t = (d - b'0') as u128 * m as u128 + carry;
        out.push((t % 10) as u8 + b'0');
        carry = t / 10;
    }
    while carry > 0 {
        out.push((carry % 10) as u8 + b'0');
        carry /= 10;
    }
    while out.len() > 1 && out.last() == Some(&b'0') {
        out.pop();
    }
    out.reverse();
    String::from_utf8(out).unwrap()
}

fn add_decimal(digits: &str, a: u64) -> String {
    let mut out = Vec::new();
    let mut carry = a as u128;
    for d in digits.bytes().rev() {
        let t = (d - b'0') as u128 + carry;
        out.push((t % 10) as u8 + b'0');
        carry = t / 10;
    }
    while carry > 0 {
        out.push((carry % 10) as u8 + b'0');
        carry /= 10;
    }
    out.reverse();
    String::from_utf8(out).unwrap()
}

/// Boundary values of `Nat`: the edges of the pointer-bits representation and of limbs.
fn nat_edges() -> Vec<String> {
    let mut v: Vec<String> = ["0", "1", "2", "9", "10", "255", "256", "4294967295", "4294967296"].map(String::from).to_vec();
    for k in [62u32, 63, 64, 65, 127, 128, 129, 200] {
        let p = (0..k).fold(String::from("1"), |acc, _| mul_decimal(&acc, 2));
        v.push(p.clone());
        v.push(add_decimal(&p, 1));
        // 2^k - 1
        let minus = (0..k).fold(String::from("0"), |acc, _| add_decimal(&mul_decimal(&acc, 2), 1));
        v.push(minus);
    }
    v
}

#[derive(Clone, Copy)]
enum Arg {
    /// A `Nat` of up to this many bits.
    Nat(u32),
    U8,
    U32,
    U64,
    Usize,
    Bool,
    /// A `Float`, passed as its bits.
    Float,
}

impl Arg {
    fn decode(self, n: &str) -> String {
        match self {
            Arg::Nat(_) => n.to_owned(),
            Arg::U8 => format!("{n}.toUInt8"),
            Arg::U32 => format!("{n}.toUInt32"),
            Arg::U64 => format!("{n}.toUInt64"),
            Arg::Usize => format!("{n}.toUSize"),
            Arg::Bool => format!("({n} != 0)"),
            Arg::Float => format!("(Float.ofBits {n}.toUInt64)"),
        }
    }

    fn random(self, rng: &mut Rng) -> String {
        match self {
            Arg::Nat(bits) => rng.nat(bits),
            Arg::U8 => (rng.next() as u8).to_string(),
            Arg::U32 => match rng.next() % 3 {
                0 => (rng.next() % 300).to_string(),
                _ => (rng.next() as u32).to_string(),
            },
            Arg::U64 => (rng.next()).to_string(),
            Arg::Usize => (rng.next() as usize).to_string(),
            Arg::Bool => (rng.next() % 2).to_string(),
            Arg::Float => match rng.next() % 3 {
                0 => rng.next().to_string(),
                _ => (((rng.next() % 2_000_000) as f64 - 1_000_000.0) / 7.0).to_bits().to_string(),
            },
        }
    }

    fn edges(self) -> Vec<String> {
        match self {
            Arg::Nat(bits) => nat_edges().into_iter().filter(|n| n.len() as u32 <= bits / 3 + 1).collect(),
            Arg::U8 => ["0", "1", "255"].map(String::from).to_vec(),
            Arg::U32 => ["0", "1", "63", "64", "65", "4294967295"].map(String::from).to_vec(),
            Arg::U64 => ["0", "1", "9223372036854775807", "9223372036854775808", "18446744073709551615"].map(String::from).to_vec(),
            Arg::Usize => ["0", "1", "18446744073709551615"].map(String::from).to_vec(),
            Arg::Bool => ["0", "1"].map(String::from).to_vec(),
            Arg::Float => [0.0, -0.0, 1.0, -1.5, 1e300, f64::INFINITY, f64::NAN, f64::MIN_POSITIVE]
                .map(|x: f64| x.to_bits().to_string())
                .to_vec(),
        }
    }
}

type RustFn = fn(&[String]) -> String;

struct Case {
    lean: &'static str,
    /// The result is a `Float`, printed as its bits.
    float_result: bool,
    args: Vec<Arg>,
    rust: RustFn,
}

fn n(s: &str) -> Nat {
    s.parse().unwrap()
}

/// A float as the Lean side prints it: its bits, or `nan`.
fn float_bits(x: f64) -> String {
    if x.is_nan() { "nan".to_owned() } else { x.to_bits().to_string() }
}

fn cases() -> Vec<Case> {
    use Arg::*;
    let c = |lean: &'static str, args: Vec<Arg>, rust: RustFn| Case { lean, float_result: matches!(lean, "circle" | "floatOfNat"), args, rust };
    vec![
        c("factorial", vec![Nat(8)], |a| o_factorial(n(&a[0])).to_string()),
        c("fib", vec![Nat(10)], |a| o_fib(&n(&a[0])).to_string()),
        c("gcdExport", vec![Nat(400), Nat(400)], |a| o_gcd(n(&a[0]), n(&a[1])).to_string()),
        c("digitSum", vec![Nat(600), Nat(20)], |a| o_digit_sum(n(&a[0]), n(&a[1])).to_string()),
        c("arith", vec![Nat(300), Nat(300)], |a| o_arith(n(&a[0]), n(&a[1])).to_string()),
        c("powMod", vec![Nat(200), Nat(64), Nat(150)], |a| o_pow_mod(n(&a[0]), n(&a[1]), n(&a[2])).to_string()),
        c("log2Export", vec![Nat(500)], |a| o_log2(n(&a[0])).to_string()),
        c("cmp", vec![Nat(130), Nat(130)], |a| o_cmp(n(&a[0]), n(&a[1])).to_string()),
        c("isEvenExport", vec![Nat(300)], |a| o_is_even(n(&a[0])).to_string()),
        c("statsExport", vec![Nat(10), Nat(100)], |a| o_stats(n(&a[0]), n(&a[1])).to_string()),
        c("safeDivExport", vec![Nat(200), Nat(100)], |a| o_safe_div(n(&a[0]), n(&a[1])).to_string()),
        c("pairs", vec![Nat(300), Nat(300)], |a| o_pairs(n(&a[0]), n(&a[1])).to_string()),
        c("listOps", vec![Nat(10), Nat(200)], |a| o_list_ops(n(&a[0]), n(&a[1])).to_string()),
        c("applyLater", vec![Nat(300), Nat(300)], |a| o_apply_later(n(&a[0]), n(&a[1])).to_string()),
        c("twiceExport", vec![Nat(100), Nat(100)], |a| o_twice(n(&a[0]), n(&a[1])).to_string()),
        c("tableLookup", vec![Nat(80)], |a| o_table(n(&a[0])).to_string()),
        c("mixed", vec![U32, Nat(200), Bool], |a| o_mixed(a[0].parse().unwrap(), n(&a[1]), a[2] == "1").to_string()),
        c("ofScalars", vec![U64, U8, Usize], |a| {
            o_of_scalars(a[0].parse().unwrap(), a[1].parse().unwrap(), a[2].parse().unwrap()).to_string()
        }),
        c("circle", vec![Float], |a| float_bits(o_circle(f64::from_bits(a[0].parse().unwrap())))),
        c("floatOfNat", vec![Nat(1100)], |a| float_bits(o_float_of_nat(n(&a[0])))),
        c("borrowed", vec![Nat(300), Nat(300)], |a| o_borrowed(n(&a[0]), n(&a[1])).to_string()),
    ]
}

const RANDOM_INPUTS: usize = 120;

fn inputs(case: &Case, seed: u64) -> Vec<Vec<String>> {
    let mut rng = Rng(seed);
    let mut rows: Vec<Vec<String>> = Vec::new();
    // Every edge of each argument, the others random; then all random.
    for (i, arg) in case.args.iter().enumerate() {
        for edge in arg.edges() {
            rows.push(case.args.iter().enumerate().map(|(j, a)| if i == j { edge.clone() } else { a.random(&mut rng) }).collect());
        }
    }
    // Every edge in all positions at once: equal arguments (`a % a`, `gcd a a`, ...).
    if case.args.iter().all(|a| matches!(a, Arg::Nat(_))) {
        for edge in case.args[0].edges() {
            rows.push(case.args.iter().map(|_| edge.clone()).collect());
        }
    }
    for _ in 0..RANDOM_INPUTS {
        rows.push(case.args.iter().map(|a| a.random(&mut rng)).collect());
    }
    rows
}

fn lean_binary() -> PathBuf {
    let toolchain = match std::env::var_os("INLEAN_LEAN_TOOLCHAIN") {
        Some(dir) => PathBuf::from(dir),
        None => match inlean_codegen::lean::toolchain() {
            Some(dir) => dir.to_path_buf(),
            None => panic!(
                "no Lean toolchain: this test compares against Lean 4.36.0, but INLEAN_LEAN_TOOLCHAIN is not set and \
                 inlean-codegen found no toolchain when it was built"
            ),
        },
    };
    toolchain.join("bin").join("lean")
}

fn run_lean(source: &str) -> String {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("differential-objects-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("Oracle.lean");
    std::fs::write(&file, source).unwrap();
    let output = Command::new(lean_binary()).arg(&file).env_remove("LEAN_PATH").output().expect("cannot run lean");
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    assert!(output.status.success(), "lean failed on {}:\n{stdout}\n{}", file.display(), String::from_utf8_lossy(&output.stderr));
    let _ = std::fs::remove_dir_all(&dir);
    stdout
}

/// The Rust results for every row, and the change in live objects across a second round of
/// the same calls. `Err` if it did not finish in time.
fn run_rust(case: &Case, rows: &[Vec<String>]) -> Result<(Vec<String>, isize), String> {
    let (tx, rx) = std::sync::mpsc::channel();
    let rust = case.rust;
    let worker_rows = rows.to_vec();
    std::thread::spawn(move || {
        let rows = worker_rows;
        // First pass: the results, and every constant on every path the inputs take (a
        // constant is created on first use and then lives forever).
        let mut results = Vec::new();
        for (i, row) in rows.iter().enumerate() {
            let result = std::panic::catch_unwind(|| rust(row)).unwrap_or_else(|_| "PANIC".to_owned());
            results.push(result);
            let _ = tx.send(Err(i));
        }
        // Second pass: the same calls must not change the number of live objects.
        let start = inlean::__rt::live_objects();
        // Rows that panicked are left out: unwinding skips the reference counting.
        for (row, result) in rows.iter().zip(&results) {
            if result != "PANIC" {
                let _ = rust(row);
            }
        }
        let _ = tx.send(Ok((results, inlean::__rt::live_objects() - start)));
    });
    let mut last = None;
    loop {
        match rx.recv_timeout(Duration::from_secs(10)) {
            Ok(Ok(done)) => return Ok(done),
            Ok(Err(i)) => last = Some(i),
            Err(_) => {
                let next = last.map_or(0, |i| i + 1);
                return Err(format!("did not finish within 10 s, on input {:?}", rows.get(next)));
            }
        }
    }
}

#[test]
fn objects_agree_with_lean_and_do_not_leak() {
    let fixture = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lean/objects.lean");
    let mut source = std::fs::read_to_string(&fixture).unwrap();
    source.push_str("\n\n-- Generated by tests/differential_objects.rs\n\n");
    let cases = cases();
    let all_rows: Vec<Vec<Vec<String>>> = cases.iter().enumerate().map(|(i, c)| inputs(c, 100 + i as u64)).collect();
    for (case, rows) in cases.iter().zip(&all_rows) {
        let names = ["a", "b", "c"];
        let _ = writeln!(source, "#eval show IO Unit from do");
        let _ = writeln!(source, "  IO.println \"@@ {}\"", case.lean);
        let rows: Vec<String> = rows.iter().map(|r| r.join(",")).collect();
        let _ = writeln!(source, "  for row in \"{}\".splitOn \";\" do", rows.join(";"));
        let _ = writeln!(source, "    let ns := (row.splitOn \",\").map String.toNat!");
        for (i, arg) in case.args.iter().enumerate() {
            let _ = writeln!(source, "    let {} := {}", names[i], arg.decode(&format!("ns[{i}]!")));
        }
        let call = format!("{} {}", case.lean, names[..case.args.len()].join(" "));
        if case.float_result {
            let _ = writeln!(source, "    let r := {call}");
            let _ = writeln!(source, "    IO.println (if r.isNaN then \"nan\" else toString r.toBits)");
        } else {
            let _ = writeln!(source, "    IO.println (toString ({call}))");
        }
    }
    let stdout = run_lean(&source);
    let mut sections: Vec<(String, Vec<String>)> = Vec::new();
    for line in stdout.lines() {
        match line.strip_prefix("@@ ") {
            Some(name) => sections.push((name.to_owned(), Vec::new())),
            None => sections.last_mut().expect("output before the first case").1.push(line.to_owned()),
        }
    }
    assert_eq!(sections.len(), cases.len(), "lean did not print every case:\n{stdout}");

    let mut failures = Vec::new();
    let mut checked = 0;
    for ((case, rows), (name, lean)) in cases.iter().zip(&all_rows).zip(&sections) {
        assert_eq!(name, case.lean);
        assert_eq!(lean.len(), rows.len(), "{name}");
        match run_rust(case, rows) {
            Err(message) => failures.push(format!("{name}: {message}")),
            Ok((rust, leaked)) => {
                if leaked != 0 {
                    failures.push(format!("{name}: {leaked} objects leaked over {} calls", rows.len()));
                }
                for ((row, rust), lean) in rows.iter().zip(&rust).zip(lean) {
                    checked += 1;
                    if rust != lean {
                        failures.push(format!("{name}({}): Rust {rust}, Lean {lean}", row.join(", ")));
                    }
                }
            }
        }
    }
    eprintln!("checked {checked} results in {} functions against Lean", cases.len());
    assert!(
        failures.is_empty(),
        "{} failures:\n{}",
        failures.len(),
        failures.iter().take(40).map(|f| if f.len() > 400 { format!("{}...", &f[..400]) } else { f.clone() }).collect::<Vec<_>>().join("\n")
    );
}

/// Results of separate calls are independent values, and the big constant is shared.
#[test]
fn constants_and_independent_results() {
    let start_value = o_big();
    assert_eq!(start_value.to_string(), "1606938044258990275541962092341162602522202993782792835313721");
    let live = inlean::__rt::live_objects();
    for _ in 0..50 {
        assert_eq!(o_big(), start_value);
    }
    drop(start_value);
    let x = o_factorial(30u8);
    let y = o_factorial(30u8);
    assert_eq!(x, y);
    assert_eq!(x.to_string(), "265252859812191058636308480000000");
    drop((x, y));
    assert!(inlean::__rt::live_objects() <= live, "repeated calls leak");
}

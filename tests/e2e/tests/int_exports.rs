//! Exported functions over `Int` against Lean, with every sign combination, zero divisors,
//! values around ±2^31, ±2^63 and a few hundred bits, and a leak check.

use inlean::{Int, Nat};
use inlean_e2e::int_exports::*;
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

fn values() -> Vec<String> {
    let mut v: Vec<String> = ["0", "1", "-1", "2", "-2", "3", "-3", "7", "-7"].map(String::from).to_vec();
    for edge in [i32::MAX as i128, 1i128 << 31, 1i128 << 32, i64::MAX as i128, 1i128 << 63, 1i128 << 64, i128::MAX] {
        for d in [-1i128, 0, 1] {
            let x = edge.saturating_add(d);
            v.push(x.to_string());
            v.push((-x).to_string());
        }
    }
    let mut rng = Rng(5);
    for _ in 0..6 {
        let digits: String = (0..(20 + rng.next() % 90)).map(|i| char::from(b'0' + ((rng.next() % 10) as u8).max(if i == 0 { 1 } else { 0 }))).collect();
        v.push(digits.clone());
        v.push(format!("-{digits}"));
    }
    v
}

fn int(s: &str) -> Int {
    s.parse().unwrap()
}

struct Case {
    lean: String,
    rust: Box<dyn Fn() -> String>,
}

fn cases() -> Vec<Case> {
    let values = values();
    let mut out: Vec<Case> = Vec::new();
    for (i, a) in values.iter().enumerate() {
        for (j, b) in values.iter().enumerate() {
            // All pairs of the small values, a spread of the others, and every zero divisor.
            if !(i < 9 && j < 9 || (i * 7 + j * 3) % 11 == 0 || b == "0" || i == j) {
                continue;
            }
            let (a2, b2) = (a.clone(), b.clone());
            out.push(Case {
                lean: format!(
                    "let a : Int := {}; let b : Int := {}; let e := ediv a b; let t := tdiv a b; let f := fdiv a b; let c := cmp a b; \
                     s!\"{{arith a b}} {{e.1}} {{e.2}} {{t.1}} {{t.2}} {{f.1}} {{f.2}} {{c.1}} {{c.2.1}} {{c.2.2}}\"",
                    lean_int(a),
                    lean_int(b)
                ),
                rust: Box::new(move || {
                    let (a, b) = (int(&a2), int(&b2));
                    let (eq, er) = iz_ediv(&a, &b);
                    let (tq, tr) = iz_tdiv(&a, &b);
                    let (fq, fr) = iz_fdiv(&a, &b);
                    let (lt, (eq2, le)) = iz_cmp(&a, &b);
                    format!("{} {eq} {er} {tq} {tr} {fq} {fr} {lt} {eq2} {le}", iz_arith(&a, &b))
                }),
            });
        }
        let a2 = a.clone();
        out.push(Case {
            lean: format!(
                "let a : Int := {}; let t := toNat a; s!\"{{t.1}} {{t.2}} {{pow a {i}}} {{mixed a {} (-{}) {}}}\"",
                lean_int(a),
                i * 1000003,
                i * 7919,
                (i * 37) % 256
            ),
            rust: Box::new(move || {
                let a = int(&a2);
                let (n, abs) = iz_to_nat(&a);
                format!(
                    "{n} {abs} {} {}",
                    iz_pow(&a, i as u64),
                    iz_mixed(&a, (i * 1000003) as u64, -((i * 7919) as i32), ((i * 37) % 256) as u8)
                )
            }),
        });
    }
    // Arrays, options, pairs and a generated structure.
    let all: Vec<String> = values.clone();
    {
        let all2 = all.clone();
        out.push(Case {
            lean: format!(
                "let xs : Array Int := #[{}]; s!\"{{sum xs}} {{negAll xs}}\"",
                all.iter().map(|s| lean_int(s)).collect::<Vec<_>>().join(", ")
            ),
            rust: Box::new(move || {
                let xs: Vec<Int> = all2.iter().map(|s| int(s)).collect();
                let neg = iz_neg_all(&xs);
                format!("{} #[{}]", iz_sum(&xs), neg.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", "))
            }),
        });
    }
    for a in values.iter().take(20) {
        let a2 = a.clone();
        out.push(Case {
            lean: format!(
                "let a : Int := {}; let l := apply ⟨\"o\", a, #[a, -a]⟩ (a * 3); let p := pair (a, 12345678901234567890); \
                 s!\"{{opt (some a)}} {{opt none}} {{p.1}} {{p.2}} {{l.balance}} {{l.history}}\"",
                lean_int(a)
            ),
            rust: Box::new(move || {
                let a = int(&a2);
                let show_opt = |o: Option<Int>| o.map_or("none".to_owned(), |x| format!("(some {x})"));
                let (p1, p2) = iz_pair((a.clone(), Nat::from(12345678901234567890u64)));
                let ledger = Ledger { owner: "o".into(), balance: a.clone(), history: vec![a.clone(), int(&neg(&a2))] };
                let delta = int(&mul3(&a2));
                let after = iz_apply(&ledger, &delta);
                assert_eq!(after.owner, "o");
                format!(
                    "{} {} {p1} {p2} {} #[{}]",
                    show_opt(iz_opt(Some(a.clone()))),
                    show_opt(iz_opt(None)),
                    after.balance,
                    after.history.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")
                )
            }),
        });
    }
    out
}

/// A Lean term for an integer literal.
fn lean_int(s: &str) -> String {
    if s.starts_with('-') { format!("({s})") } else { s.to_owned() }
}

fn neg(s: &str) -> String {
    match s.strip_prefix('-') {
        Some(rest) => rest.to_owned(),
        None if s == "0" => "0".to_owned(),
        None => format!("-{s}"),
    }
}

/// `3 * s` in decimal, without going through the code under test.
fn mul3(s: &str) -> String {
    let (sign, digits) = match s.strip_prefix('-') {
        Some(d) => ("-", d),
        None => ("", s),
    };
    let mut out = Vec::new();
    let mut carry = 0u8;
    for d in digits.bytes().rev() {
        let t = (d - b'0') * 3 + carry;
        out.push(t % 10 + b'0');
        carry = t / 10;
    }
    if carry > 0 {
        out.push(carry + b'0');
    }
    out.reverse();
    let digits = String::from_utf8(out).unwrap();
    if digits == "0" { digits } else { format!("{sign}{digits}") }
}

fn lean_binary() -> PathBuf {
    let toolchain = match std::env::var_os("INLEAN_LEAN_TOOLCHAIN") {
        Some(dir) => PathBuf::from(dir),
        None => inlean_codegen::lean::toolchain()
            .expect("no Lean toolchain: INLEAN_LEAN_TOOLCHAIN is not set and inlean-codegen found none when it was built")
            .to_path_buf(),
    };
    toolchain.join("bin").join("lean")
}

#[test]
fn int_exports_agree_with_lean_without_leaks() {
    let mut source = std::fs::read_to_string(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lean/int_exports.lean")).unwrap();
    source.push_str("\n-- Generated by tests/int_exports.rs\n");
    let cases = cases();
    for case in &cases {
        let _ = writeln!(source, "#eval IO.println ({})", case.lean);
    }
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("int-exports-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("Oracle.lean");
    std::fs::write(&file, &source).unwrap();
    let output = Command::new(lean_binary()).arg(&file).output().expect("cannot run lean");
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    assert!(output.status.success(), "lean failed on {}:\n{}\n{}", file.display(), stdout.lines().filter(|l| l.contains("error")).take(5).collect::<Vec<_>>().join("\n"), String::from_utf8_lossy(&output.stderr));
    let _ = std::fs::remove_dir_all(&dir);
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines.len(), cases.len());
    let mut failures = Vec::new();
    for (case, lean) in cases.iter().zip(&lines) {
        let rust = (case.rust)();
        if rust != *lean {
            failures.push(format!("{}\n    Rust {rust}\n    Lean {lean}", &case.lean[..case.lean.len().min(120)]));
        }
    }
    let start = inlean::__rt::live_objects();
    for case in &cases {
        let _ = (case.rust)();
    }
    let leaked = inlean::__rt::live_objects() - start;
    assert!(failures.is_empty(), "{} of {} disagree with Lean:\n{}", failures.len(), cases.len(), failures.iter().take(20).cloned().collect::<Vec<_>>().join("\n"));
    assert_eq!(leaked, 0, "objects leaked");
}

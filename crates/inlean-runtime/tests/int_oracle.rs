//! The `Int` primitives against Lean itself, with a leak check for every primitive.

use inlean_runtime::{dec, int, live_objects, nat, Nat, Obj};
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

/// An `Int` object from decimal text with an optional `-`. Owned by the caller.
fn int_of(text: &str) -> Obj {
    let (negative, digits) = match text.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, text),
    };
    let magnitude: Nat = digits.parse().unwrap();
    unsafe {
        let value = int::nat_to_int(magnitude.into_raw());
        if negative {
            let negated = int::int_neg(value);
            dec(value);
            negated
        } else {
            value
        }
    }
}

/// Decimal text of an `Int`. Borrows `o`.
fn text_of(o: Obj) -> String {
    unsafe {
        let magnitude = Nat::from_raw(int::nat_abs(o));
        if int::int_dec_nonneg(o) == 1 {
            magnitude.to_string()
        } else {
            format!("-{magnitude}")
        }
    }
}

fn pow2(k: u32) -> String {
    (0..k).fold(String::from("1"), |acc, _| double(&acc))
}

fn double(digits: &str) -> String {
    let mut out = Vec::new();
    let mut carry = 0;
    for d in digits.bytes().rev() {
        let t = (d - b'0') * 2 + carry;
        out.push(t % 10 + b'0');
        carry = t / 10;
    }
    if carry > 0 {
        out.push(carry + b'0');
    }
    out.reverse();
    String::from_utf8(out).unwrap()
}

fn plus(digits: &str, d: i64) -> String {
    // Small adjustments of decimal text through `Int` itself would be circular; use i128
    // when it fits, otherwise the last digits only matter for the probes made here.
    match digits.parse::<i128>() {
        Ok(v) => (v + d as i128).to_string(),
        Err(_) => {
            let n: Nat = digits.parse().unwrap();
            let delta = Nat::from(d.unsigned_abs());
            let r = unsafe {
                if d >= 0 {
                    Nat::from_raw(nat::nat_add(n.as_raw(), delta.as_raw()))
                } else {
                    Nat::from_raw(nat::nat_sub(n.as_raw(), delta.as_raw()))
                }
            };
            r.to_string()
        }
    }
}

fn values() -> Vec<String> {
    let mut v: Vec<String> = ["0", "1", "-1", "2", "-2", "3", "-3", "7", "-7", "10", "-10"].map(String::from).to_vec();
    for k in [31u32, 32, 62, 63, 64, 65, 127, 128, 200] {
        let p = pow2(k);
        for d in [-1i64, 0, 1] {
            let x = plus(&p, d);
            v.push(x.clone());
            v.push(format!("-{x}"));
        }
    }
    let mut rng = Rng(31);
    for bits in [10u32, 40, 70, 150, 300] {
        for _ in 0..3 {
            let mut x = Nat::from(0u8);
            for _ in 0..bits.div_ceil(64) {
                let shifted = unsafe { Nat::from_raw(nat::nat_shiftl(x.as_raw(), Nat::from(64u8).as_raw())) };
                x = unsafe { Nat::from_raw(nat::nat_add(shifted.as_raw(), Nat::from(rng.next()).as_raw())) };
            }
            let x = unsafe { Nat::from_raw(nat::nat_shiftr(x.as_raw(), Nat::from(bits.div_ceil(64) * 64 - bits).as_raw())) };
            v.push(x.to_string());
            v.push(format!("-{x}"));
        }
    }
    v
}

const OPS: &[(&str, &str)] = &[
    ("add", "a + b"),
    ("sub", "a - b"),
    ("mul", "a * b"),
    ("div", "Int.tdiv a b"),
    ("mod", "Int.tmod a b"),
    ("ediv", "a / b"),
    ("emod", "a % b"),
    ("neg", "-a"),
    ("dec_eq", "decide (a = b)"),
    ("dec_lt", "decide (a < b)"),
    ("dec_le", "decide (a <= b)"),
    ("nonneg", "decide (0 <= a)"),
    ("nat_abs", "a.natAbs"),
    ("neg_succ", "Int.negSucc a.natAbs"),
];

fn rust_op(op: &str, a: Obj, b: Obj) -> String {
    let bit = |x: u8| (x != 0).to_string();
    unsafe {
        let owned = |r: Obj| {
            let t = text_of(r);
            dec(r);
            t
        };
        match op {
            "add" => owned(int::int_add(a, b)),
            "sub" => owned(int::int_sub(a, b)),
            "mul" => owned(int::int_mul(a, b)),
            "div" => owned(int::int_div(a, b)),
            "mod" => owned(int::int_mod(a, b)),
            "ediv" => owned(int::int_ediv(a, b)),
            "emod" => owned(int::int_emod(a, b)),
            "neg" => owned(int::int_neg(a)),
            "dec_eq" => bit(int::int_dec_eq(a, b)),
            "dec_lt" => bit(int::int_dec_lt(a, b)),
            "dec_le" => bit(int::int_dec_le(a, b)),
            "nonneg" => bit(int::int_dec_nonneg(a)),
            "nat_abs" => Nat::from_raw(int::nat_abs(a)).to_string(),
            "neg_succ" => owned(int::int_neg_succ_of_nat(int::nat_abs(a))),
            _ => unreachable!(),
        }
    }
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
fn int_primitives_agree_with_lean_without_leaks() {
    let values = values();
    let mut pairs = Vec::new();
    for (i, a) in values.iter().enumerate() {
        for (j, b) in values.iter().enumerate() {
            if (i * 7 + j * 3) % 5 == 0 || i == j || b == "0" {
                pairs.push((a.clone(), b.clone()));
            }
        }
    }
    let mut source = String::new();
    let rows: Vec<String> = pairs.iter().map(|(a, b)| format!("{a},{b}")).collect();
    let _ = writeln!(source, "#eval show IO Unit from do");
    let _ = writeln!(source, "  for row in \"{}\".splitOn \";\" do", rows.join(";"));
    let _ = writeln!(source, "    let ns := (row.splitOn \",\").map String.toInt!");
    let _ = writeln!(source, "    let a := ns[0]!");
    let _ = writeln!(source, "    let b := ns[1]!");
    let fields: Vec<String> = OPS.iter().map(|(_, e)| format!("toString ({e})")).collect();
    let _ = writeln!(source, "    IO.println (\" \".intercalate [{}])", fields.join(", "));
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("int-oracle-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("Oracle.lean");
    std::fs::write(&file, &source).unwrap();
    let output = Command::new(lean_binary()).arg(&file).output().expect("cannot run lean");
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    assert!(output.status.success(), "lean failed:\n{stdout}{}", String::from_utf8_lossy(&output.stderr));
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines.len(), pairs.len());

    let mut failures = Vec::new();
    let mut leaks = Vec::new();
    for ((a_text, b_text), line) in pairs.iter().zip(lines) {
        let lean: Vec<&str> = line.split(' ').collect();
        let (a, b) = (int_of(a_text), int_of(b_text));
        for ((op, _), lean) in OPS.iter().zip(lean) {
            let before = live_objects();
            let rust = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| rust_op(op, a, b))).unwrap_or_else(|_| "PANIC".to_owned());
            let leaked = live_objects() - before;
            if leaked != 0 {
                leaks.push(format!("{op}({a_text}, {b_text}): {leaked} objects leaked"));
            }
            if rust != lean {
                failures.push(format!("{op}({a_text}, {b_text}): Rust {rust}, Lean {lean}"));
            }
        }
        unsafe {
            dec(a);
            dec(b);
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    failures.extend(leaks);
    assert!(failures.is_empty(), "{} failures:\n{}", failures.len(), failures.iter().take(40).cloned().collect::<Vec<_>>().join("\n"));
}

/// Conversions between `Nat` and `Int` at the edge of the 32-bit pointer-bits form.
#[test]
fn nat_int_conversions_balance() {
    for text in ["0", "2147483647", "2147483648", "4294967295", "4294967296", "9223372036854775807", "9223372036854775808", "18446744073709551616"] {
        let start = live_objects();
        let n: Nat = text.parse().unwrap();
        let i = unsafe { int::nat_to_int(n.clone().into_raw()) };
        assert_eq!(text_of(i), text);
        let back = unsafe { Nat::from_raw(int::int_to_nat(i)) };
        assert_eq!(back, n, "{text}");
        drop((n, back));
        assert_eq!(live_objects(), start, "{text}");
    }
}

/// `Float.scaleB` against a direct computation.
#[test]
fn float_scaleb() {
    for (x, e, expected) in [
        (1.0, "10", 1024.0),
        (1.0, "-1", 0.5),
        (1.0, "1023", f64::MAX / (2.0 - f64::EPSILON) * 1.0),
        (1.0, "1024", f64::INFINITY),
        (1.0, "-1074", 5e-324),
        (1.0, "-1075", 0.0),
        (3.0, "-1074", 1.5e-323),
        (1.0, "100000000000000000000", f64::INFINITY),
        (1.0, "-100000000000000000000", 0.0),
        (-1.0, "5000", f64::NEG_INFINITY),
    ] {
        let exponent = int_of(e);
        let r = unsafe { int::float_scaleb(x, exponent) };
        unsafe { dec(exponent) };
        if expected == f64::MAX / (2.0 - f64::EPSILON) {
            assert_eq!(r, 2f64.powi(1023), "{x} * 2^{e}");
        } else {
            assert_eq!(r, expected, "{x} * 2^{e}");
        }
    }
}

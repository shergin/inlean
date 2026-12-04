//! The `String` primitives against Lean, at every byte position of Unicode strings,
//! character boundaries or not, and a little past the end.
//!
//! Two Lean answers are compared: the logical definitions (`utf8GetAux` and friends, what
//! the proofs are about) and the compiled code `#eval` runs (Lean's C runtime). The runtime
//! must match the logical definitions; where the C runtime differs from them, that is
//! reported separately for information.

use inlean_runtime::string;
use inlean_runtime::{box_, dec, live_objects, Obj};
use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::Command;

const SAMPLES: &[&str] = &["", "a", "ab", "héllo", "日本語", "🦀x", "x🦀", "a\u{0}b", "ÿ€𝄞z", "Ünï cödé ✓"];

fn codes(s: &str) -> String {
    format!("[{}]", s.chars().map(|c| (c as u32).to_string()).collect::<Vec<_>>().join(", "))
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

fn run_lean(source: &str, name: &str) -> String {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("Oracle.lean");
    std::fs::write(&file, source).unwrap();
    let output = Command::new(lean_binary()).arg(&file).output().expect("cannot run lean");
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    assert!(output.status.success(), "lean failed on {}:\n{stdout}\n{}", file.display(), String::from_utf8_lossy(&output.stderr));
    let _ = std::fs::remove_dir_all(&dir);
    stdout
}

/// (string, p, q) for every byte position p up to two past the end.
fn cases() -> Vec<(&'static str, usize, usize)> {
    let mut out = Vec::new();
    for s in SAMPLES {
        for p in 0..=s.len() + 2 {
            for q in [0, p + 1, p + 2, p + 4, s.len(), s.len() + 3] {
                out.push((*s, p, q));
            }
        }
    }
    out
}

const FIELDS: &[&str] = &["get", "next", "prev", "at_end", "extract", "set"];

/// Lean expressions for the fields, given `s`, `p`, `q` (positions) and `logical`.
fn lean_fields(logical: bool) -> Vec<&'static str> {
    if logical {
        vec![
            "toString (String.Pos.Raw.utf8GetAux s.toList 0 p).toNat",
            "toString (p + (String.Pos.Raw.utf8GetAux s.toList 0 p)).byteIdx",
            "toString (String.Pos.Raw.utf8PrevAux s.toList 0 p).byteIdx",
            "toString (decide (p.byteIdx ≥ s.utf8ByteSize))",
            "toString ((if p.byteIdx ≥ q.byteIdx then \"\" else String.ofList (String.Pos.Raw.extract.go₁ s.toList 0 p q)).toList.map Char.toNat)",
            "toString ((String.ofList (String.Pos.Raw.utf8SetAux 'Z' s.toList 0 p)).toList.map Char.toNat)",
        ]
    } else {
        vec![
            "toString (String.Pos.Raw.get s p).toNat",
            "toString (String.Pos.Raw.next s p).byteIdx",
            "toString (String.Pos.Raw.prev s p).byteIdx",
            "toString (String.Pos.Raw.atEnd s p)",
            "toString ((String.Pos.Raw.extract s p q).toList.map Char.toNat)",
            "toString ((String.Pos.Raw.set s p 'Z').toList.map Char.toNat)",
        ]
    }
}

fn lean_source(logical: bool) -> String {
    let mut source = String::new();
    let rows: Vec<String> = cases().iter().map(|(s, p, q)| format!("({}, {p}, {q})", codes(s))).collect();
    let _ = writeln!(source, "def rows : List (List Nat × Nat × Nat) := [{}]", rows.join(", "));
    let _ = writeln!(source, "#eval show IO Unit from do");
    let _ = writeln!(source, "  for (cs, pi, qi) in rows do");
    let _ = writeln!(source, "    let s := String.ofList (cs.map Char.ofNat)");
    let _ = writeln!(source, "    let p : String.Pos.Raw := ⟨pi⟩");
    let _ = writeln!(source, "    let q : String.Pos.Raw := ⟨qi⟩");
    let _ = writeln!(source, "    IO.println (\" \".intercalate [{}])", lean_fields(logical).join(", "));
    source
}

fn list(text: &str) -> String {
    format!("[{}]", text.chars().map(|c| (c as u32).to_string()).collect::<Vec<_>>().join(", "))
}

fn rust_row(s: &str, p: usize, q: usize) -> Vec<String> {
    unsafe {
        let o = string::mk_string(s);
        let (po, qo) = (box_(p), box_(q));
        let owned_text = |r: Obj| {
            let t = list(string::text(r));
            dec(r);
            t
        };
        let nat = |r: Obj| {
            let t = inlean_runtime::Nat::from_raw(r).to_string();
            t
        };
        let row = vec![
            string::string_utf8_get(o, po).to_string(),
            nat(string::string_utf8_next(o, po)),
            nat(string::string_utf8_prev(o, po)),
            (string::string_utf8_at_end(o, po) != 0).to_string(),
            owned_text(string::string_utf8_extract(o, po, qo)),
            {
                inlean_runtime::inc(o);
                owned_text(string::string_utf8_set(o, po, 'Z' as u32))
            },
        ];
        dec(o);
        row
    }
}

#[test]
fn positions_agree_with_lean() {
    let start = live_objects();
    let logical = run_lean(&lean_source(true), "string-logical");
    let compiled = run_lean(&lean_source(false), "string-compiled");
    let cases = cases();
    let (logical, compiled): (Vec<&str>, Vec<&str>) = (logical.lines().collect(), compiled.lines().collect());
    assert_eq!(logical.len(), cases.len());
    assert_eq!(compiled.len(), cases.len());
    let mut failures = Vec::new();
    let mut c_differs = Vec::new();
    for (((s, p, q), l), c) in cases.iter().zip(&logical).zip(&compiled) {
        let rust = rust_row(s, *p, *q);
        let (l, c): (Vec<&str>, Vec<&str>) = (l.split(' ').collect(), c.split(' ').collect());
        // Lists print with ", " inside; rejoin them.
        let l = rejoin(&l);
        let c = rejoin(&c);
        for (i, field) in FIELDS.iter().enumerate() {
            if rust[i] != l[i] {
                failures.push(format!("{field}({s:?}, p={p}, q={q}): Rust {}, Lean (logical) {}, Lean (compiled) {}", rust[i], l[i], c[i]));
            }
            if l[i] != c[i] && !c_differs.iter().any(|d: &String| d.starts_with(&format!("{field}({s:?}, p={p},"))) {
                c_differs.push(format!("{field}({s:?}, p={p}, q={q}): logical {}, compiled {}", l[i], c[i]));
            }
        }
    }
    if !c_differs.is_empty() {
        eprintln!("Lean's compiled code differs from its logical definitions ({} cases):\n{}", c_differs.len(), c_differs.iter().take(20).cloned().collect::<Vec<_>>().join("\n"));
    }
    assert!(failures.is_empty(), "{} disagreements with Lean's definitions:\n{}", failures.len(), failures.iter().take(40).cloned().collect::<Vec<_>>().join("\n"));
    assert_eq!(live_objects(), start, "objects leaked");
}

/// Splits a line printed as space-separated fields where some fields are lists `[a, b]`.
fn rejoin(parts: &[&str]) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut open = false;
    for part in parts {
        if open {
            let last = out.last_mut().unwrap();
            last.push(' ');
            last.push_str(part);
        } else {
            out.push(part.to_string());
        }
        open = out.last().is_some_and(|l| l.starts_with('[') && !l.ends_with(']'));
    }
    out
}

/// Whole-string operations against `#eval`.
#[test]
fn whole_string_operations_agree_with_lean() {
    let mut source = String::new();
    let rows: Vec<String> = SAMPLES.iter().flat_map(|a| SAMPLES.iter().map(move |b| format!("({}, {})", codes(a), codes(b)))).collect();
    let _ = writeln!(source, "def rows : List (List Nat × List Nat) := [{}]", rows.join(", "));
    let _ = writeln!(source, "#eval show IO Unit from do");
    let _ = writeln!(source, "  for (xs, ys) in rows do");
    let _ = writeln!(source, "    let a := String.ofList (xs.map Char.ofNat)");
    let _ = writeln!(source, "    let b := String.ofList (ys.map Char.ofNat)");
    let _ = writeln!(
        source,
        "    IO.println (\" \".intercalate [toString a.length, toString a.utf8ByteSize, toString (decide (a = b)), \
         toString (decide (a < b)), toString (match compare a b with | .lt => 0 | .eq => 1 | .gt => 2), toString (hash a), \
         toString ((a ++ b).toList.map Char.toNat), toString ((a.push 'é').toList.map Char.toNat)])"
    );
    let stdout = run_lean(&source, "string-whole");
    let lines: Vec<&str> = stdout.lines().collect();
    let start = live_objects();
    let mut failures = Vec::new();
    let mut i = 0;
    for a in SAMPLES {
        for b in SAMPLES {
            let lean = rejoin(&lines[i].split(' ').collect::<Vec<_>>());
            i += 1;
            let rust = unsafe {
                let (x, y) = (string::mk_string(a), string::mk_string(b));
                let nat = |r: Obj| inlean_runtime::Nat::from_raw(r).to_string();
                let row = vec![
                    nat(string::string_length(x)),
                    nat(string::string_utf8_byte_size(x)),
                    (string::string_dec_eq(x, y) != 0).to_string(),
                    (string::string_dec_lt(x, y) != 0).to_string(),
                    string::string_compare(x, y).to_string(),
                    string::string_hash(x).to_string(),
                    {
                        inlean_runtime::inc(x);
                        let r = string::string_append(x, y);
                        let t = list(string::text(r));
                        dec(r);
                        t
                    },
                    {
                        inlean_runtime::inc(x);
                        let r = string::string_push(x, 'é' as u32);
                        let t = list(string::text(r));
                        dec(r);
                        t
                    },
                ];
                dec(x);
                dec(y);
                row
            };
            for (field, (r, l)) in ["length", "byte_size", "dec_eq", "dec_lt", "compare", "hash", "append", "push"].iter().zip(rust.iter().zip(&lean)) {
                if r != l {
                    failures.push(format!("{field}({a:?}, {b:?}): Rust {r}, Lean {l}"));
                }
            }
        }
    }
    assert!(failures.is_empty(), "{} disagreements with Lean:\n{}", failures.len(), failures.join("\n"));
    assert_eq!(live_objects(), start, "objects leaked");
}

/// In place when unshared, copied when shared: the other reference must not see the change.
#[test]
fn push_and_set_copy_on_shared() {
    let start = live_objects();
    unsafe {
        let s = string::mk_string("abc");
        // Exclusive: the same object comes back.
        let t = string::string_push(s, 'd' as u32);
        assert_eq!(t, s);
        assert_eq!(string::text(t), "abcd");
        // Shared: a copy, and the original is untouched.
        inlean_runtime::inc(t);
        let u = string::string_utf8_set(t, box_(0), 'é' as u32);
        assert_ne!(u, t);
        assert_eq!(string::text(u), "ébcd");
        assert_eq!(string::text(t), "abcd");
        let v = string::string_append(u, t);
        assert_eq!(string::text(v), "ébcdabcd");
        dec(v);
        dec(t);
    }
    assert_eq!(live_objects(), start);
}

#[test]
fn list_conversions() {
    let start = live_objects();
    unsafe {
        for s in SAMPLES {
            let o = string::mk_string(s);
            let chars = string::string_data(o);
            let back = string::string_mk(chars);
            assert_eq!(string::text(back), *s);
            dec(back);
        }
    }
    assert_eq!(live_objects(), start);
}

//! `Except ε α` as `Result<T, E>` against Lean, in both directions, with leak checks.

use inlean::{Int, Nat};
use inlean_e2e::except::*;
use std::collections::HashMap;
use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::Command;

const PRELUDE: &str = r##"
def showR {ε α : Type} (fe : ε → String) (fa : α → String) : Except ε α → String
  | .ok a => "ok(" ++ fa a ++ ")"
  | .error e => "err(" ++ fe e ++ ")"
def showProblem : Problem → String
  | .tooBig l g => s!"TooBig {l} {g}"
  | .negative v => s!"Negative {v}"
  | .named w => "Named " ++ w
def showReading (r : Reading) : String := r.sensor ++ ":" ++ toString r.value
def showFailure (f : Failure) : String := s!"{f.code}|{f.message}|" ++ ",".intercalate f.context.toList
def showL {α : Type} (f : α → String) (xs : List α) : String := "[" ++ ",".intercalate (xs.map f) ++ "]"
def showA {α : Type} (f : α → String) (xs : Array α) : String := showL f xs.toList
def showO {α : Type} (f : α → String) : Option α → String | some x => "S" ++ f x | none => "N"
def showMap (m : Std.HashMap String Nat) : String :=
  "{" ++ ",".intercalate ((m.toList.map (fun p => p.1 ++ "=" ++ toString p.2)).mergeSort (· ≤ ·)) ++ "}"
def showJob (j : Job) : String := j.name ++ ";" ++ showR showProblem toString j.result ++ ";" ++ showA (showR id (fun _ => "()")) j.attempts
def showBox {α β : Type} (fa : α → String) (fb : β → String) (b : Box2 α β) : String :=
  showR fa fb b.first ++ ";" ++ showL (showR fb fa) b.second
"##;

fn show_r<T, E>(r: &Result<T, E>, fe: impl Fn(&E) -> String, fa: impl Fn(&T) -> String) -> String {
    match r {
        Ok(a) => format!("ok({})", fa(a)),
        Err(e) => format!("err({})", fe(e)),
    }
}

fn show_problem(p: &Problem) -> String {
    match p {
        Problem::TooBig { limit, got } => format!("TooBig {limit} {got}"),
        Problem::Negative { value } => format!("Negative {value}"),
        Problem::Named { what } => format!("Named {what}"),
    }
}

fn show_l<T>(xs: &[T], f: impl Fn(&T) -> String) -> String {
    format!("[{}]", xs.iter().map(f).collect::<Vec<_>>().join(","))
}

fn show_o<T>(o: &Option<T>, f: impl Fn(&T) -> String) -> String {
    o.as_ref().map_or("N".to_owned(), |x| format!("S{}", f(x)))
}

fn show_map(m: &HashMap<String, Nat>) -> String {
    let mut xs: Vec<String> = m.iter().map(|(k, v)| format!("{k}={v}")).collect();
    xs.sort();
    format!("{{{}}}", xs.join(","))
}

fn show_job(j: &Job) -> String {
    format!(
        "{};{};{}",
        j.name,
        show_r(&j.result, show_problem, |n| n.to_string()),
        show_l(&j.attempts, |r| show_r(r, |e| e.clone(), |_| "()".to_owned()))
    )
}

fn show_box<A, B>(b: &Box2<A, B>, fa: impl Fn(&A) -> String + Copy, fb: impl Fn(&B) -> String + Copy) -> String {
    format!("{};{}", show_r(&b.first, fa, fb), show_l(&b.second, |r| show_r(r, fb, fa)))
}

struct Case {
    lean: String,
    rust: Box<dyn Fn() -> String>,
}

fn case(lean: String, rust: impl Fn() -> String + 'static) -> Case {
    Case { lean, rust: Box::new(rust) }
}

fn lean_r(r: &Result<Nat, String>) -> String {
    match r {
        Ok(n) => format!("(Except.ok {n} : Except String Nat)"),
        Err(e) => format!("(Except.error {e:?} : Except String Nat)"),
    }
}

fn cases() -> Vec<Case> {
    let mut out = Vec::new();
    for s in ["", "0", "123", "12a", "99999999999999999999999", "٣", " 1", "007"] {
        out.push(case(format!("showR id toString (parse {s:?})"), move || show_r(&ex_parse(s), |e| e.clone(), |n| n.to_string())));
    }
    for x in [-5i64, -1, 0, 1, 13, 15, 16, 100] {
        for limit in [15u64, 1000] {
            out.push(case(format!("showR showProblem showReading (check ({x} : Int) {limit})"), move || {
                show_r(&ex_check(x, limit), show_problem, |r| format!("{}:{}", r.sensor, r.value))
            }));
        }
    }
    for xs in [vec![], vec![1u64, 2, 3], vec![1, 2, 6, 4], vec![13, 0, 5, 20, 27], (0..50).collect()] {
        let lean = format!("showR showFailure (showA toString) (validate #[{}])", xs.iter().map(u64::to_string).collect::<Vec<_>>().join(", "));
        out.push(case(lean, move || {
            let nats: Vec<Nat> = xs.iter().map(|&x| Nat::from(x)).collect();
            show_r(&ex_validate(&nats), |f| format!("{}|{}|{}", f.code, f.message, f.context.join(",")), |v| show_l(v, |n| n.to_string()))
        }));
    }
    for n in 0u64..4 {
        out.push(case(format!("showR toString (fun _ => \"()\") (unitCheck {n})"), move || show_r(&ex_unit(n), |e| e.to_string(), |_| "()".to_owned())));
        out.push(case(format!("showR toString (showO toString) (option {n})"), move || {
            show_r(&ex_option(n), |e| e.clone(), |o| show_o(o, |x| x.to_string()))
        }));
    }
    for n in [0u32, 999, 1000, 70000] {
        out.push(case(format!("showR toString toString (scalar {n})"), move || show_r(&ex_scalar(n), |e| e.to_string(), |v| v.to_string())));
    }
    for n in [0u64, 3, 100, 101] {
        out.push(case(format!("showR id showMap (mapResult {n})"), move || show_r(&ex_map(n), |e| e.clone(), show_map)));
    }
    // `Except` as a parameter, both variants, and nested.
    let samples: Vec<Result<Nat, String>> = vec![Ok(Nat::from(5u8)), Ok(Nat::from(u128::MAX)), Err("nope".into()), Err(String::new())];
    for r in samples.clone() {
        out.push(case(format!("describe {}", lean_r(&r)), move || ex_describe(r.clone())));
    }
    for k in 0..samples.len() + 1 {
        let rs: Vec<Result<Nat, String>> = samples.iter().cycle().skip(k).take(k).cloned().collect();
        let rs: Vec<Result<Nat, String>> = if k % 2 == 0 { rs.into_iter().filter(|r| r.is_ok()).collect() } else { rs };
        let lean = format!("showR id (showL toString) (collect [{}])", rs.iter().map(lean_r).collect::<Vec<_>>().join(", "));
        out.push(case(lean, move || show_r(&ex_collect(&rs), |e| e.clone(), |v| show_l(v, |n| n.to_string()))));
    }
    let nested_in: Vec<Option<Result<String, Nat>>> = vec![Some(Ok("abc".into())), None, Some(Err(Nat::from(10u8))), Some(Ok("é".into()))];
    for (b, flag) in [(Ok(true), 3u64), (Err(Int::from(-9i8)), 4)] {
        let ni = nested_in.clone();
        let lean_b = match &b {
            Ok(v) => format!("(Except.ok {v} : Except Int Bool)"),
            Err(e) => format!("(Except.error ({e}) : Except Int Bool)"),
        };
        out.push(case(
            format!("let r := nested #[some (.ok \"abc\"), none, some (.error 10), some (.ok \"é\")] ({lean_b}, {flag}); toString r.1 ++ \";\" ++ r.2"),
            move || {
                let (n, s) = ex_nested(&ni, (b.clone(), Nat::from(flag)));
                format!("{n};{s}")
            },
        ));
    }
    // Fields of a generated struct and of a generic one.
    let jobs = vec![
        Job { name: "a".into(), result: Ok(Nat::from(1u8)), attempts: vec![] },
        Job { name: "b".into(), result: Err(Problem::TooBig { limit: Nat::from(3u8), got: Nat::from(9u8) }), attempts: vec![Ok(()), Err("x".into())] },
        Job { name: "c".into(), result: Err(Problem::Negative { value: Int::from(-4i8) }), attempts: vec![Err(String::new())] },
    ];
    let lean_jobs = [
        "{ name := \"a\", result := .ok 1, attempts := #[] }",
        "{ name := \"b\", result := .error (.tooBig 3 9), attempts := #[.ok (), .error \"x\"] }",
        "{ name := \"c\", result := .error (.negative (-4)), attempts := #[.error \"\"] }",
    ];
    for (j, lean) in jobs.into_iter().zip(lean_jobs) {
        out.push(case(format!("showJob (job {lean})"), move || show_job(&ex_job(&j))));
    }
    let boxes = vec![
        (Box2 { first: Ok(Nat::from(4u8)), second: vec![] }, "{ first := .ok 4, second := [] }"),
        (Box2 { first: Err("e".to_owned()), second: vec![Ok("abcd".to_owned()), Err(Nat::from(12u8))] }, "{ first := .error \"e\", second := [.ok \"abcd\", .error 12] }"),
    ];
    for (b, lean) in boxes {
        out.push(case(format!("showBox toString id (box2 ({lean} : Box2 String Nat))"), move || {
            show_box(&ex_box(&b), |n: &Nat| n.to_string(), |s: &String| s.clone())
        }));
    }
    out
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
fn except_agrees_with_lean_without_leaks() {
    let mut source = std::fs::read_to_string(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lean/except.lean")).unwrap();
    source.push_str(PRELUDE);
    let cases = cases();
    for case in &cases {
        let _ = writeln!(source, "#eval IO.println (\"@@\\n\" ++ ({}))", case.lean);
    }
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("except-{}", std::process::id()));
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
            failures.push(format!("case {i}: {}\n    Rust {rust}\n    Lean {lean}", case.lean));
            continue;
        }
        let start = inlean::__rt::live_objects();
        let _ = (case.rust)();
        let leaked = inlean::__rt::live_objects() - start;
        if leaked != 0 {
            failures.push(format!("case {i}: {leaked} objects leaked: {}", case.lean));
        }
    }
    eprintln!("checked {} cases", cases.len());
    assert!(failures.is_empty(), "{} failures:\n{}", failures.len(), failures.join("\n"));
}

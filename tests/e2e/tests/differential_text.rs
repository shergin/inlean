//! Differential test of strings, arrays, options and pairs across the boundary: the Rust
//! translation of `lean/text.lean` against Lean itself, with Unicode text, empty inputs and
//! nested arrays, and a leak check for every function.

use inlean::Nat;
use inlean_e2e::text::*;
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

    fn pick<'a>(&mut self, items: &[&'a str]) -> &'a str {
        items[(self.next() % items.len() as u64) as usize]
    }

    /// Text from an alphabet with spaces, Unicode and characters `splitOn` cares about.
    fn text(&mut self) -> String {
        let len = (self.next() % 14) as usize;
        (0..len).map(|_| self.pick(&["a", "b", " ", "  ", "é", "日", "🦀", "A", "z", "0", "7", ",", "ab"])).collect()
    }

    fn nat(&mut self) -> String {
        match self.next() % 4 {
            0 => (self.next() % 10).to_string(),
            1 => self.next().to_string(),
            2 => format!("{}{}", self.next(), self.next()),
            _ => (self.next() % 1000).to_string(),
        }
    }
}

#[derive(Clone, Debug)]
enum Value {
    Nat(String),
    Str(String),
    Char(char),
    ArrNat(Vec<String>),
    ArrStr(Vec<String>),
    ArrArrNat(Vec<Vec<String>>),
    OptStr(Option<String>),
    PairNatStr(String, String),
}

fn codes(s: &str) -> String {
    format!("[{}]", s.chars().map(|c| (c as u32).to_string()).collect::<Vec<_>>().join(", "))
}

fn enc_str(s: &str) -> String {
    s.chars().map(|c| (c as u32).to_string()).collect::<Vec<_>>().join(".")
}

impl Value {
    /// The value as text for the Lean side to decode (see `DECODERS`).
    fn encode(&self) -> String {
        match self {
            Value::Nat(n) => n.clone(),
            Value::Str(s) => enc_str(s),
            Value::Char(c) => (*c as u32).to_string(),
            Value::ArrNat(xs) => format!("{}:{}", xs.len(), xs.join(".")),
            Value::ArrStr(xs) => format!("{}:{}", xs.len(), xs.iter().map(|s| enc_str(s)).collect::<Vec<_>>().join(",")),
            Value::ArrArrNat(xss) => {
                format!("{}:{}", xss.len(), xss.iter().map(|xs| format!("{}:{}", xs.len(), xs.join("."))).collect::<Vec<_>>().join("/"))
            }
            Value::OptStr(None) => "none".to_owned(),
            Value::OptStr(Some(s)) => format!("some:{}", enc_str(s)),
            Value::PairNatStr(n, s) => format!("{n},{}", enc_str(s)),
        }
    }

    fn decoder(&self) -> &'static str {
        match self {
            Value::Nat(_) => "decN",
            Value::Str(_) => "decS",
            Value::Char(_) => "decC",
            Value::ArrNat(_) => "decArrN",
            Value::ArrStr(_) => "decArrS",
            Value::ArrArrNat(_) => "decArrArrN",
            Value::OptStr(_) => "decOptS",
            Value::PairNatStr(..) => "decPairNS",
        }
    }

    fn nat(&self) -> Nat {
        match self {
            Value::Nat(n) => n.parse().unwrap(),
            other => panic!("not a Nat: {other:?}"),
        }
    }

    fn str(&self) -> &str {
        match self {
            Value::Str(s) => s,
            other => panic!("not a String: {other:?}"),
        }
    }

    fn nats(&self) -> Vec<Nat> {
        match self {
            Value::ArrNat(xs) => xs.iter().map(|x| x.parse().unwrap()).collect(),
            other => panic!("not an Array Nat: {other:?}"),
        }
    }

    fn strs(&self) -> Vec<String> {
        match self {
            Value::ArrStr(xs) => xs.clone(),
            other => panic!("not an Array String: {other:?}"),
        }
    }
}

const PRELUDE: &str = r#"
def decN (t : String) : Nat := t.toNat!
def decS (t : String) : String :=
  if t.isEmpty then "" else String.ofList ((t.splitOn ".").map fun d => Char.ofNat d.toNat!)
def decC (t : String) : Char := Char.ofNat t.toNat!
def decArr {α : Type} (sep : String) (f : String → α) (t : String) : Array α :=
  match t.splitOn ":" with
  | n :: rest => if n.toNat! == 0 then #[] else (((":".intercalate rest).splitOn sep).map f).toArray
  | [] => #[]
def decArrN (t : String) : Array Nat := decArr "." decN t
def decArrS (t : String) : Array String := decArr "," decS t
def decArrArrN (t : String) : Array (Array Nat) := decArr "/" decArrN t
def decOptS (t : String) : Option String := if t == "none" then none else some (decS (t.drop 5).toString)
def decPairNS (t : String) : Nat × String :=
  match t.splitOn "," with
  | [n, s] => (decN n, decS s)
  | _ => (0, "")
def codes (s : String) : String := toString (s.toList.map Char.toNat)
def showArr {α : Type} (f : α → String) (xs : Array α) : String := "[" ++ ", ".intercalate (xs.toList.map f) ++ "]"
def showOpt {α : Type} (f : α → String) : Option α → String
  | some x => "some " ++ f x
  | none => "none"
"#;

type RustFn = fn(&[Value]) -> String;

struct Case {
    lean: &'static str,
    /// Lean code printing the result `r` in the format of `rust`.
    show: &'static str,
    rust: RustFn,
    inputs: Vec<Vec<Value>>,
}

fn show_arr<T>(xs: &[T], f: impl Fn(&T) -> String) -> String {
    format!("[{}]", xs.iter().map(f).collect::<Vec<_>>().join(", "))
}

fn show_opt<T>(o: &Option<T>, f: impl Fn(&T) -> String) -> String {
    match o {
        Some(x) => format!("some {}", f(x)),
        None => "none".to_owned(),
    }
}

const FIXED_TEXTS: &[&str] = &["", " ", "a", "a b", " a  b ", "héllo wörld", "日本 語", "🦀 🦀 x", "ab,ab", "a\u{0}b"];

fn cases() -> Vec<Case> {
    let mut rng = Rng(9);
    let mut texts: Vec<String> = FIXED_TEXTS.iter().map(|s| s.to_string()).collect();
    texts.extend((0..60).map(|_| rng.text()));
    let one_text = |texts: &[String]| texts.iter().map(|t| vec![Value::Str(t.clone())]).collect::<Vec<_>>();
    let mut arr_strs: Vec<Vec<String>> = vec![vec![], vec![String::new()], vec!["a".into(), "".into(), "🦀".into()]];
    arr_strs.extend((0..40).map(|_| (0..rng.next() % 5).map(|_| rng.text()).collect()));
    let mut arr_nats: Vec<Vec<String>> = vec![vec![], vec!["0".into()], vec!["18446744073709551616".into(), "1".into()]];
    arr_nats.extend((0..40).map(|_| (0..rng.next() % 6).map(|_| rng.nat()).collect()));
    let mut nested: Vec<Vec<Vec<String>>> = vec![vec![], vec![vec![]], vec![vec![], vec!["1".into(), "2".into()]]];
    nested.extend((0..30).map(|_| (0..rng.next() % 4).map(|_| (0..rng.next() % 4).map(|_| rng.nat()).collect()).collect()));
    let nats: Vec<String> = (0..40).map(|_| rng.nat()).chain(["0".into(), "1".into(), "9223372036854775808".into()]).collect();

    let c = |lean, show, rust: RustFn, inputs| Case { lean, show, rust, inputs };
    vec![
        c("words", "showArr codes r", |a| show_arr(&t_words(a[0].str()), |s| codes(s)), one_text(&texts)),
        c(
            "join",
            "codes r",
            |a| codes(&t_join(&a[0].strs(), a[1].str())),
            arr_strs.iter().zip(texts.iter().cycle()).map(|(xs, sep)| vec![Value::ArrStr(xs.clone()), Value::Str(sep.clone())]).collect(),
        ),
        c("reverseWords", "codes r", |a| codes(&t_reverse_words(a[0].str())), one_text(&texts)),
        c(
            "countChar",
            "toString r",
            |a| match &a[1] {
                Value::Char(ch) => t_count_char(a[0].str(), *ch).to_string(),
                _ => unreachable!(),
            },
            texts.iter().zip(['a', ' ', '🦀', 'é', 'x'].iter().cycle()).map(|(t, ch)| vec![Value::Str(t.clone()), Value::Char(*ch)]).collect(),
        ),
        c("upper", "codes r", |a| codes(&t_upper(a[0].str())), one_text(&texts)),
        c("hashString", "toString r", |a| t_hash(a[0].str()).to_string(), one_text(&texts)),
        c(
            "hashPair",
            "toString r",
            |a| t_hash_pair(a[0].str(), a[1].nat()).to_string(),
            texts.iter().zip(nats.iter().cycle()).map(|(t, n)| vec![Value::Str(t.clone()), Value::Nat(n.clone())]).collect(),
        ),
        c(
            "find",
            "showOpt toString r",
            |a| show_opt(&t_find(&a[0].strs(), a[1].str()), |n| n.to_string()),
            arr_strs
                .iter()
                .enumerate()
                .map(|(i, xs)| {
                    let needle = if i % 2 == 0 { xs.first().cloned().unwrap_or_default() } else { "zz".to_owned() };
                    vec![Value::ArrStr(xs.clone()), Value::Str(needle)]
                })
                .collect(),
        ),
        c(
            "stats",
            "toString r.1 ++ \",\" ++ toString r.2",
            |a| {
                let (total, largest) = t_stats(&a[0].nats());
                format!("{total},{largest}")
            },
            arr_nats.iter().map(|xs| vec![Value::ArrNat(xs.clone())]).collect(),
        ),
        c(
            "nested",
            "showArr toString r",
            |a| match &a[0] {
                Value::ArrArrNat(xss) => {
                    let xss: Vec<Vec<Nat>> = xss.iter().map(|xs| xs.iter().map(|x| x.parse().unwrap()).collect()).collect();
                    show_arr(&t_nested(&xss), |n| n.to_string())
                }
                _ => unreachable!(),
            },
            nested.iter().map(|x| vec![Value::ArrArrNat(x.clone())]).collect(),
        ),
        c(
            "optionText",
            "codes r",
            |a| match &a[0] {
                Value::OptStr(o) => codes(&t_option(o.clone())),
                _ => unreachable!(),
            },
            texts.iter().enumerate().map(|(i, t)| vec![Value::OptStr(if i % 3 == 0 { None } else { Some(t.clone()) })]).collect(),
        ),
        c(
            "swap",
            "codes r.1 ++ \",\" ++ toString r.2",
            |a| match &a[0] {
                Value::PairNatStr(n, s) => {
                    let (s, n) = t_swap((n.parse::<Nat>().unwrap(), s.clone()));
                    format!("{},{n}", codes(&s))
                }
                _ => unreachable!(),
            },
            texts.iter().zip(nats.iter().cycle()).map(|(t, n)| vec![Value::PairNatStr(n.clone(), t.clone())]).collect(),
        ),
        c(
            "lengths",
            "toString r.1 ++ \",\" ++ toString r.2",
            |a| {
                let (chars, bytes) = t_lengths(a[0].str());
                format!("{chars},{bytes}")
            },
            one_text(&texts),
        ),
        c(
            "setOrPush",
            "showArr toString r",
            |a| show_arr(&t_set_or_push(&a[0].nats(), a[1].nat(), a[2].nat()), |n| n.to_string()),
            arr_nats
                .iter()
                .enumerate()
                .map(|(i, xs)| vec![Value::ArrNat(xs.clone()), Value::Nat((i % 7).to_string()), Value::Nat(nats[i % nats.len()].clone())])
                .collect(),
        ),
        c(
            "getBang",
            "toString r",
            |a| t_get_bang(&a[0].nats(), a[1].nat()).to_string(),
            arr_nats.iter().filter(|xs| !xs.is_empty()).map(|xs| vec![Value::ArrNat(xs.clone()), Value::Nat((xs.len() - 1).to_string())]).collect(),
        ),
        c(
            "starts",
            "toString r",
            |a| t_starts(a[0].str(), a[1].str()).to_string(),
            texts.iter().zip(texts.iter().rev()).map(|(s, p)| vec![Value::Str(s.clone()), Value::Str(p.chars().take(2).collect())]).collect(),
        ),
        c(
            "toNat?",
            "showOpt toString r",
            |a| show_opt(&t_to_nat(a[0].str()), |n| n.to_string()),
            texts.iter().cloned().chain(nats.iter().cloned()).chain(["1_000".into(), "12a".into()]).map(|t| vec![Value::Str(t)]).collect(),
        ),
        c("showNat", "codes r", |a| codes(&t_show(a[0].nat())), nats.iter().map(|n| vec![Value::Nat(n.clone())]).collect()),
        c("chars", "showArr (fun c => toString c.toNat) r", |a| show_arr(&t_chars(a[0].str()), |c| (*c as u32).to_string()), one_text(&texts)),
        c(
            "replace",
            "codes r",
            |a| codes(&t_replace(a[0].str(), a[1].str(), a[2].str())),
            texts
                .iter()
                .enumerate()
                .map(|(i, t)| {
                    let pattern = ["a", " ", "ab", "🦀", "é", "zz", "  "][i % 7];
                    let replacement = ["", "X", "日本", "  "][i % 4];
                    vec![Value::Str(t.clone()), Value::Str(pattern.into()), Value::Str(replacement.into())]
                })
                .collect(),
        ),
        c("trim", "codes r", |a| codes(&t_trim(a[0].str())), {
            let mut rows = one_text(&texts);
            rows.extend(["\t a \n", "\u{a0}x\u{a0}", "   ", "\r\n"].iter().map(|t| vec![Value::Str(t.to_string())]));
            rows
        }),
        c(
            "dropTake",
            "codes r",
            |a| codes(&t_drop_take(a[0].str(), a[1].nat())),
            texts.iter().enumerate().map(|(i, t)| vec![Value::Str(t.clone()), Value::Nat((i % 17).to_string())]).collect(),
        ),
        c("arrayToString", "codes r", |a| codes(&t_array_to_string(&a[0].nats())), arr_nats.iter().map(|xs| vec![Value::ArrNat(xs.clone())]).collect()),
        c("toNatBang", "toString r", |a| t_to_nat_bang(a[0].str()).to_string(), nats.iter().map(|n| vec![Value::Str(n.clone())]).collect()),
        c("split", "showArr codes r", |a| show_arr(&t_split(a[0].str()), |s| codes(s)), one_text(&texts)),
        c(
            "pairs",
            "showArr (fun p => toString p.1 ++ \":\" ++ codes p.2) r",
            |a| show_arr(&t_pairs(&a[0].strs()), |(i, s)| format!("{i}:{}", codes(s))),
            arr_strs.iter().map(|xs| vec![Value::ArrStr(xs.clone())]).collect(),
        ),
    ]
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

fn run_lean(source: &str) -> String {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("differential-text-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("Oracle.lean");
    std::fs::write(&file, source).unwrap();
    let output = Command::new(lean_binary()).arg(&file).output().expect("cannot run lean");
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    assert!(output.status.success(), "lean failed on {}:\n{stdout}\n{}", file.display(), String::from_utf8_lossy(&output.stderr));
    let _ = std::fs::remove_dir_all(&dir);
    stdout
}

/// Results of the first round of calls, and the change in live objects over a second round.
fn run_rust(rust: RustFn, inputs: &[Vec<Value>]) -> Result<(Vec<String>, isize), String> {
    let (tx, rx) = std::sync::mpsc::channel();
    let inputs = inputs.to_vec();
    std::thread::spawn(move || {
        let results: Vec<String> = inputs
            .iter()
            .map(|row| std::panic::catch_unwind(|| rust(row)).unwrap_or_else(|_| "PANIC".to_owned()))
            .collect();
        let start = inlean::__rt::live_objects();
        for (row, result) in inputs.iter().zip(&results) {
            if result != "PANIC" {
                let _ = rust(row);
            }
        }
        let _ = tx.send((results, inlean::__rt::live_objects() - start));
    });
    rx.recv_timeout(Duration::from_secs(20)).map_err(|_| "did not finish within 20 s".to_owned())
}

#[test]
fn text_functions_agree_with_lean_and_do_not_leak() {
    let fixture = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lean/text.lean");
    let mut source = std::fs::read_to_string(&fixture).unwrap();
    source.push_str(PRELUDE);
    let cases = cases();
    for case in &cases {
        let names = ["a", "b", "c"];
        let rows: Vec<String> = case.inputs.iter().map(|r| r.iter().map(Value::encode).collect::<Vec<_>>().join(";")).collect();
        let _ = writeln!(source, "#eval show IO Unit from do");
        let _ = writeln!(source, "  IO.println \"@@ {}\"", case.lean);
        let _ = writeln!(source, "  for row in \"{}\".splitOn \"|\" do", rows.join("|"));
        let _ = writeln!(source, "    let fs := row.splitOn \";\"");
        for (i, value) in case.inputs[0].iter().enumerate() {
            let _ = writeln!(source, "    let {} := {} fs[{i}]!", names[i], value.decoder());
        }
        let _ = writeln!(source, "    let r := {} {}", case.lean, names[..case.inputs[0].len()].join(" "));
        let _ = writeln!(source, "    IO.println ({})", case.show);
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
    for (case, (name, lean)) in cases.iter().zip(&sections) {
        assert_eq!(name, case.lean);
        assert_eq!(lean.len(), case.inputs.len(), "{name}");
        match run_rust(case.rust, &case.inputs) {
            Err(message) => failures.push(format!("{name}: {message}")),
            Ok((rust, leaked)) => {
                if leaked != 0 {
                    failures.push(format!("{name}: {leaked} objects leaked over {} calls", case.inputs.len()));
                }
                for ((row, rust), lean) in case.inputs.iter().zip(&rust).zip(lean) {
                    checked += 1;
                    if rust != lean {
                        failures.push(format!("{name}({row:?}): Rust {rust}, Lean {lean}"));
                    }
                }
            }
        }
    }
    eprintln!("checked {checked} results in {} functions against Lean", cases.len());
    assert!(failures.is_empty(), "{} failures:\n{}", failures.len(), failures.iter().take(40).cloned().collect::<Vec<_>>().join("\n"));
}

/// `arr[i]!` outside the array panics in Rust (Lean prints and continues instead).
#[test]
fn out_of_bounds_index_panics() {
    let result = std::panic::catch_unwind(|| t_get_bang(&[Nat::from(1u8)], 1u8));
    assert!(result.is_err());
    let result = std::panic::catch_unwind(|| t_get_bang(&[], 0u8));
    assert!(result.is_err());
    let big: Nat = "18446744073709551616".parse().unwrap();
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| t_get_bang(&[Nat::from(1u8)], &big)));
    assert!(result.is_err());
}

/// Lean's `panic!` is a Rust panic with Lean's message.
#[test]
#[should_panic(expected = "zero is not allowed")]
fn lean_panic_is_a_rust_panic() {
    let _ = t_checked(0u8);
}

#[test]
fn lean_panic_not_taken() {
    assert_eq!(t_checked(21u8), Nat::from(42u8));
}

/// `arr[i]!` outside the array is a Rust panic with Lean's message.
#[test]
#[should_panic(expected = "index out of bounds")]
fn out_of_bounds_get_bang_panics_with_message() {
    let _ = t_get_bang(&[Nat::from(1u8), Nat::from(2u8)], 2u8);
}

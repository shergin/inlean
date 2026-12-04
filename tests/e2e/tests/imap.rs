//! `Inlean.Map`: the runtime's map against the library's model.
//!
//! The functions of `lean/imap.lean` run twice: translated, on the runtime's map, and in Lean
//! with the library's `@[extern]` attributes removed, so that every operation runs its model.
//! The two must print the same trace, entry order included. Each run is also called a
//! second time to check that it leaves no object behind.

use inlean::Nat;
use inlean_e2e::imap::*;
use std::collections::HashMap;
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

/// Operation codes, as `runWith` reads them.
const INSERT: u64 = 0;
const ERASE: u64 = 3;
const GET: u64 = 5;
const CONTAINS: u64 = 6;
const SNAPSHOT: u64 = 7;
const REBUILD_LIST: u64 = 8;
const REBUILD_ARRAY: u64 = 9;
const FILTER: u64 = 10;
const MAP_VALUES_SHOWN: u64 = 11;
const MAP_VALUES_SHARED: u64 = 12;
const MODIFY: u64 = 13;
const ALTER: u64 = 14;
const INSERT_MANY: u64 = 15;

/// `count` operations over keys `0..keys`, in phases that alternate between growing the map
/// and erasing most of it, so that erased slots come to outnumber live ones (compaction).
fn ops(rng: &mut Rng, count: usize, keys: u64) -> String {
    let mut out = Vec::new();
    let mut after_filter = 0;
    for i in 0..count {
        let erasing = (i / 120) % 2 == 1;
        let r = rng.next() % 100;
        let code = match r {
            // Right after a filter: insert keys again, most of which it removed.
            _ if after_filter > 0 => {
                after_filter -= 1;
                INSERT
            }
            _ if i % 11 == 10 => SNAPSHOT,
            0 => REBUILD_LIST,
            1 => REBUILD_ARRAY,
            2 | 3 => {
                after_filter = 6;
                FILTER
            }
            4 => MAP_VALUES_SHOWN,
            5 => MAP_VALUES_SHARED,
            6..=8 => MODIFY,
            9..=11 => ALTER,
            12 | 13 => INSERT_MANY,
            14..=21 => GET,
            22..=25 => CONTAINS,
            _ if erasing && r < 80 => ERASE,
            _ if !erasing && r < 35 => ERASE,
            _ => INSERT,
        };
        out.push(format!("{code},{},{}", rng.next() % keys, rng.next() % 1000));
    }
    out.join(";")
}

struct Case {
    lean: String,
    rust: Box<dyn Fn() -> String>,
}

fn run_cases() -> Vec<Case> {
    let mut rng = Rng(2027);
    let mut out = Vec::new();
    let runs: Vec<(&str, fn(&str) -> String, u64)> = vec![
        ("runNat", |s| im_run_nat(s), 40),
        ("runString", |s| im_run_string(s), 40),
        ("runU64", |s| im_run_u64(s), 40),
        ("runInt", |s| im_run_int(s), 60),
        ("runKey", |s| im_run_key(s), 40),
        ("runCoarse", |s| im_run_coarse(s), 40),
        // Codes k and k + 100 are the same key in different case.
        ("runCI", |s| im_run_ci(s), 200),
        ("runArrays", |s| im_run_arrays(s), 30),
        ("runMaps", |s| im_run_maps(s), 20),
    ];
    for (name, f, keys) in runs {
        for (count, keys) in [(40usize, 5u64), (3000, keys), (3000, 17)] {
            let ops = ops(&mut rng, count, keys);
            out.push(Case { lean: format!("{name} \"{ops}\""), rust: Box::new(move || f(&ops)) });
        }
    }
    for count in [30usize, 600] {
        let ops = ops(&mut rng, count, 12);
        let o2 = ops.clone();
        out.push(Case { lean: format!("persist \"{ops}\""), rust: Box::new(move || im_persist(&o2)) });
        let o3 = ops.clone();
        out.push(Case { lean: format!("holders \"{ops}\""), rust: Box::new(move || im_holders(&o3)) });
    }
    out
}

fn sorted_entries<K: ToString, V>(m: &HashMap<K, V>, f: impl Fn(&V) -> String) -> String {
    let mut xs: Vec<String> = m.iter().map(|(k, v)| format!("{}={}", k.to_string(), f(v))).collect();
    xs.sort();
    format!("[{}]", xs.join(","))
}

const LEAN_SORTED: &str = r#"
def decPairs {κ α : Type} (fk : String → κ) (fv : String → α) (t : String) : List (κ × α) :=
  if t.isEmpty then [] else (t.splitOn ";").map fun e => match e.splitOn "=" with
    | [k, v] => (fk k, fv v)
    | _ => (fk "", fv "")
def decStrs (t : String) : Array String := if t.isEmpty then #[] else (t.splitOn ",").toArray
def sortedEntries {κ α : Type} (fk : κ → String) (f : α → String) (m : Map κ α) : String :=
  "[" ++ ",".intercalate ((m.toList.map (fun p => fk p.1 ++ "=" ++ f p.2)).mergeSort (· ≤ ·)) ++ "]"
"#;

fn boundary_cases() -> Vec<Case> {
    let mut rng = Rng(9);
    let mut out = Vec::new();
    for n in [0usize, 1, 50, 3000] {
        let m: HashMap<String, Nat> = (0..n).map(|i| (format!("k{i}"), Nat::from(rng.next() % 1000))).collect();
        // Literal lists of thousands of entries exceed Lean's recursion depth; parse them.
        let lean_map = format!(
            "(Map.ofList (decPairs id String.toNat! \"{}\") : Map String Nat)",
            m.iter().map(|(k, v)| format!("{k}={v}")).collect::<Vec<_>>().join(";")
        );
        let m2 = m.clone();
        out.push(Case {
            lean: format!("let r := bdSummary {lean_map}; s!\"{{r.1}} {{r.2.1}} {{r.2.2}}\""),
            rust: Box::new(move || {
                let (size, (sum, has)) = im_bd_summary(&m2);
                format!("{size} {sum} {has}")
            }),
        });
        out.push(Case {
            lean: format!("sortedEntries id toString (bdBuild {n})"),
            rust: Box::new(move || sorted_entries(&im_bd_build(n), |v| v.to_string())),
        });
        let mu: HashMap<Nat, Vec<String>> = (0..n.min(400)).map(|i| (Nat::from(i), (0..i % 3).map(|j| format!("s{j}")).collect())).collect();
        let lean_mu = format!(
            "(Map.ofList (decPairs String.toNat! decStrs \"{}\") : Map Nat (Array String))",
            mu.iter().map(|(k, v)| format!("{k}={}", v.join(","))).collect::<Vec<_>>().join(";")
        );
        let k = (n / 2) as u64;
        let mu2 = mu.clone();
        out.push(Case {
            lean: format!("sortedEntries toString (fun xs => toString xs.toList) (bdUpdate {lean_mu} {k})"),
            rust: Box::new(move || sorted_entries(&im_bd_update(&mu2, k), |v| format!("[{}]", v.join(", ")))),
        });
        let stock: HashMap<String, Nat> = (0..n.min(300)).map(|i| (format!("item{}", i % 50), Nat::from(i))).collect();
        let index: HashMap<Nat, String> = (0..n.min(300)).map(|i| (Nat::from(i), format!("i{i}"))).collect();
        let lean_store = format!(
            "{{ owner := \"o\", stock := Map.ofList (decPairs id String.toNat! \"{}\"), index := Map.ofList (decPairs String.toNat! id \"{}\") }}",
            stock.iter().map(|(k, v)| format!("{k}={v}")).collect::<Vec<_>>().join(";"),
            index.iter().map(|(k, v)| format!("{k}={v}")).collect::<Vec<_>>().join(";")
        );
        let (st2, ix2) = (stock.clone(), index.clone());
        out.push(Case {
            lean: format!("let r := bdStore {lean_store} \"item7\"; r.1.owner ++ sortedEntries id toString r.1.stock ++ sortedEntries toString id r.1.index ++ toString r.2"),
            rust: Box::new(move || {
                let s = Store { owner: "o".into(), stock: st2.clone(), index: ix2.clone() };
                let (s2, n) = im_bd_store(&s, "item7");
                format!("{}{}{}{n}", s2.owner, sorted_entries(&s2.stock, |v| v.to_string()), sorted_entries(&s2.index, |v| v.clone()))
            }),
        });
        let ms: Vec<HashMap<Nat, String>> = (0..3).map(|j| (0..n.min(200) / (j + 1)).map(|i| (Nat::from(i), format!("v{i}"))).collect()).collect();
        let lean_ms = format!(
            "#[{}]",
            ms.iter()
                .map(|m| format!("Map.ofList (decPairs String.toNat! id \"{}\")", m.iter().map(|(k, v)| format!("{k}={v}")).collect::<Vec<_>>().join(";")))
                .collect::<Vec<_>>()
                .join(", ")
        );
        let (ms2, m3) = (ms.clone(), m.clone());
        out.push(Case {
            lean: format!("let r := bdNested ({lean_ms} : Array (Map Nat String)) (some {lean_map}); toString r.1.toList ++ toString r.2"),
            rust: Box::new(move || {
                let (sizes, n) = im_bd_nested(&ms2, Some(m3.clone()));
                format!("[{}]{n}", sizes.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", "))
            }),
        });
    }
    out.push(Case {
        lean: "let r := bdEmpty 0; toString r.1.size ++ toString (r.2.map (·.size)).toList".to_owned(),
        rust: Box::new(|| {
            let (m, ms) = im_bd_empty(0u8);
            format!("{}[{}]", m.len(), ms.iter().map(|m| m.len().to_string()).collect::<Vec<_>>().join(", "))
        }),
    });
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

/// The library with its `@[extern]` attributes removed, so that Lean runs the model.
fn model_library() -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../crates/inlean-codegen/lean/Inlean.lean");
    let library = std::fs::read_to_string(&path).unwrap();
    let stripped: Vec<&str> = library.lines().filter(|l| !l.trim_start().starts_with("@[extern")).collect();
    assert!(stripped.len() < library.lines().count(), "the library has no `@[extern]` lines to remove");
    stripped.join("\n")
}

#[test]
fn runtime_map_agrees_with_the_model_without_leaks() {
    let fixture = std::fs::read_to_string(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lean/imap.lean")).unwrap();
    let mut source = model_library();
    source.push('\n');
    source.push_str(&fixture.lines().filter(|l| !l.starts_with("import Inlean")).collect::<Vec<_>>().join("\n"));
    source.push_str(LEAN_SORTED);
    let mut cases = run_cases();
    cases.extend(boundary_cases());
    for case in &cases {
        let _ = writeln!(source, "#eval IO.println (\"@@\\n\" ++ ({}))", case.lean);
    }
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("imap-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("Oracle.lean");
    std::fs::write(&file, &source).unwrap();
    let output = Command::new(lean_binary()).arg(&file).output().expect("cannot run lean");
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    assert!(
        output.status.success(),
        "lean failed on {} (the model, with `@[extern]` removed):\n{}",
        file.display(),
        stdout.lines().filter(|l| l.contains("error")).take(5).collect::<Vec<_>>().join("\n")
    );
    let _ = std::fs::remove_dir_all(&dir);
    let lean: Vec<&str> = stdout.split("@@\n").skip(1).map(|s| s.trim_end_matches('\n')).collect();
    assert_eq!(lean.len(), cases.len());
    let mut failures = Vec::new();
    for (i, (case, lean)) in cases.iter().zip(&lean).enumerate() {
        // The oracle's output loses trailing newlines when it is split; compare without them.
        let rust = (case.rust)().trim_end_matches('\n').to_owned();
        if rust != *lean {
            if std::env::var_os("IMAP_DUMP").is_some() {
                let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
                std::fs::write(d.join(format!("imap-case{i}-rust.txt")), &rust).unwrap();
                std::fs::write(d.join(format!("imap-case{i}-model.txt")), lean).unwrap();
                std::fs::write(d.join(format!("imap-case{i}-ops.txt")), &case.lean).unwrap();
            }
            let at = rust.bytes().zip(lean.bytes()).position(|(a, b)| a != b).unwrap_or(rust.len().min(lean.len()));
            let from = rust[..at].rfind('\n').map_or(0, |p| p + 1);
            let line_end = |s: &str| s[from..].find('\n').map_or(s.len(), |p| from + p);
            failures.push(format!(
                "case {i} ({}): first difference at byte {at}\n    Rust  {}\n    Model {}",
                &case.lean[..case.lean.len().min(60)],
                &rust[from..line_end(&rust).min(from + 300)],
                &lean[from.min(lean.len())..line_end(lean).min(from + 300)]
            ));
            continue;
        }
        let start = inlean::__rt::live_objects();
        let _ = (case.rust)();
        let leaked = inlean::__rt::live_objects() - start;
        if leaked != 0 {
            failures.push(format!("case {i}: {leaked} objects leaked ({})", &case.lean[..case.lean.len().min(60)]));
        }
    }
    eprintln!("checked {} runs against the model", cases.len());
    assert!(failures.is_empty(), "{} failures:\n{}", failures.len(), failures.join("\n"));
}

#[test]
fn proofs_block_runs() {
    assert_eq!(inlean_e2e::imap_proofs::imp_lookup(3u8, 4u8), Some(Nat::from(4u8)));
}

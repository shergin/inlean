//! `Std.HashMap` and `Std.HashSet` translated with the rest of Lean's code, against Lean
//! itself, with thousands of entries (several resizes) and a leak check per function.

use inlean::{Int, Nat};
use inlean_e2e::maps::*;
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

fn word(rng: &mut Rng, vocabulary: u64) -> String {
    let k = rng.next() % vocabulary;
    match k % 4 {
        0 => format!("w{k}"),
        1 => format!("é{k}🦀"),
        2 => format!("日本{k}"),
        _ => if k % 8 == 3 { String::new() } else { format!("{k}x") },
    }
}

fn nat_key(rng: &mut Rng, range: u64) -> String {
    let k = rng.next() % range;
    match k % 3 {
        0 => k.to_string(),
        1 => (k as u128 + (1u128 << 64)).to_string(),
        _ => (k as u128 * 1_000_000_007_000_000_007).to_string(),
    }
}

fn nats(xs: &[String]) -> Vec<Nat> {
    xs.iter().map(|x| x.parse().unwrap()).collect()
}

fn enc_nats(xs: &[String]) -> String {
    format!("\"{}\"", xs.join(","))
}

fn enc_strs(xs: &[String]) -> String {
    format!("\"{}#{}\"", xs.len(), xs.join("|"))
}

const PRELUDE: &str = r##"
def decNats (t : String) : Array Nat := if t.isEmpty then #[] else ((t.splitOn ",").map String.toNat!).toArray
def decStrs (t : String) : Array String :=
  match t.splitOn "#" with
  | [n, rest] => if n.toNat! == 0 then #[] else (rest.splitOn "|").toArray
  | _ => #[]
def decU64s (t : String) : Array UInt64 := (decNats t).map Nat.toUInt64
def decInts (t : String) : Array Int := if t.isEmpty then #[] else ((t.splitOn ",").map String.toInt!).toArray
def decPairsSN (t : String) : Array (String × Nat) :=
  (decStrs t).map fun p => match p.splitOn "=" with | [s, n] => (s, n.toNat!) | _ => ("", 0)
def decPairsUS (t : String) : Array (UInt32 × String) :=
  (decStrs t).map fun p => match p.splitOn "=" with | [n, s] => (n.toNat!.toUInt32, s) | _ => (0, "")
def showList {α : Type} (f : α → String) (xs : Array α) : String := "[" ++ ",".intercalate (xs.toList.map f) ++ "]"
def showOptNat : Option Nat → String | some n => toString n | none => "-"
"##;

struct Case {
    lean: String,
    rust: Box<dyn Fn() -> String>,
}

fn show_list<T>(xs: &[T], f: impl Fn(&T) -> String) -> String {
    format!("[{}]", xs.iter().map(f).collect::<Vec<_>>().join(","))
}

fn cases() -> Vec<Case> {
    let mut rng = Rng(42);
    let mut out = Vec::new();

    // Word counts: 4000 words over 700 distinct ones.
    let words: Vec<String> = (0..4000).map(|_| word(&mut rng, 700)).collect();
    {
        let words = words.clone();
        out.push(Case {
            lean: format!("showList (fun p => p.1 ++ \"=\" ++ toString p.2) (countWords (decStrs {}))", enc_strs(&words)),
            rust: Box::new(move || show_list(&hm_count_words(&words), |(w, n)| format!("{w}={n}"))),
        });
    }

    // Nat keys with duplicates, erasures and probes.
    let keys: Vec<String> = (0..3000).map(|_| nat_key(&mut rng, 2500)).collect();
    let erase: Vec<String> = (0..1000).map(|_| nat_key(&mut rng, 2500)).collect();
    let probe: Vec<String> = (0..500).map(|_| nat_key(&mut rng, 3000)).collect();
    {
        let (k, e, p) = (nats(&keys), nats(&erase), nats(&probe));
        out.push(Case {
            lean: format!(
                "let r := natOps (decNats {}) (decNats {}) (decNats {}); toString r.1 ++ \";\" ++ showList showOptNat r.2.1 ++ \";\" ++ showList toString r.2.2.1 ++ \";\" ++ toString r.2.2.2",
                enc_nats(&keys),
                enc_nats(&erase),
                enc_nats(&probe)
            ),
            rust: Box::new(move || {
                let (size, (found, (contains, folded))) = hm_nat_ops(&k, &e, &p);
                format!(
                    "{size};{};{};{folded}",
                    show_list(&found, |o| o.as_ref().map_or("-".to_owned(), |n| n.to_string())),
                    show_list(&contains, |b| b.to_string())
                )
            }),
        });
    }

    // UInt64 keys, filtered.
    let u64s: Vec<u64> = (0..3000).map(|_| if rng.next() % 4 == 0 { rng.next() % 100 } else { rng.next() }).collect();
    {
        let enc = format!("\"{}\"", u64s.iter().map(u64::to_string).collect::<Vec<_>>().join(","));
        let u64s = u64s.clone();
        out.push(Case {
            lean: format!("showList (fun p => toString p.1 ++ \"=\" ++ toString p.2) (u64Map (decU64s {enc}))"),
            rust: Box::new(move || show_list(&hm_u64_map(&u64s), |(k, v)| format!("{k}={v}"))),
        });
    }

    // Iteration order: both sides run the same code, so even the unsorted order must agree.
    let unsorted: Vec<String> = (0..2500).map(|_| nat_key(&mut rng, 2000)).collect();
    {
        let k = nats(&unsorted);
        out.push(Case {
            lean: format!("showList (fun p => toString p.1 ++ \"=\" ++ toString p.2) (unsortedEntries (decNats {}))", enc_nats(&unsorted)),
            rust: Box::new(move || show_list(&hm_unsorted_entries(&k), |(a, b)| format!("{a}={b}"))),
        });
    }
    let strings: Vec<String> = (0..2000).map(|_| word(&mut rng, 1500)).collect();
    {
        let s = strings.clone();
        out.push(Case {
            lean: format!("showList id (unsortedStrings (decStrs {}))", enc_strs(&strings)),
            rust: Box::new(move || show_list(&hm_unsorted_strings(&s), |w| w.clone())),
        });
    }

    // Sets.
    let xs: Vec<String> = (0..1500).map(|_| word(&mut rng, 1000)).collect();
    let ys: Vec<String> = (0..1500).map(|_| word(&mut rng, 1000)).collect();
    for (a, b) in [(xs.clone(), ys.clone()), (Vec::new(), ys.clone()), (xs.clone(), Vec::new())] {
        out.push(Case {
            lean: format!(
                "let r := setOps (decStrs {}) (decStrs {}); toString r.1 ++ \";\" ++ toString r.2.1 ++ \";\" ++ showList id r.2.2.1 ++ \";\" ++ toString r.2.2.2",
                enc_strs(&a),
                enc_strs(&b)
            ),
            rust: Box::new(move || {
                let (size, (after, (common, has_empty))) = hs_ops(&a, &b);
                format!("{size};{after};{};{has_empty}", show_list(&common, |w| w.clone()))
            }),
        });
    }

    // A map inside a structure that stays in Lean.
    let ops: Vec<(String, Nat)> = (0..2000).map(|_| (word(&mut rng, 400), Nat::from(rng.next() % 1000))).collect();
    let removed: Vec<String> = (0..300).map(|_| word(&mut rng, 400)).collect();
    {
        let enc_ops: Vec<String> = ops.iter().map(|(w, n)| format!("{w}={n}")).collect();
        let (ops, removed2) = (ops.clone(), removed.clone());
        out.push(Case {
            lean: format!(
                "let r := inventory (decPairsSN {}) (decStrs {}); toString r.1 ++ \";\" ++ showList (fun p => p.1 ++ \"=\" ++ toString p.2) r.2",
                enc_strs(&enc_ops),
                enc_strs(&removed)
            ),
            rust: Box::new(move || {
                let (total, items) = hm_inventory(&ops, &removed2);
                format!("{total};{}", show_list(&items, |(w, n)| format!("{w}={n}")))
            }),
        });
    }

    // A structure key deriving `Hashable` and `BEq`.
    let skeys: Vec<(u32, String)> = (0..2000).map(|_| ((rng.next() % 300) as u32, word(&mut rng, 20))).collect();
    let sprobe: Vec<(u32, String)> = (0..300).map(|_| ((rng.next() % 320) as u32, word(&mut rng, 22))).collect();
    {
        let enc = |xs: &[(u32, String)]| enc_strs(&xs.iter().map(|(a, b)| format!("{a}={b}")).collect::<Vec<_>>());
        let lean = format!("let r := structKey (decPairsUS {}) (decPairsUS {}); toString r.1 ++ \";\" ++ showList toString r.2", enc(&skeys), enc(&sprobe));
        out.push(Case {
            lean,
            rust: Box::new(move || {
                let (size, found) = hm_struct_key(&skeys, &sprobe);
                format!("{size};{}", show_list(&found, |n| n.to_string()))
            }),
        });
    }

    // `Int` keys; keys that all share one hash; keys equal up to ASCII case.
    let ints: Vec<String> = (0..2000)
        .map(|_| {
            let k = (rng.next() % 600) as i128 - 300;
            if k % 4 == 0 { (k * 1_000_000_007_000_000_007).to_string() } else { k.to_string() }
        })
        .collect();
    let coarse: Vec<String> = (0..2000).map(|_| (rng.next() % 300).to_string()).collect();
    let names: Vec<String> = (0..2000)
        .map(|_| {
            let k = rng.next() % 200;
            match rng.next() % 4 {
                0 => format!("key{k}"),
                1 => format!("KEY{k}"),
                2 => format!("Key{k}é"),
                _ => format!("kEy{k}É"),
            }
        })
        .collect();
    {
        let lean = format!(
            "let r := oddKeys (decInts \"{}\") (decNats {}) (decStrs {}); showList (fun p => toString p.1 ++ \"=\" ++ toString p.2) r.1 ++ \";\" ++ showList (fun p => toString p.1 ++ \"=\" ++ toString p.2) r.2.1 ++ \";\" ++ showList (fun p => p.1 ++ \"=\" ++ toString p.2) r.2.2",
            ints.join(","),
            enc_nats(&coarse),
            enc_strs(&names)
        );
        let i: Vec<Int> = ints.iter().map(|x| x.parse().unwrap()).collect();
        let c = nats(&coarse);
        out.push(Case {
            lean,
            rust: Box::new(move || {
                let (ints, (coarse, names)) = hm_odd_keys(&i, &c, &names);
                format!(
                    "{};{};{}",
                    show_list(&ints, |(k, v)| format!("{k}={v}")),
                    show_list(&coarse, |(k, v)| format!("{k}={v}")),
                    show_list(&names, |(k, v)| format!("{k}={v}"))
                )
            }),
        });
    }
    out
}

fn lean_binary() -> PathBuf {
    let toolchain = match std::env::var_os("INLEAN_LEAN_TOOLCHAIN") {
        Some(dir) => PathBuf::from(dir),
        None => inlean_codegen::lean::toolchain()
            .unwrap_or_else(|e| panic!("no Lean toolchain: INLEAN_LEAN_TOOLCHAIN is not set, and inlean-codegen has none: {e}")),
    };
    toolchain.join("bin").join("lean")
}

#[test]
fn hash_maps_and_sets_agree_with_lean_without_leaks() {
    let mut source = std::fs::read_to_string(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lean/maps.lean")).unwrap();
    source.push_str(PRELUDE);
    let cases = cases();
    for case in &cases {
        let _ = writeln!(source, "#eval IO.println (\"@@\\n\" ++ ({}))", case.lean);
    }
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("maps-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("Oracle.lean");
    std::fs::write(&file, &source).unwrap();
    let output = Command::new(lean_binary()).arg(&file).output().expect("cannot run lean");
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    assert!(output.status.success(), "lean failed on {}:\n{}\n{}", file.display(), &stdout[..stdout.len().min(3000)], String::from_utf8_lossy(&output.stderr));
    let _ = std::fs::remove_dir_all(&dir);
    let lean: Vec<&str> = stdout.split("@@\n").skip(1).map(|s| s.trim_end_matches('\n')).collect();
    assert_eq!(lean.len(), cases.len());
    assert!(lean[0].len() > 5000 && lean[3].len() > 5000, "the maps should be large");
    let mut failures = Vec::new();
    for (i, (case, lean)) in cases.iter().zip(&lean).enumerate() {
        let rust = (case.rust)();
        if rust != *lean {
            let at = rust.bytes().zip(lean.bytes()).position(|(a, b)| a != b).unwrap_or(rust.len().min(lean.len()));
            let from = at.saturating_sub(60);
            failures.push(format!(
                "case {i}: differ at byte {at}:\n    Rust ...{}\n    Lean ...{}",
                rust.get(from..(at + 60).min(rust.len())).unwrap_or("?"),
                lean.get(from..(at + 60).min(lean.len())).unwrap_or("?")
            ));
        }
        let start = inlean::__rt::live_objects();
        let _ = (case.rust)();
        let leaked = inlean::__rt::live_objects() - start;
        if leaked != 0 {
            failures.push(format!("case {i}: {leaked} objects leaked"));
        }
    }
    assert!(failures.is_empty(), "{} failures:\n{}", failures.len(), failures.join("\n"));
}

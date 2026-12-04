//! Generated structs, enums and generic structs as keys of maps and sets at the boundary,
//! against Lean in both directions, with leak checks.

use inlean::Nat;
use inlean_e2e::keys::*;
use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::Command;

fn coord_show(c: &Coord) -> String {
    format!("{}/{}/{}", c.x, c.y, c.label)
}

fn dir_show(d: &Dir) -> String {
    format!("{d:?}")
}

fn cell_show(c: &Cell) -> String {
    match c {
        Cell::Empty => "Empty".to_owned(),
        Cell::Wall { height } => format!("Wall {height}"),
        Cell::Item { name, count } => format!("Item {name} {count}"),
    }
}

fn sorted(mut xs: Vec<String>) -> String {
    xs.sort();
    format!("{{{}}}", xs.join(","))
}

/// The Rust mirror of `coordsBuild`.
fn coords(n: u64) -> HashMap<Coord, Nat> {
    (0..n)
        .map(|i| {
            let c = Coord { x: (i as u32 as i32).wrapping_sub(50), y: ((i * 7 % 13) as i32).wrapping_neg(), label: format!("c{}", i % 9) };
            (c, Nat::from(i * i))
        })
        .collect()
}

fn lean_cell(c: &Cell) -> String {
    match c {
        Cell::Empty => "Cell.empty".to_owned(),
        Cell::Wall { height } => format!("(Cell.wall {height})"),
        Cell::Item { name, count } => format!("(Cell.item {name:?} {count})"),
    }
}

fn lean_dir(d: &Dir) -> String {
    format!("Dir.{}", format!("{d:?}").to_lowercase())
}

struct Case {
    lean: String,
    rust: Box<dyn Fn() -> String>,
}

fn cases() -> Vec<Case> {
    let mut out: Vec<Case> = Vec::new();
    for n in [0u64, 1, 30, 2000] {
        // Rust builds, Lean reads every entry.
        let m = coords(n);
        // Large literal lists exceed Lean's recursion depth, so the entries are parsed.
        let lean_map = format!(
            "(Std.HashMap.ofList (decCoords \"{}\"))",
            m.iter().map(|(k, v)| format!("{},{},{},{v}", k.x, k.y, k.label)).collect::<Vec<_>>().join(";")
        );
        let m2 = m.clone();
        out.push(Case { lean: format!("coordsDigest {lean_map}"), rust: Box::new(move || ky_coords_digest(&m2)) });
        // Lean builds, Rust reads every entry and compares with its own mirror.
        out.push(Case {
            lean: format!("coordsDigest (coordsBuild {n})"),
            rust: Box::new(move || {
                let m = ky_coords_build(n);
                assert_eq!(m, coords(n), "the map Lean built differs from the Rust mirror");
                sorted(m.iter().map(|(k, v)| format!("{}={v}", coord_show(k))).collect())
            }),
        });
    }
    // A map keyed by an enum-like type, with arrays of a sum type as values.
    let all_dirs = [Dir::North, Dir::East, Dir::South, Dir::West];
    for k in 0..4usize {
        let m: HashMap<Dir, Vec<Cell>> = all_dirs[..k]
            .iter()
            .enumerate()
            .map(|(i, d)| (d.clone(), (0..i).map(|j| if j % 2 == 0 { Cell::Wall { height: j as u8 } } else { Cell::Item { name: format!("i{j}"), count: Nat::from(j as u64) } }).collect()))
            .collect();
        let d = all_dirs[(k + 1) % 4].clone();
        let lean_map = format!(
            "(Std.HashMap.ofList [{}])",
            m.iter().map(|(k, v)| format!("({}, #[{}])", lean_dir(k), v.iter().map(lean_cell).collect::<Vec<_>>().join(", "))).collect::<Vec<_>>().join(", ")
        );
        let (m2, d2) = (m.clone(), d.clone());
        out.push(Case {
            lean: format!(
                "let r := dirs {lean_map} {}; sortedShow (r.1.toList.map (fun p => p.1.show ++ \"=\" ++ \",\".intercalate (p.2.toList.map Cell.show))) ++ \";\" ++ r.2",
                lean_dir(&d)
            ),
            rust: Box::new(move || {
                let (m3, digest) = ky_dirs(&m2, &d2);
                let shown = sorted(m3.iter().map(|(k, v)| format!("{}={}", dir_show(k), v.iter().map(cell_show).collect::<Vec<_>>().join(","))).collect());
                format!("{shown};{digest}")
            }),
        });
    }
    // A set of a sum type.
    for n in [0usize, 3, 300] {
        let s: HashSet<Cell> = (0..n)
            .map(|i| match i % 3 {
                0 => Cell::Empty,
                1 => Cell::Wall { height: (i % 256) as u8 },
                _ => Cell::Item { name: format!("é{i}"), count: Nat::from(i as u64 * 1_000_000_000_000) },
            })
            .collect();
        let extra = Cell::Item { name: "new".into(), count: Nat::from(7u8) };
        let lean_set = format!("(Std.HashSet.ofList [{}])", s.iter().map(lean_cell).collect::<Vec<_>>().join(", "));
        let (s2, e2) = (s.clone(), extra.clone());
        out.push(Case {
            lean: format!(
                "let r := cells {lean_set} {}; sortedShow (r.1.toList.map Cell.show) ++ \";\" ++ r.2.1 ++ \";\" ++ toString r.2.2",
                lean_cell(&extra)
            ),
            rust: Box::new(move || {
                let (s3, (digest, has_empty)) = ky_cells(&s2, &e2);
                format!("{};{digest};{has_empty}", sorted(s3.iter().map(cell_show).collect()))
            }),
        });
    }
    // Generic struct keys at two instantiations.
    for n in [0u64, 4, 300] {
        let m: HashMap<Tagged<String>, Tagged<Nat>> =
            (0..n).map(|i| (Tagged { tag: format!("t{}", i % 7), id: i }, Tagged { tag: Nat::from(i * 3 % 11), id: i * 1000 })).collect();
        let lean_map = format!(
            "(Std.HashMap.ofList [{}])",
            m.iter()
                .map(|(k, v)| format!("(({{ tag := {:?}, id := {} }} : Tagged String), ({{ tag := {}, id := {} }} : Tagged Nat))", k.tag, k.id, v.tag, v.id))
                .collect::<Vec<_>>()
                .join(", ")
        );
        let m2 = m.clone();
        out.push(Case {
            lean: format!(
                "let r := tagged {lean_map}; sortedShow (r.1.toList.map (fun p => toString p.1.tag ++ \":\" ++ toString p.1.id ++ \"=\" ++ p.2)) ++ \";\" ++ r.2"
            ),
            rust: Box::new(move || {
                let (inverse, digest) = ky_tagged(&m2);
                format!("{};{digest}", sorted(inverse.iter().map(|(k, v)| format!("{}:{}={v}", k.tag, k.id)).collect()))
            }),
        });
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
fn generated_types_as_keys_agree_with_lean_without_leaks() {
    let mut source = std::fs::read_to_string(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lean/keys.lean")).unwrap();
    source.push_str("\n-- Generated by tests/keys.rs\n");
    source.push_str(
        "def decCoords (t : String) : List (Coord × Nat) :=\n  if t.isEmpty then [] else (t.splitOn \";\").map fun e => match e.splitOn \",\" with\n    | [x, y, l, v] => (⟨Int32.ofInt x.toInt!, Int32.ofInt y.toInt!, l⟩, v.toNat!)\n    | _ => (⟨0, 0, \"\"⟩, 0)\n",
    );
    let cases = cases();
    for case in &cases {
        let _ = writeln!(source, "#eval IO.println (\"@@\\n\" ++ ({}))", case.lean);
    }
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("keys-{}", std::process::id()));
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
            failures.push(format!("case {i}:\n    Rust {}\n    Lean {}", &rust[..rust.len().min(300)], &lean[..lean.len().min(300)]));
            continue;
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

/// The derives that make these types keys.
#[test]
fn key_types_are_eq_and_hash() {
    fn assert_key<T: Eq + std::hash::Hash + Clone + std::fmt::Debug>() {}
    assert_key::<Coord>();
    assert_key::<Dir>();
    assert_key::<Cell>();
    assert_key::<Tagged<String>>();
    assert_key::<Tagged<Nat>>();
}

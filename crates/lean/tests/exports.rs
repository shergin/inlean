//! This crate exports every public name of `inlean`, so that it cannot fall behind when `inlean`
//! gains an item. Both crates spell their surface out in `pub use` lists; the check compares
//! the names the two lists make public, leaving out those `inlean` hides with `#[doc(hidden)]`.

use std::collections::BTreeSet;
use std::path::Path;

/// The names that the `pub use` items of the Rust source `source` make public, each with
/// whether the item is `#[doc(hidden)]`.
fn exports(source: &str) -> Vec<(String, bool)> {
    let mut out = Vec::new();
    let mut hidden = false;
    let mut item: Option<String> = None;
    for line in source.lines() {
        let line = line.split("//").next().unwrap().trim();
        if let Some(text) = &mut item {
            text.push(' ');
            text.push_str(line);
        } else if line.starts_with("pub use ") {
            item = Some(line.to_owned());
        } else {
            if line == "#[doc(hidden)]" {
                hidden = true;
            } else if !line.is_empty() && !line.starts_with("#[") {
                hidden = false;
            }
            continue;
        }
        let text = item.as_ref().unwrap();
        if !text.ends_with(';') {
            continue;
        }
        let tree = text.trim_start_matches("pub use ").trim_end_matches(';');
        let names = match tree.find('{') {
            Some(open) => &tree[open + 1..tree.rfind('}').expect("a closing brace")],
            None => tree,
        };
        for name in names.split(',').map(str::trim).filter(|n| !n.is_empty()) {
            let public = match name.split_once(" as ") {
                Some((_, alias)) => alias.trim(),
                None => name.rsplit("::").next().unwrap(),
            };
            out.push((public.to_owned(), hidden));
        }
        item = None;
        hidden = false;
    }
    out
}

fn read(path: &Path) -> String {
    std::fs::read_to_string(path).unwrap_or_else(|e| panic!("reading {}: {e}", path.display()))
}

#[test]
fn every_public_name_of_inlean_is_exported() {
    let crates = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let inlean = exports(&read(&crates.join("inlean/src/lib.rs")));
    let lean = exports(&read(&crates.join("lean/src/lib.rs")));

    let wanted: BTreeSet<&str> = inlean.iter().filter(|(_, hidden)| !hidden).map(|(n, _)| n.as_str()).collect();
    let have: BTreeSet<&str> = lean.iter().map(|(n, _)| n.as_str()).collect();
    // The parser is checked against what is known to be there, so that a change in how the
    // lists are written cannot make it find nothing and pass.
    for name in ["lean", "lean_file", "Nat", "Int", "Primitive"] {
        assert!(wanted.contains(name), "`{name}` not found among the public names of crates/inlean/src/lib.rs: {wanted:?}");
    }
    assert!(have.contains("__rt"), "`__rt` not found among the names of crates/lean/src/lib.rs: {have:?}");

    let missing: Vec<&str> = wanted.difference(&have).copied().collect();
    assert!(
        missing.is_empty(),
        "`inlean` exports {missing:?}, which `lean` does not: add each to the `pub use` lists of \
         crates/lean/src/lib.rs (for a macro, export under its name the hidden `__lean_crate_*` \
         variant of `inlean`, whose expansions name `::lean`)"
    );
}

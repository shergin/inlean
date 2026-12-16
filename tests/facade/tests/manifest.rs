//! This crate, and `tests/facade-numeric`, must not depend on `inlean` itself. Its point is that what a block written with
//! `lean::` expands to names nothing through `::inlean`; with `inlean` in any dependency table
//! (dev-dependencies too, which the tests in `tests/` get in their extern prelude), a path to
//! `::inlean` would resolve and the crate would build even where a user's would not.

/// The dependencies on `inlean` in the manifest `toml`, as the lines that declare them.
fn inlean_dependencies(toml: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut in_dependencies = false;
    for line in toml.lines() {
        let line = line.split('#').next().unwrap().trim();
        if line.starts_with('[') {
            let header = line.trim_matches(|c| c == '[' || c == ']');
            let mut parts = header.rsplit('.');
            let last = parts.next().unwrap_or("").trim().trim_matches('"');
            if last.ends_with("dependencies") {
                in_dependencies = true;
            } else {
                // `[dependencies.inlean]` and the like.
                in_dependencies = false;
                let table = parts.next().unwrap_or("").trim();
                if table.ends_with("dependencies") && last == "inlean" {
                    found.push(line.to_owned());
                }
            }
            continue;
        }
        if !in_dependencies {
            continue;
        }
        if let Some((key, value)) = line.split_once('=') {
            let key = key.trim().trim_matches('"');
            // `inlean = ...`, `inlean.workspace = true`, or another name for the package.
            let renamed = value.replace(' ', "").contains("package=\"inlean\"");
            if key == "inlean" || key.starts_with("inlean.") || renamed {
                found.push(line.to_owned());
            }
        }
    }
    found
}

/// This crate and `tests/facade-numeric`, which tests the `lean` crate in the same way.
#[test]
fn the_crates_do_not_depend_on_inlean() {
    for path in [concat!(env!("CARGO_MANIFEST_DIR"), "/Cargo.toml"), concat!(env!("CARGO_MANIFEST_DIR"), "/../facade-numeric/Cargo.toml")] {
        let manifest = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("reading {path}: {e}"));
        let found = inlean_dependencies(&manifest);
        assert!(
            found.is_empty(),
            "{path} depends on `inlean` ({found:?}). The crate tests the `lean` crate alone: with \
             `inlean` as a dependency of any kind, generated code that wrongly names `::inlean` \
             would still build there. Remove it; reach everything through `lean::` instead \
             (`inlean-numeric` is fine: it brings `inlean` in only transitively)."
        );
    }
}

/// The check finds each way a manifest can name `inlean`, and nothing else.
#[test]
fn the_check_finds_a_dependency_on_inlean() {
    for toml in [
        "[dependencies]\ninlean = { path = \"../../crates/inlean\" }",
        "[dev-dependencies]\ninlean = \"0.2\"",
        "[build-dependencies]\ninlean.workspace = true",
        "[target.'cfg(unix)'.dependencies]\ninlean = \"0.2\"",
        "[dependencies]\nother = { package = \"inlean\", version = \"0.2\" }",
        "[dev-dependencies.inlean]\npath = \"../../crates/inlean\"",
    ] {
        assert_eq!(inlean_dependencies(toml).len(), 1, "not found in:\n{toml}");
    }
    let clean = "[package.metadata.inlean.types]\n\"Point\" = \"crate::P\"\n[dependencies]\nlean = \"0.2\"\ninlean-numeric = \"0.2\"";
    assert!(inlean_dependencies(clean).is_empty());
}

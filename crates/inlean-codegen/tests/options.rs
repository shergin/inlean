//! `Options::from_manifest`: the crate's choices under `[package.metadata.inlean]`.

use inlean_codegen::Options;

fn trusts(manifest: &str) -> bool {
    Options::from_manifest(manifest).trust_compiler
}

#[test]
fn absent_or_empty() {
    assert!(!trusts(""));
    assert!(!trusts("[package]\nname = \"x\"\nversion = \"0.1.0\"\n"));
    assert!(!trusts("[package.metadata.inlean]\n"));
}

#[test]
fn true_and_false() {
    assert!(trusts("[package]\nname = \"x\"\n\n[package.metadata.inlean]\ntrust-compiler = true\n"));
    assert!(!trusts("[package.metadata.inlean]\ntrust-compiler = false\n"));
    // Anything but `true` is not true.
    assert!(!trusts("[package.metadata.inlean]\ntrust-compiler = \"true\"\n"));
    assert!(!trusts("[package.metadata.inlean]\ntrust-compiler = 1\n"));
    // The last value wins, as it is the one a reader of the file sees last.
    assert!(!trusts("[package.metadata.inlean]\ntrust-compiler = true\ntrust-compiler = false\n"));
}

#[test]
fn comments() {
    assert!(trusts("[package.metadata.inlean] # options\ntrust-compiler = true # yes\n"));
    assert!(!trusts("[package.metadata.inlean]\n# trust-compiler = true\n"));
    assert!(!trusts("# [package.metadata.inlean]\ntrust-compiler = true\n"));
}

#[test]
fn other_sections_before_and_after() {
    let manifest = "\
[package]
name = \"x\"
version = \"0.1.0\"

[package.metadata.docs.rs]
all-features = true

[package.metadata.inlean]
trust-compiler = true

[dependencies]
inlean = \"0.1\"

[dev-dependencies]
trust-compiler = \"1\"
";
    assert!(trusts(manifest));
    // A key of the same name in another section does not count.
    assert!(!trusts("[dependencies]\ntrust-compiler = true\n"));
    assert!(!trusts("[package.metadata.inlean.extra]\ntrust-compiler = true\n"));
    assert!(!trusts("[package.metadata]\ntrust-compiler = true\n"));
    // A section after ours ends it.
    assert!(!trusts("[package.metadata.inlean]\n[features]\ntrust-compiler = true\n"));
}

#[test]
fn whitespace_variants() {
    assert!(trusts("[package.metadata.inlean]\ntrust-compiler=true\n"));
    assert!(trusts("  [package.metadata.inlean]  \n   trust-compiler   =   true   \n"));
    assert!(trusts("[package.metadata.inlean]\r\ntrust-compiler = true\r\n"));
    assert!(trusts("[package.metadata.inlean]\n\ttrust-compiler\t=\ttrue\n"));
}

/// Other spellings that TOML gives the same meaning. Cargo reads all of them; a user who
/// writes one of these and finds the option ignored has no message to go by.
#[test]
fn equivalent_toml_spellings() {
    let spellings = [
        "[package.metadata]\ninlean = { trust-compiler = true }\n",
        "[package.metadata]\ninlean.trust-compiler = true\n",
        "[package]\nname = \"x\"\nmetadata.inlean.trust-compiler = true\n",
        "[ package.metadata.inlean ]\ntrust-compiler = true\n",
        "[package.metadata.inlean]\n\"trust-compiler\" = true\n",
    ];
    let ignored: Vec<&str> = spellings.iter().copied().filter(|m| !trusts(m)).collect();
    assert!(ignored.is_empty(), "valid TOML that sets the option is ignored:\n{}", ignored.join("---\n"));
}

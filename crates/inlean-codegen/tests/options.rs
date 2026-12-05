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

fn types(manifest: &str) -> Vec<(String, String)> {
    Options::from_manifest(manifest).types
}

fn pairs(list: &[(&str, &str)]) -> Vec<(String, String)> {
    list.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect()
}

/// `[package.metadata.inlean.types]`: Lean types as written, quoted keys with spaces and
/// dots, in every TOML spelling of the table.
#[test]
fn primitive_types() {
    assert!(types("").is_empty());
    assert!(types("[package.metadata.inlean]\ntrust-compiler = true\n").is_empty());
    let header = "[package.metadata.inlean.types]\n\"BitVec 256\" = \"crate::U256Primitive\"\nNat = \"::big::NatPrimitive\"\n";
    assert_eq!(types(header), pairs(&[("BitVec 256", "crate::U256Primitive"), ("Nat", "::big::NatPrimitive")]));
    // A dotted Lean name stays one key when quoted.
    assert_eq!(
        types("[package.metadata.inlean.types]\n\"Std.HashMap String Nat\" = 'crate::Primitive'\n"),
        pairs(&[("Std.HashMap String Nat", "crate::Primitive")])
    );
    // Runs of spaces in the Lean type count as one.
    assert_eq!(types("[package.metadata.inlean.types]\n\"BitVec   256\" = \"crate::B\"\n"), pairs(&[("BitVec 256", "crate::B")]));
    // Dotted keys and inline tables.
    assert_eq!(types("[package.metadata.inlean]\ntypes.\"BitVec 64\" = \"crate::B\"\n"), pairs(&[("BitVec 64", "crate::B")]));
    assert_eq!(
        types("[package.metadata.inlean]\ntypes = { \"BitVec 256\" = \"crate::A\", Nat = \"crate::B\" }\n"),
        pairs(&[("BitVec 256", "crate::A"), ("Nat", "crate::B")])
    );
    // A `#` inside quotes is not a comment.
    assert_eq!(types("[package.metadata.inlean.types]\n\"A#B\" = \"crate::B\" # comment\n"), pairs(&[("A#B", "crate::B")]));
    // Other tables are ignored, and the trust option still reads.
    let both = "[package.metadata.inlean]\ntrust-compiler = true\n[package.metadata.inlean.types]\nNat = \"crate::B\"\n[dependencies]\nNat = \"1\"\n";
    let options = Options::from_manifest(both);
    assert!(options.trust_compiler);
    assert_eq!(options.types, pairs(&[("Nat", "crate::B")]));
}

/// A path that is not rooted, or not a plain path, is rejected before Lean runs, with a
/// message that names the Lean type and the path.
#[test]
fn primitive_paths_are_checked() {
    use inlean_codegen::Failure;
    for path in ["U256Primitive", "self::U256Primitive", "super::B", "crate::B<u8>", "crate:: B", "", "crate::B;", "std::B"] {
        let options = Options { types: vec![("BitVec 256".into(), path.into())], ..Options::default() };
        match inlean_codegen::expand("def x : Nat := 1", "m", "::inlean::__rt", &options) {
            Err(Failure::Rejected(diagnostics)) => {
                let message = &diagnostics[0].message;
                assert!(message.contains(&format!("`{path}`")) && message.contains("`BitVec 256`"), "{path}: {message}");
                assert!(message.contains("implements `inlean::Primitive`, starting with `crate::` or `::`"), "{path}: {message}");
            }
            Err(Failure::Unavailable(e)) => panic!("{path}: Lean was needed: {e}"),
            Ok(_) => panic!("{path} was accepted"),
        }
    }
}

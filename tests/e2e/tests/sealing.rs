//! What code in the module of a block cannot do with a structure that carries a proof: each
//! program in `tests/ui-sealed` tries to have a value that Lean did not make.
//!
//! The errors are rustc's, and their wording changes from release to release, so there is no
//! `.stderr` to compare exactly. As in `crates/inlean-numeric/tests/ui.rs`, trybuild builds copies
//! of the programs with `TRYBUILD=overwrite`, which fails a case that compiles and records the
//! errors of one that does not, and the test then checks only the code of the error, which each
//! program names in its first line.
//!
//! Two more programs call the functions of an expansion that are not meant to be called.
//!
//! E0080 is the assertion of the runtime's `Value::from_scalar`. It is raised when the call is
//! instantiated, which `cargo check` does not do. trybuild builds the programs instead when there
//! is a `pass` case, so there is one.

use inlean_codegen::{expand, Options};
use std::path::Path;
use std::{env, fs};

/// The message of the assertion.
const FORGED: &str = "inlean: only Lean code makes a value of a type that carries a proof";

/// A block of numbers, with a function bound to it that takes a value that carries a proof.
const BOUND: &str = "structure Even where\n  n : UInt32\n  h : n % 2 = 0\n\
                     @[extern \"log\"] def log (e : Even) : UInt32 := e.n\n\
                     @[export half] def half (e : Even) : UInt32 := log e / 2\n";

/// A program that runs `call` beside the expansion of [`BOUND`] in the module `hidden`. trybuild
/// builds programs without this crate's `[package.metadata]`, so the block is expanded here, with
/// the trusted function named.
fn beside_the_expansion(call: &str) -> String {
    let options = Options { trusted: vec![("log".into(), "crate::log".into())], ..Options::default() };
    let expansion = expand(BOUND, "hidden", "::inlean::__rt", &options).unwrap_or_else(|e| panic!("{e:?}"));
    format!("// E0133\npub fn log(e: Even) -> u32 {{\n    e.n()\n}}\n\n{}\nfn main() {{\n    {call}\n}}\n", expansion.code)
}

#[test]
fn sealing() {
    let cases = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/ui-sealed");
    let scratch = Path::new(env!("CARGO_TARGET_TMPDIR")).join("inlean-e2e-ui-sealed");
    let _ = fs::remove_dir_all(&scratch);
    fs::create_dir_all(&scratch).unwrap();
    let mut copies = Vec::new();
    for entry in fs::read_dir(cases).unwrap() {
        let path = entry.unwrap().path();
        let copy = scratch.join(path.file_name().unwrap());
        fs::copy(&path, &copy).unwrap();
        copies.push(copy);
    }
    // The functions of a block take numbers for values that Lean proved something of: its own, and
    // the one that stands before a trusted function.
    for (name, call) in [("hidden_function", "hidden::l_half(3);"), ("before_a_trusted_function", "hidden_l_log(3);")] {
        let program = scratch.join(name).with_extension("rs");
        fs::write(&program, beside_the_expansion(call)).unwrap();
        copies.push(program);
    }
    copies.sort();
    assert_eq!(copies.len(), 9);

    // The only test of this binary, so no other test sees the variable.
    env::set_var("TRYBUILD", "overwrite");
    {
        let t = trybuild::TestCases::new();
        t.pass("tests/ui-pass/sealed.rs");
        for copy in &copies {
            t.compile_fail(copy);
        }
        // The cases run when `t` is dropped, and a case that compiles fails the test there.
    }

    for copy in &copies {
        let program = fs::read_to_string(copy).unwrap();
        let code = program.lines().next().unwrap().strip_prefix("// ").unwrap();
        let stderr = fs::read_to_string(copy.with_extension("stderr")).unwrap();
        // Every error, so that nothing else is what stops the program. Releases differ in how many
        // they report.
        let errors: Vec<&str> = stderr.lines().filter(|line| line.starts_with("error")).collect();
        let expected = format!("error[{code}]");
        assert!(!errors.is_empty() && errors.iter().all(|e| e.starts_with(&expected)), "{}:\n{stderr}", copy.display());
        if code == "E0080" {
            assert!(stderr.contains(FORGED), "{}:\n{stderr}", copy.display());
        }
    }
}

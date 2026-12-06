//! A `Uint` marker whose width is not 64 bits for each limb does not compile once its
//! conversions are used: each program in `tests/ui` calls one conversion of `Uint<160, 3>`.
//!
//! The error is raised when the conversion is instantiated, after type checking, so
//! `cargo check` does not report it. trybuild only checks when every case is `compile_fail`
//! and builds when there is a `pass` case, so `tests/ui-pass` has one.
//!
//! The rest of what the compiler prints changes from release to release, and CI runs the
//! stable release, so there is no `.stderr` to compare exactly. trybuild still builds the
//! programs, with the workspace's lockfile and this crate's features: it runs on copies of
//! them with `TRYBUILD=overwrite`, which fails a case that compiles and records the errors of
//! one that does not, and the test then checks only the text this project writes, the
//! message of the assertion.

#![cfg(feature = "ruint-1")]

use std::path::{Path, PathBuf};
use std::{env, fs};

/// The message of the assertion in `inlean_numeric::ruint_1`, the one part of the errors that
/// does not depend on the compiler.
const MESSAGE: &str = "inlean-numeric: a `Uint` for a `BitVec` has 64 bits for each limb";

fn copy_cases(from: &Path, to: &Path) -> Vec<PathBuf> {
    let _ = fs::remove_dir_all(to);
    fs::create_dir_all(to).unwrap();
    let mut cases = Vec::new();
    for entry in fs::read_dir(from).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_some_and(|e| e == "rs") {
            let copy = to.join(path.file_name().unwrap());
            fs::copy(&path, &copy).unwrap();
            cases.push(copy);
        }
    }
    cases.sort();
    cases
}

#[test]
fn ui() {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    let scratch = Path::new(env!("CARGO_TARGET_TMPDIR")).join("inlean-numeric-ui");
    let cases = copy_cases(&manifest.join("tests/ui"), &scratch);
    assert_eq!(cases.len(), 2);

    // The only test of this binary, so no other test sees the variable.
    env::set_var("TRYBUILD", "overwrite");
    {
        let t = trybuild::TestCases::new();
        t.pass("tests/ui-pass/*.rs");
        for case in &cases {
            t.compile_fail(case);
        }
        // The cases run when `t` is dropped, and a case that compiles fails the test there.
    }

    for case in &cases {
        let stderr = fs::read_to_string(case.with_extension("stderr")).unwrap();
        assert!(stderr.contains(MESSAGE), "the errors of {} do not give the message:\n{stderr}", case.display());
    }
}

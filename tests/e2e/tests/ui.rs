//! Snippets that must not compile, with the error at the right place, and snippets that
//! must compile cleanly under `#![deny(warnings)]`.

#[test]
fn ui() {
    let t = trybuild::TestCases::new();
    t.compile_fail("tests/ui/*.rs");
    t.pass("tests/ui-pass/*.rs");
}

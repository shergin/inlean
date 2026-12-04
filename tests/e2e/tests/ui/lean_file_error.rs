// trybuild compiles this in a generated crate under `target/tests/trybuild/inlean-e2e`, which
// is `CARGO_MANIFEST_DIR` for `lean_file!`; the path climbs back to the source tree.
inlean::lean_file!("../../../../tests/e2e/tests/ui-lean/false_theorem.lean");

fn main() {}

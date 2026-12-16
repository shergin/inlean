//! The `rust` and `lean` blocks of the `lean` crate's README, compiled and run as the binaries
//! of `src/bin/`. The checks are those of `tests/docs`, whose `tests/docs.rs` says how to add an
//! example; they run here because the examples must build in a crate that depends on `lean` and
//! not on `inlean`.

#[path = "../../docs/tests/harness/mod.rs"]
mod harness;

use harness::{example, Block::*, Document};

/// The `rust` and `lean` blocks of each document, in order.
const DOCUMENTS: &[Document] = &[("crates/lean/README.md", &[Whole(example!("lean_readme"))])];

fn checked() -> Vec<String> {
    DOCUMENTS.iter().map(|(doc, _)| doc.to_string()).collect()
}

#[test]
fn every_block_is_compiled_or_listed() {
    harness::every_block_is_compiled_or_listed(DOCUMENTS, &checked());
}

#[test]
fn examples_print_what_the_documents_say() {
    harness::examples_print_what_the_documents_say(DOCUMENTS);
}

#[test]
fn toml_entries_are_in_cargo_toml() {
    harness::toml_entries_are_in_cargo_toml(&checked());
}

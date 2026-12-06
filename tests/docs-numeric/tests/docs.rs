//! The `rust` and `lean` blocks of the documents about `inlean-numeric`, compiled and run as the
//! binaries of `src/bin/`, and their `toml` blocks, checked against what the crate builds. The
//! checks are those of `tests/docs`, whose `tests/docs.rs` says how to add an example; that
//! crate leaves these documents to this one.

#[path = "../../docs/tests/harness/mod.rs"]
mod harness;

use harness::{example, Block::*, Document};

/// The `rust` and `lean` blocks of each document, in order.
const DOCUMENTS: &[Document] = &[
    ("docs/guide/numeric.md", &[Whole(example!("numeric_types"))]),
    ("crates/inlean-numeric/README.md", &[Whole(example!("numeric_types"))]),
];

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

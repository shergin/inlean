//! The `rust` and `lean` blocks of README.md and docs/guide/*.md, compiled and run as the
//! binaries of `src/bin/`, and the `toml` blocks and three error messages, checked against what
//! the crate builds.
//!
//! To add an example to a document:
//!
//! 1. Copy the block, byte for byte, to `src/bin/<name>.rs`. A block without `fn main` goes at the
//!    top of the file and a `main` that calls it goes below; a `lean` block goes into a block of
//!    such a file with what it needs to build.
//! 2. Add the block to its document's list in `DOCUMENTS`, in the order of the document:
//!    `Whole(example!("<name>"))` when the file is the block, `Part(example!("<name>"))` when the
//!    file contains it, `Fragment("<why it is not compiled>")` otherwise.
//! 3. Add the entries of the document's `toml` blocks to `Cargo.toml`.
//!
//! An error message shown in a document is checked in `ERRORS`, against a file of `tests/ui/` and
//! the `.stderr` that trybuild compares with the compiler's output (`TRYBUILD=overwrite` writes
//! it).
//!
//! What a program prints is checked with one rule: each line of the file that calls `println!`
//! and ends in a comment, `println!("{}", x); // 15`, states a line of output. The program must
//! print those lines, in that order, with any other lines between them. A comment on any other
//! line is a remark.
//!
//! A document whose examples need tables of their own in `Cargo.toml`, such as a library's type
//! for `Nat`, is checked by another crate in the same way, through the shared `harness` module:
//! it is listed in `ELSEWHERE` here and in `DOCUMENTS` there. `tests/docs-numeric` checks the
//! pages about `inlean-numeric`. A document outside README.md and the guide, which this crate
//! does not check, is listed only there: `tests/docs-numeric` checks the README of
//! `inlean-numeric`, and `tests/facade` the README of `lean`, whose example must build in a crate
//! that does not depend on `inlean`.

mod harness;

use std::path::Path;

use harness::{example, fenced_blocks, read, Block::*, Document, Fenced};

/// The `rust` and `lean` blocks of each document that has any, in order.
const DOCUMENTS: &[Document] = &[
    ("README.md", &[
        Whole(example!("readme_midpoint")),
        Whole(example!("readme_order_total")),
        Whole(example!("readme_span")),
        Whole(example!("readme_last_or")),
        Whole(example!("readme_collections")),
        Whole(example!("readme_quote")),
    ]),
    ("docs/guide/collections.md", &[
        Whole(example!("collections_total")),
        Whole(example!("collections_callbacks")),
        Whole(example!("collections_arc")),
        // The `lean` blocks of "What can be proved" and "Keys".
        Part(example!("collections_proofs")),
        Part(example!("collections_proofs")),
        Part(example!("collections_proofs")),
        Part(example!("collections_proofs")),
    ]),
    ("docs/guide/foreign-types.md", &[
        Whole(example!("foreign_counter")),
        Part(example!("foreign_token")), // lean: `Token`
    ]),
    ("docs/guide/opaque-types.md", &[
        Whole(example!("opaque_url")),
        Whole(example!("opaque_shapes")),
    ]),
    ("docs/guide/primitive-types.md", &[Part(example!("primitive_u256"))]),
    ("docs/guide/rust-functions.md", &[
        Whole(example!("rust_functions_quote")),
        Whole(example!("rust_functions_closures")),
        Part(example!("rust_functions_url_host")), // lean: `Url.host`
        Whole(example!("rust_functions_insert_all")),
        Part(example!("rust_functions_model")),    // lean: `mulDivModel`
        Part(example!("rust_functions_model")),    // `#[test] fn mul_div_matches_its_model`
    ]),
    ("docs/guide/trust.md", &[Part(example!("trust_saturating_double"))]),
    ("docs/guide/types.md", &[
        Whole(example!("types_word_counts")),
        Whole(example!("types_jobs")),
        Whole(example!("types_sorted")),
        Whole(example!("types_generic")),
    ]),
];

/// An error message that a document shows, and the file of `tests/ui/` that makes it.
struct Error {
    doc: &'static str,
    /// The file of `tests/ui/`, without `.rs`.
    name: &'static str,
    /// The path the message gives the file.
    path: &'static str,
    /// The change to the first `rust` block of the document that makes the error, when the
    /// document shows the program. The file is then the block's `lean!` call, from the top of the
    /// block to its first line `}`, with `from` replaced by `to`, and an empty `main`: so the
    /// error keeps its position, and no Rust code names an export that the failed block does not
    /// define, which Rust 1.88 reports as more errors and later releases do not.
    change: Option<(&'static str, &'static str)>,
}

const ERRORS: &[Error] = &[
    Error {
        doc: "README.md",
        name: "readme_midpoint",
        path: "src/main.rs",
        change: Some(("lo + (hi - lo) / 2", "(lo + hi) / 2")),
    },
    Error { doc: "docs/guide/blocks.md", name: "blocks_thunk", path: "src/main.rs", change: None },
    Error {
        doc: "docs/guide/trust.md",
        name: "trust_sorry",
        path: "src/main.rs",
        change: Some((":= by decide", ":= sorry")),
    },
];

/// The documents another crate checks, with the crate.
const ELSEWHERE: &[(&str, &str)] = &[("docs/guide/numeric.md", "tests/docs-numeric")];

/// The documents this crate checks: README.md and the guide, but those of `ELSEWHERE`.
fn checked() -> Vec<String> {
    let mut docs = harness::documents();
    docs.retain(|doc| !ELSEWHERE.iter().any(|(d, _)| d == doc));
    docs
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

/// A document left to another crate is one that crate lists.
#[test]
fn documents_elsewhere_are_checked_there() {
    let mut errors = Vec::new();
    for (doc, krate) in ELSEWHERE {
        if !harness::root().join(doc).exists() {
            errors.push(format!("{doc} is listed in ELSEWHERE but does not exist"));
        }
        let tests = read(&harness::root().join(krate).join("tests/docs.rs"));
        if !tests.contains(&format!("\"{doc}\"")) {
            errors.push(format!(
                "{doc} is left to {krate}, and {krate}/tests/docs.rs does not list it"
            ));
        }
    }
    assert!(errors.is_empty(), "\n{}\n", errors.join("\n\n"));
}

/// Whether `actual` is `shown` line for line, where a line `...` of `shown` stands for any number
/// of lines.
fn matches_with_elision(shown: &[&str], actual: &[&str]) -> bool {
    match shown.split_first() {
        None => actual.is_empty(),
        Some((first, rest)) if first.trim() == "..." => {
            (0..=actual.len()).any(|skip| matches_with_elision(rest, &actual[skip..]))
        }
        Some((first, rest)) => {
            actual.first() == Some(first) && matches_with_elision(rest, &actual[1..])
        }
    }
}

/// The error messages the documents show are those of `tests/ui/*.stderr`, which trybuild
/// checks are what the compiler prints for `tests/ui/*.rs`.
#[test]
fn error_messages() {
    let t = trybuild::TestCases::new();
    t.compile_fail("tests/ui/*.rs");
    drop(t);
    let mut errors = Vec::new();
    for Error { doc, name, path, change } in ERRORS {
        let ui = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/ui");
        if let Some((from, to)) = change {
            let block = fenced_blocks(doc).into_iter().find(|b| b.lang == "rust").unwrap();
            let file = read(&ui.join(format!("{name}.rs")));
            let end = block.text.find("\n}\n").map_or(block.text.len(), |i| i + 3);
            let call = &block.text[..end];
            let expected = format!("{}\nfn main() {{}}\n", call.replace(from, to));
            if !call.contains(from) || file != expected {
                errors.push(format!(
                    "{doc}: tests/docs/tests/ui/{name}.rs is not the `lean!` call of the rust \
                     block at line {} with `{from}` changed to `{to}`, followed by a blank line \
                     and `fn main() {{}}`: copy the call into the file and change it",
                    block.line,
                ));
            }
        }
        let shown: Vec<Fenced> = fenced_blocks(doc)
            .into_iter()
            .filter(|b| b.text.starts_with("error: "))
            .collect();
        let [shown] = &shown[..] else {
            let n = shown.len();
            errors.push(format!("{doc} has {n} error messages, and ERRORS expects one"));
            continue;
        };
        let actual =
            read(&ui.join(format!("{name}.stderr"))).replace(&format!("tests/ui/{name}.rs"), path);
        let shown_lines: Vec<&str> = shown.text.lines().collect();
        let actual_lines: Vec<&str> = actual.lines().collect();
        if !matches_with_elision(&shown_lines, &actual_lines) {
            errors.push(format!(
                "{doc}: the error message at line {} is not what tests/ui/{name}.rs makes. The \
                 compiler prints:\n{actual}",
                shown.line,
            ));
        }
    }
    assert!(errors.is_empty(), "\n{}\n", errors.join("\n\n"));
}

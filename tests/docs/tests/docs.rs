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

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// A binary of this crate, and its executable.
#[derive(Clone, Copy)]
struct Example {
    name: &'static str,
    exe: &'static str,
}

macro_rules! example {
    ($name:literal) => {
        Example { name: $name, exe: env!(concat!("CARGO_BIN_EXE_", $name)) }
    };
}

/// What becomes of a `rust` or `lean` block of a document.
enum Block {
    /// `src/bin/<name>.rs` is the block.
    Whole(Example),
    /// `src/bin/<name>.rs` contains the block.
    Part(Example),
    /// The block is not compiled, for the reason given. Every block is compiled today.
    #[allow(dead_code)]
    Fragment(&'static str),
}

use Block::*;

/// The `rust` and `lean` blocks of each document that has any, in order.
const DOCUMENTS: &[(&str, &[Block])] = &[
    ("README.md", &[
        Whole(example!("readme_midpoint")),
        Whole(example!("readme_order_total")),
        Whole(example!("collections_total")), // the first example of collections.md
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
    ("docs/guide/opaque-types.md", &[Whole(example!("opaque_url"))]),
    ("docs/guide/primitive-types.md", &[Part(example!("primitive_u256"))]),
    ("docs/guide/rust-functions.md", &[
        Whole(example!("rust_functions_quote")),
        Whole(example!("rust_functions_closures")),
        Part(example!("rust_functions_url_host")), // lean: `Url.host`
        Part(example!("rust_functions_model")),    // lean: `mulDivModel`
        Part(example!("rust_functions_model")),    // `#[test] fn mul_div_matches_its_model`
    ]),
    ("docs/guide/trust.md", &[Part(example!("trust_saturating_double"))]),
    ("docs/guide/types.md", &[
        Whole(example!("types_word_counts")),
        Whole(example!("types_jobs")),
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

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// A fenced block of a document: its language, the line of its opening fence, and its text,
/// without the indentation of the fence.
struct Fenced {
    lang: String,
    line: usize,
    text: String,
}

fn fenced_blocks(doc: &str) -> Vec<Fenced> {
    let mut blocks = Vec::new();
    let mut open: Option<(Fenced, usize)> = None;
    for (i, line) in read(&root().join(doc)).lines().enumerate() {
        let trimmed = line.trim_start();
        let indent = line.len() - trimmed.len();
        match &mut open {
            None if trimmed.starts_with("```") => {
                let lang = trimmed[3..].trim().to_owned();
                open = Some((Fenced { lang, line: i + 1, text: String::new() }, indent));
            }
            None => {}
            Some(_) if trimmed == "```" => blocks.push(open.take().unwrap().0),
            Some((block, indent)) => {
                block.text.push_str(line.get(*indent..).unwrap_or(""));
                block.text.push('\n');
            }
        }
    }
    assert!(open.is_none(), "{doc}: a fenced block is not closed");
    blocks
}

/// README.md and every page of the guide.
fn documents() -> Vec<String> {
    let mut docs = vec!["README.md".to_owned()];
    let guide = root().join("docs/guide");
    let mut pages: Vec<String> = fs::read_dir(&guide)
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .filter(|name| name.ends_with(".md"))
        .map(|name| format!("docs/guide/{name}"))
        .collect();
    pages.sort();
    docs.extend(pages);
    docs
}

fn source(example: &Example) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("src/bin").join(format!("{}.rs", example.name))
}

/// The first line at which two texts differ, for a message.
fn first_difference(doc: &str, file: &str) -> String {
    let (mut a, mut b) = (doc.lines(), file.lines());
    for n in 1.. {
        match (a.next(), b.next()) {
            (Some(x), Some(y)) if x == y => continue,
            (None, None) => return "they differ only in line endings".to_owned(),
            (x, y) => {
                let show = |l: Option<&str>| l.map_or("(no line)".to_owned(), |l| format!("`{l}`"));
                return format!("line {n} of the block is {}, of the file {}", show(x), show(y));
            }
        }
    }
    unreachable!()
}

#[test]
fn every_block_is_compiled_or_listed() {
    let mut errors = Vec::new();
    let mut used = BTreeSet::new();
    let docs = documents();
    for (doc, _) in DOCUMENTS {
        if !docs.iter().any(|d| d == doc) {
            errors.push(format!("{doc} is listed in DOCUMENTS but does not exist"));
        }
    }
    for doc in &docs {
        let blocks: Vec<Fenced> = fenced_blocks(doc)
            .into_iter()
            .filter(|b| b.lang == "rust" || b.lang == "lean")
            .collect();
        let listed = DOCUMENTS.iter().find(|(d, _)| d == doc).map_or(&[][..], |(_, l)| *l);
        if blocks.len() != listed.len() {
            let lines: Vec<String> =
                blocks.iter().map(|b| format!("{} at line {}", b.lang, b.line)).collect();
            errors.push(format!(
                "{doc} has {} `rust` and `lean` blocks ({}), and DOCUMENTS in \
                 tests/docs/tests/docs.rs lists {}: add each new block to the list, in the order \
                 of the document, and its program to tests/docs/src/bin/",
                blocks.len(),
                lines.join(", "),
                listed.len(),
            ));
            continue;
        }
        for (n, (block, entry)) in blocks.iter().zip(listed).enumerate() {
            let what = format!("{doc}, {} block {} (line {})", block.lang, n + 1, block.line);
            let (example, whole) = match entry {
                Whole(example) => (example, true),
                Part(example) => (example, false),
                Fragment(_) => continue,
            };
            used.insert(example.name);
            let path = source(example);
            let file = read(&path);
            let same = if whole { file == block.text } else { file.contains(&block.text) };
            if !same {
                let detail = if whole {
                    first_difference(&block.text, &file)
                } else {
                    "the file does not contain the block".to_owned()
                };
                errors.push(format!(
                    "{what} is not what tests/docs/src/bin/{}.rs compiles: {detail}. Copy the \
                     block into the file, or correct the document",
                    example.name,
                ));
            }
        }
    }
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("src/bin");
    for entry in fs::read_dir(dir).unwrap() {
        let name = entry.unwrap().file_name().into_string().unwrap();
        let name = name.trim_end_matches(".rs");
        if !used.contains(name) {
            errors.push(format!("tests/docs/src/bin/{name}.rs is in no list of DOCUMENTS"));
        }
    }
    assert!(errors.is_empty(), "\n{}\n", errors.join("\n\n"));
}

/// The comment at the end of a line, outside string literals.
fn trailing_comment(line: &str) -> Option<&str> {
    let mut in_string = false;
    let mut escaped = false;
    for (i, c) in line.char_indices() {
        match c {
            _ if escaped => escaped = false,
            '\\' if in_string => escaped = true,
            '"' => in_string = !in_string,
            '/' if !in_string && line[i..].starts_with("//") => return Some(line[i + 2..].trim()),
            _ => {}
        }
    }
    None
}

#[test]
fn examples_print_what_the_documents_say() {
    let mut errors = Vec::new();
    let mut run = BTreeSet::new();
    for (doc, blocks) in DOCUMENTS {
        for block in *blocks {
            let (Whole(example) | Part(example)) = block else { continue };
            if !run.insert(example.name) {
                continue;
            }
            let output = Command::new(example.exe).output().unwrap();
            let stdout = String::from_utf8(output.stdout).unwrap();
            if !output.status.success() {
                errors.push(format!(
                    "{doc}: tests/docs/src/bin/{}.rs failed, {}:\n{}{}",
                    example.name,
                    output.status,
                    stdout,
                    String::from_utf8_lossy(&output.stderr),
                ));
                continue;
            }
            let file = read(&source(example));
            let stated =
                file.lines().filter(|l| l.contains("println!(")).filter_map(trailing_comment);
            let mut printed = stdout.lines();
            for line in stated {
                if !printed.any(|p| p == line) {
                    errors.push(format!(
                        "{doc}: tests/docs/src/bin/{}.rs does not print `{line}` where its comment \
                         says so. It printed:\n{stdout}",
                        example.name,
                    ));
                    break;
                }
            }
        }
    }
    assert!(errors.is_empty(), "\n{}\n", errors.join("\n\n"));
}

/// The entries of the tables under `[package.metadata.inlean]` in a TOML text, as
/// (table, key, value).
fn inlean_entries(toml: &str) -> Vec<(String, String, String)> {
    let mut table = String::new();
    let mut entries = Vec::new();
    for line in toml.lines().map(str::trim) {
        if line.starts_with('[') {
            table = line.trim_matches(|c| c == '[' || c == ']').to_owned();
        } else if table.starts_with("package.metadata.inlean")
            && line.contains('=')
            && !line.starts_with('#')
        {
            let (key, value) = line.split_once('=').unwrap();
            entries.push((table.clone(), key.trim().to_owned(), value.trim().to_owned()));
        }
    }
    entries
}

#[test]
fn toml_entries_are_in_cargo_toml() {
    let manifest = read(&Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml"));
    let present: BTreeSet<_> = inlean_entries(&manifest).into_iter().collect();
    let mut errors = Vec::new();
    // The key of each entry, with the value and the document it was first seen with.
    let mut bound: BTreeMap<(String, String), (String, String)> = BTreeMap::new();
    for doc in documents() {
        for block in fenced_blocks(&doc).into_iter().filter(|b| b.lang == "toml") {
            for (table, key, value) in inlean_entries(&block.text) {
                let seen = bound
                    .entry((table.clone(), key.clone()))
                    .or_insert((value.clone(), doc.clone()));
                if seen.0 != value {
                    errors.push(format!(
                        "{doc} binds {key} under [{table}] to {value}, {} to {}: one crate has \
                         one set of tables, so the two examples need crates of their own",
                        seen.1, seen.0,
                    ));
                }
                if !present.contains(&(table.clone(), key.clone(), value.clone())) {
                    errors.push(format!(
                        "{doc}, toml block at line {}: `{key} = {value}` under [{table}] is not in \
                         tests/docs/Cargo.toml",
                        block.line,
                    ));
                }
            }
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

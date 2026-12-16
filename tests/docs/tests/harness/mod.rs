//! The checks of the documents' examples, shared by the crates that compile them: `tests/docs`,
//! and `tests/docs-numeric` and `tests/facade`, which include this file with `#[path]`. Each
//! crate passes the documents it checks and its list of their blocks; paths and binaries are the
//! crate's own, through `CARGO_MANIFEST_DIR` and `CARGO_BIN_EXE_<name>` as the crate that
//! includes the file sees them.

// Each crate uses the part it needs.
#![allow(dead_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// A binary of the crate, and its executable.
#[derive(Clone, Copy)]
pub struct Example {
    pub name: &'static str,
    pub exe: &'static str,
}

macro_rules! example {
    ($name:literal) => {
        $crate::harness::Example { name: $name, exe: env!(concat!("CARGO_BIN_EXE_", $name)) }
    };
}

pub(crate) use example;

/// What becomes of a `rust` or `lean` block of a document.
pub enum Block {
    /// `src/bin/<name>.rs` is the block.
    Whole(Example),
    /// `src/bin/<name>.rs` contains the block.
    Part(Example),
    /// The block is not compiled, for the reason given. Every block is compiled today.
    Fragment(&'static str),
}

use Block::*;

/// A document and its `rust` and `lean` blocks, in order.
pub type Document = (&'static str, &'static [Block]);

pub fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// The crate's directory from the root, for messages: `tests/docs`.
fn here() -> String {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    format!("tests/{}", dir.file_name().unwrap().to_str().unwrap())
}

pub fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// A fenced block of a document: its language, the line of its opening fence, and its text,
/// without the indentation of the fence.
pub struct Fenced {
    pub lang: String,
    pub line: usize,
    pub text: String,
}

pub fn fenced_blocks(doc: &str) -> Vec<Fenced> {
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
pub fn documents() -> Vec<String> {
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

/// Every `rust` and `lean` block of `docs` is listed in `listed` and is what its binary
/// compiles, and every binary of the crate is listed.
pub fn every_block_is_compiled_or_listed(listed: &[Document], docs: &[String]) {
    let here = here();
    let mut errors = Vec::new();
    let mut used = BTreeSet::new();
    for (doc, _) in listed {
        if !docs.iter().any(|d| d == doc) {
            errors.push(format!("{doc} is listed in DOCUMENTS but is not a document {here} checks"));
        }
    }
    for doc in docs {
        let blocks: Vec<Fenced> = fenced_blocks(doc)
            .into_iter()
            .filter(|b| b.lang == "rust" || b.lang == "lean")
            .collect();
        let entries = listed.iter().find(|(d, _)| d == doc).map_or(&[][..], |(_, l)| *l);
        if blocks.len() != entries.len() {
            let lines: Vec<String> =
                blocks.iter().map(|b| format!("{} at line {}", b.lang, b.line)).collect();
            errors.push(format!(
                "{doc} has {} `rust` and `lean` blocks ({}), and DOCUMENTS in \
                 {here}/tests/docs.rs lists {}: add each new block to the list, in the order \
                 of the document, and its program to {here}/src/bin/",
                blocks.len(),
                lines.join(", "),
                entries.len(),
            ));
            continue;
        }
        for (n, (block, entry)) in blocks.iter().zip(entries).enumerate() {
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
                    "{what} is not what {here}/src/bin/{}.rs compiles: {detail}. Copy the \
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
            errors.push(format!("{here}/src/bin/{name}.rs is in no list of DOCUMENTS"));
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

/// Each listed binary runs, and prints the lines its comments state.
pub fn examples_print_what_the_documents_say(listed: &[Document]) {
    let here = here();
    let mut errors = Vec::new();
    let mut run = BTreeSet::new();
    for (doc, blocks) in listed {
        for block in *blocks {
            let (Whole(example) | Part(example)) = block else { continue };
            if !run.insert(example.name) {
                continue;
            }
            let output = Command::new(example.exe).output().unwrap();
            let stdout = String::from_utf8(output.stdout).unwrap();
            if !output.status.success() {
                errors.push(format!(
                    "{doc}: {here}/src/bin/{}.rs failed, {}:\n{}{}",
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
                        "{doc}: {here}/src/bin/{}.rs does not print `{line}` where its comment \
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

/// Every entry under `[package.metadata.inlean]` in a `toml` block of `docs` is in the crate's
/// `Cargo.toml`, and no two of the documents bind one key differently.
pub fn toml_entries_are_in_cargo_toml(docs: &[String]) {
    let here = here();
    let manifest = read(&Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml"));
    let present: BTreeSet<_> = inlean_entries(&manifest).into_iter().collect();
    let mut errors = Vec::new();
    // The key of each entry, with the value and the document it was first seen with.
    let mut bound: BTreeMap<(String, String), (String, String)> = BTreeMap::new();
    for doc in docs {
        for block in fenced_blocks(doc).into_iter().filter(|b| b.lang == "toml") {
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
                         {here}/Cargo.toml",
                        block.line,
                    ));
                }
            }
        }
    }
    assert!(errors.is_empty(), "\n{}\n", errors.join("\n\n"));
}

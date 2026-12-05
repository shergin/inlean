# It feels like Rust, not like a foreign tool

You add one dependency and write Lean where you need it. Cargo builds it. An error shows at
the line of your Rust file that holds the Lean code. The editor resolves the functions and
`cargo doc` lists them.

## Why

A verified function that needs its own project, its own build step and its own command is
used once, for the one function that justified the trouble. Small functions with a property
worth proving are common, and they only get proved when doing so costs about as much as
writing a test.

## Consequences

- The Lean toolchain is found or fetched by the build. Nobody installs it by hand.
- A block is checked by the same `cargo build` that compiles everything else. No second
  command exists, so no step can be forgotten.
- Lean's messages are reported at the Rust line and column of the code they are about.
- Exported functions are ordinary Rust items: they have signatures, documentation and
  visibility like any other.
- A file of Lean can be used instead of an inline block, so that Lean's own editor support
  works on it. That is an alternative way to write the same thing, not a second workflow.

## Not this

- A command the user runs to generate or refresh code.
- A second project next to the crate, or a build script in the user's crate.
- Configuration that must exist before the first build works.
- A dependency tree of third-party crates under the macro.

## Held by

`tests/e2e/tests/forms.rs` builds blocks in every input form. `tests/e2e/tests/ui.rs`
checks, for each kind of failure, that the error is reported at the right line and column.

## Spelled today

The macros are `lean!` and `lean_file!`. When a block has no committed or cached result, the
macro finds Lean 4.36.0, or downloads it into inlean's cache directory
(`inlean-codegen/src/toolchain.rs`). Under rust-analyzer the macro answers from its cache and
never starts Lean, so a new block resolves in the editor once `cargo check` has compiled it
and its file is next edited. A
Rust function that a crate binds to a Lean declaration is an ordinary function over the
types an export uses, such as `&str`, `u64`, `Option<u64>` or a type of the crate, named
under `[package.metadata.inlean.trusted]`; it never sees a Lean object. A collection of
`import Inlean` is the standard library's own `Vec`, `VecDeque`, `HashMap` or `HashSet` in an
exported signature, and needs nothing in `Cargo.toml`.

---

Principle 1 of five. [All principles](README.md).

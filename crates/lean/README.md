# lean

**Lean 4 inside your Rust source: proofs are checked by `cargo build`, and functions compile to
plain Rust.**

[![CI](https://github.com/shergin/inlean/actions/workflows/ci.yml/badge.svg)](https://github.com/shergin/inlean/actions/workflows/ci.yml)

This crate is [inlean](https://crates.io/crates/inlean) under another name: see [This crate and
`inlean`](#this-crate-and-inlean). It is not on crates.io, which reserves the name `lean`; a
crate depends on it through git (see [Getting started](#getting-started)), or on `inlean` from
crates.io.

```rust
lean::lean! {
    @[export midpoint]
    def midpoint (lo hi : UInt32) : UInt32 := lo + (hi - lo) / 2

    theorem midpoint_ge (lo hi : UInt32) (h : lo <= hi) : lo <= midpoint lo hi := by
      grind [midpoint]

    theorem midpoint_le (lo hi : UInt32) (h : lo <= hi) : midpoint lo hi <= hi := by
      grind [midpoint]
}

fn main() {
    println!("{}", midpoint(10, 20));                       // 15
    println!("{}", midpoint(4_000_000_000, 4_000_000_002)); // 4000000001
}
```

`lean!` is a proc macro. During `cargo build` the real `lean` binary checks the block, proofs
included, and the macro translates Lean's compiled form of `midpoint` into Rust: `main` calls an
ordinary `fn midpoint(lo: u32, hi: u32) -> u32`. `@[export midpoint]` gives the function its
Rust name. Each `theorem` is a claim that Lean must prove for every pair of `u32` values with
`lo <= hi`, not for the pairs a test happens to try; `grind` is one of Lean's automatic tactics,
told here to unfold `midpoint`.

Write the midpoint the usual way, `(lo + hi) / 2`, and the first theorem is false: the sum wraps
around past `u32::MAX`, so `lo = hi = 2_147_483_648` gives 0. The build stops at that proof,
with the error at its line and column in the Rust file:

```text
error: `grind` failed
       ...
 --> src/main.rs:6:7
  |
6 |       grind [midpoint]
  |       ^^^^^^^^^^^^^^^^
```

## Why

**A proof with the overhead of a unit test.** The theorem sits next to the function, in the
Rust file, and Lean's own kernel checks it during `cargo build`. You add one dependency: no
build script, no second project, no command to run, no configuration. A proof that does not
hold is a compile error, and so are a `sorry`, an axiom beyond Lean's standard three, and
`native_decide`.

**What comes out is ordinary Rust.** Nothing of Lean is linked or shipped. A block over
fixed-width scalars expands to safe Rust; any other block calls a small runtime written in
Rust. The crate and its runtime have no third-party dependencies. Values cross as Rust types,
such as `u32`, `String`, `Vec<T>`, `Option`, `Result` and `HashMap`, and Lean structures and
inductive types become Rust structs and enums. A structure with a proof as a field becomes a
struct that only Lean code can make, and a Lean function with a type parameter a generic Rust
function.

**Your Rust takes part in the Lean code.** A crate's own type can stand for a Lean type, a Lean
declaration can run a Rust function of the crate, and Rust's own `Vec`, `VecDeque`, `HashMap`
and `HashSet` are usable inside Lean, with models in Lean that proofs use.

**Only the author needs Lean.** Commit the results to `.inlean/`, and the crate builds with no
Lean downstream, on docs.rs and offline.

**What is trusted is written down.** Your definitions are verified. Lean's compiler and the
translator and runtime are trusted, and tested against real Lean on roughly 45,000 results.
Anything more a crate trusts is one named line in its `Cargo.toml`, and appears in the
documentation of every exported function that can reach it.

## Getting started

```sh
cargo add lean --git https://github.com/shergin/inlean
```

crates.io reserves the name `lean`, so `cargo add lean` without `--git` finds nothing. A crate
published on crates.io cannot have a git dependency: it depends on `inlean` instead, with
`cargo add inlean`, and writes `inlean::lean!`.

The crate needs Rust 1.88 or later and a macOS or Linux build host, x86-64 or ARM64. It needs
Lean 4.36.0, exactly that release, only when a block has no committed or cached result. The
macro looks for it in the directory named by `INLEAN_LEAN_TOOLCHAIN`, then in elan (Lean's
toolchain manager), then in its own cache. If none has it, the macro says so on stderr and
downloads the official release once per machine: 638 MB, 2.3 GB on disk, about a minute,
checked against its published SHA-256. To avoid the download, run
`elan toolchain install leanprover/lean4:v4.36.0` first. To forbid it, set `INLEAN_OFFLINE=1`.

A block takes one of three forms:

| Form | Use it for |
| --- | --- |
| `lean::lean! { ... }` | definitions and proofs in plain ASCII; the block must lex as Rust tokens |
| `lean::lean!(r#" ... "#)` | any Lean text, with Unicode (`∀`, `≤`, `⟨⟩`) or primes (`x'`) |
| `lean::lean_file!("src/proofs.lean")` | real proofs, with Lean's own editor support |

To build without Lean downstream, commit what Lean said about each block:

```sh
INLEAN_VENDOR=1 cargo build       # write every block's result to .inlean/
INLEAN_VENDOR=check cargo build   # in CI: fail if a result is missing or differs from Lean's
```

[Building](https://github.com/shergin/inlean/blob/main/docs/guide/building.md) covers the
toolchain, editor support, build time, committed results for a published crate, and the
environment variables.

## This crate and `inlean`

The two are one library. Every item of `lean` is `inlean`'s, exported again: `lean::lean!`,
`lean::lean_file!`, `lean::Nat`, `lean::Int`, `lean::Primitive` and the rest. A type such as
`Nat` is the same type under both names. A crate depends on either and writes that one's name
before `lean!`; depending on `lean` alone is enough, because its macros generate code that names
the runtime through `lean`. `lean` has the version of the `inlean` beside it in the repository,
and depends on exactly that version.

What is named for inlean keeps its name whichever crate is used:

- the tables of a crate's `Cargo.toml` are `[package.metadata.inlean.*]`;
- the library of collections is `import Inlean`;
- the environment variables begin with `INLEAN_`;
- the results a crate commits are in `.inlean/`.

The [guide](https://github.com/shergin/inlean/blob/main/docs/guide/README.md) writes `inlean::`
throughout, and holds for this crate with `lean::` in its place. `inlean-numeric`, the
primitive types for `num-bigint` and `ruint`, is used with `lean` as it is, at the same
version: its types implement the same `Primitive` trait.

## Documentation

- [The guide](https://github.com/shergin/inlean/blob/main/docs/guide/README.md): writing a
  block, types at the boundary, your own types, Rust functions and collections in a block, what
  is proved and what is trusted, and building.
- [The principles](https://github.com/shergin/inlean/blob/main/docs/principles/README.md): what
  a user of inlean gets, in five outcomes, and how trade-offs between them are decided.
- [DESIGN.md](https://github.com/shergin/inlean/blob/main/DESIGN.md): how the pieces work,
  the measurements, and the known gaps.
- [The changelog](https://github.com/shergin/inlean/blob/main/CHANGELOG.md): what changed in
  each release, and how to upgrade.

## License

MIT OR Apache-2.0. `inlean-runtime` contains functions ported from the runtime of Lean 4
(`lean.h`), which is under the Apache License 2.0; see its
[NOTICE](https://github.com/shergin/inlean/blob/main/crates/inlean-runtime/NOTICE).

# Lean stays out of your program

What comes out is ordinary Rust, compiled with the rest of the application. Nothing of
Lean is linked or shipped. The result cross-compiles, inlines and optimizes like any crate.

## Why

A verified function that brings a runtime written in another language, a C toolchain and a
platform list of its own has changed what kind of program it is in. The cost of proving one
function should not be paid by the whole build.

## Consequences

- The runtime is written in Rust, for Rust callers only, and is as small as pure functions
  allow.
- Code over plain scalars expands to safe Rust that calls nothing but small inline
  functions.
- Lean is needed to check a block that has changed, never to run the program, and not to
  build a crate whose results are committed.
- The macro and the runtime depend on no third-party crate.

## Not this

- Linking Lean's runtime, or any C code.
- A runtime that has to be started, configured or shut down.
- Features in the runtime that only a standalone Lean program would need.

## Who needs Lean

The author of a block needs Lean; nobody downstream does. A crate keeps what Lean said about
its blocks in a directory committed with it, and a build uses those results when they are
there. The author's continuous integration checks them against Lean, so a committed result is
never older than the block it belongs to.

A result committed with a crate is trusted by whoever builds that crate, in the way generated
code checked into a repository is. The check in the author's CI is what earns that trust.

## Held by

The workspace has no third-party dependency outside the test crates. The differential
tests run the generated code with nothing of Lean in the process.

## Spelled today

`inlean-runtime` is about 5,800 lines. Lean objects are not `Send`, because Lean's
reference counts are not atomic. `inlean::Nat` and `inlean::Int` are `Send` and `Sync`
because each holds a number that nothing else counts; the cost is a copy of a large number
where Lean would share it, which is worth revisiting.

---

Principle 5 of five. [All principles](README.md).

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
- Lean is needed to build, never to run.
- The macro and the runtime depend on no third-party crate.

## Not this

- Linking Lean's runtime, or any C code.
- A runtime that has to be started, configured or shut down.
- Features in the runtime that only a standalone Lean program would need.

## Not yet true

Building a crate that uses `lean!` still needs Lean on the build machine, and so does
building anything that depends on such a crate. Results of Lean stored in the repository
and shipped with the package would remove that. It is the largest gap between this
principle and the code.

## Held by

The workspace has no third-party dependency outside the test crates. The differential
tests run the generated code with nothing of Lean in the process.

## Spelled today

`inlean-runtime` is about 3,500 lines. Lean objects are not `Send`, because Lean's
reference counts are not atomic; that limits where a `Nat` or an `Int` can go, and is a
cost of this principle worth revisiting.

---

Principle 5 of five. [All principles](README.md).

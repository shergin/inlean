# What you proved is what runs

A theorem in a block is checked on every build. The Rust that runs computes what Lean
computes for the same definition. A Rust caller cannot break an assumption a proof relies on.

## Why

A proof about one program and an executable built from another is worse than no proof,
because it is believed. This is the principle that gives the others their value, and it is
the one that must not lose a conflict.

## Consequences

- Real Lean checks every block. There is no parser or checker of our own.
- A declaration that depends on `sorry`, or on an axiom outside Lean's standard three,
  fails the build. So does one whose executed code is not the code the proofs are about.
- Real Lean is the oracle for everything generated code computes. A primitive, a
  conversion or a translation rule without a test against Lean is not finished.
- The generated code follows what Lean's compiler produced, step by step, and the runtime
  provides what Lean's runtime provides. We do not improve on either.
- An exported function is safe to call with any value of its argument types. Anything a
  caller could get wrong is rejected: a proof as an argument, a proof as a field.

## What is verified and what is trusted

A proof is about the user's definitions. Everything below them is trusted, and it is the
same kind of trust Lean asks for itself: Lean's kernel is the only thing that checks
proofs, and its compiler, its runtime and its built-in data structures are trusted to
behave as their definitions say.

inlean adds to the trusted part its translator, its runtime, and any standard data
structure it implements with a Rust type, of which there is none at the moment. That is
acceptable for building blocks whose behaviour is well understood and can be tested
exhaustively against Lean's definition. It is not acceptable for the user's own logic.
Every trusted piece is listed under *Spelled today*, and each has an oracle test.

## Not this

- Accepting a block because an earlier, different block was checked.
- A primitive that is believed correct because it is simple.
- An escape hatch that lets a caller assert a precondition instead of Lean proving it.

## On record

`panic!` and out-of-bounds `arr[i]!` panic in Rust. Lean prints a message and continues
with a default value. A violated assumption should not pass unnoticed in a program that
was verified so that it would not have one.

## Held by

The differential tests in `tests/e2e/tests/` compare every exported test function with
Lean's `#eval` on the same inputs. `crates/inlean-runtime/tests/*_oracle.rs` do the same
for the runtime's primitives. `tests/e2e/tests/ui.rs` holds one failing build for each
thing the trust policy rejects. Every end-to-end test also asserts that a call leaves no
live object behind. The runtime's own tests that need no Lean also run under Miri in CI,
which checks its `unsafe` code for undefined behaviour and leaked memory.

## Spelled today

Trusted, beyond Lean itself: the IR-to-Rust translator (`inlean-codegen`), the runtime
(`inlean-runtime`: objects, `Nat`, `Int`, strings, arrays, closures), and the conversions
at the boundary. No standard data structure is implemented with a Rust type at the moment:
the first two, `Inlean.Map` and `Inlean.UInt`, were removed on 2026-12-04 until foreign
types exist. `Std.HashMap` is Lean's own verified code, translated like any other. Opaque
types add nothing to the trusted part: Lean code cannot look inside or make a value of a type
declared `opaque Name : Type`, so a theorem about it holds for every Rust value that stands
for it, and the generator refuses a Rust type for any Lean type that is not opaque.
`bv_decide` and `native_decide` trust Lean's compiler, so they are rejected unless the
using crate sets `trust-compiler = true` under `[package.metadata.inlean]` in its
`Cargo.toml`, where a reviewer sees it.

---

Principle 3 of five. [All principles](README.md).

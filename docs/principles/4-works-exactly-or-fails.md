# It works exactly, or it fails at compile time and says why

Nothing is partly supported. What inlean cannot handle is a compile error that names the
thing, at the line where it is written.

## Why

A tool for code that has to be right loses its purpose the first time it quietly does
something approximate. And a limit is cheap to live with when it is stated in one sentence
at the place it applies.

## Consequences

- A type that cannot cross the boundary is rejected by name, with the list of types that
  can.
- A primitive the runtime lacks is named in the error, with the function that needs it.
- A feature is added whole: every case it has in Lean, tested against Lean, or not at all.
- An error is reported once, at the user's declaration, not once per library function
  that happens to be involved.

## Not this

- A fallback that behaves differently from Lean.
- A runtime failure where a compile error was possible.
- An error that points at the macro as a whole, or one produced by rustc about generated
  code the user never saw.

## Held by

`tests/e2e/tests/ui.rs` and its expected outputs: each rejection, its wording and its
position. `crates/inlean-codegen/tests/emit.rs` covers the rejection paths of the
translator.

## Spelled today

Rejected today, by name: types with parameters that are not types, indexed types, proof
fields, thunks, IO, map keys that hold a float or a map, map keys that are or hold a type
the crate names in `Cargo.toml`, opaque types with parameters, an opaque type at the
boundary that `Cargo.toml` gives no Rust type, a Rust type named for a Lean type that is not
opaque, and any primitive not yet in the runtime.

---

Principle 4 of five. [All principles](README.md).

# Lean values are Rust values

A function written in Lean takes and returns the types a Rust program already uses: `Vec`,
`String`, `HashMap`, `Result`, plain structs and enums. Those values work with the rest of
the Rust ecosystem as they are.

## Why

A boundary that speaks its own types pushes a conversion layer onto every caller. The layer
is where the mistakes go, and it makes the verified function a guest in the program instead
of a part of it.

## Consequences

- The Rust type in a signature is the one a Rust programmer would have chosen for that
  data, with Rust's naming: `snake_case` fields and parameters, `UpperCamelCase` variants.
- A structure or inductive type declared in a block becomes a Rust struct or enum with public fields
  and the derives Rust code expects. The fields are private where the structure carries a proof
  about them.
- Several Lean types may share one Rust type. The conversion is chosen from the Lean type.
- A value moves across the boundary without a copy whenever Lean's representation of it is
  the same Rust value.
- Where a standard Rust type and a Lean type mean the same thing, the Lean side may be
  *implemented by* the Rust type. See [the tensions](tensions.md).
- When the type a Rust programmer would choose is not inlean's but a crate's, such as a
  256-bit integer from a fixed-width integer library, the user's crate can name it once and
  every signature and generated type uses it.

## Not this

- Wrapper types that a caller has to learn in order to pass ordinary data.
- Handles to Lean objects in a public signature.
- Running existing Lean programs. inlean is for Lean written as part of a Rust program;
  it has no IO, no tasks and no interface for other languages.

## Held by

`tests/e2e/tests/boundary.rs`, `types.rs`, `generic.rs`, `maps.rs`, `keys.rs`, `except.rs` and
`scalars.rs` pass Rust values in and read Lean's results back for every supported type, and compare
both directions with what Lean itself computes. `tests/e2e/tests/generic_exports.rs` checks that a
value of a type the caller chooses comes back as the same value. `tests/e2e/tests/sealed.rs` does
the same for structures that carry a proof. `tests/e2e/tests/moves.rs` checks that a value given up
comes back in the same buffers.

## Spelled today

`Nat` and `Int` are `inlean::Nat` and `inlean::Int`, which convert from and to the machine integers
and, like them, are `Send` and `Sync`. `Array` and `List` are `Vec`. `Except` is `Result`.
`Std.HashMap` and `Std.HashSet` are the `std` collections. `BitVec w` is `uN` or `[u64; w/64]`. A
parameter that may own something is `impl inlean::Pass<T>`, with `T` the Rust type: the value, which
moves into Lean, or a reference, which is copied, or lent to the call when Lean holds the value
unconverted. A `String`, `Vec<u8>` or `Vec<f64>` moves without a copy at any depth, in both
directions. A type Lean passes as a scalar, such as an enumeration, crosses as that scalar. A crate
picks its own type for a Lean type with an `inlean::Primitive` named under
`[package.metadata.inlean.types]` in its `Cargo.toml`; `inlean-numeric` has those that make `Nat`,
`Int` and `BitVec` the types of `num-bigint` and `ruint`. A value of the crate's own that Lean only
carries crosses untouched: the block declares `opaque Name : Type`, the crate names the Rust type
under `[package.metadata.inlean.opaque]`, and the Rust value itself moves into Lean and back out. An
exported function with a type parameter is a generic Rust function, and a value of the type the
caller chooses crosses in the same way, with nothing in `Cargo.toml`. A structure with a proof as a
field is a struct that Rust code reads through a method for each field and `into_parts`, and that
only Lean code makes. A structure or inductive type of a block can also stand for a value of the
crate's own, named under `[package.metadata.inlean.foreign]`: Lean carries the Rust value in the
same way, the Lean definition is its model, and Rust functions of the crate bound to Lean
declarations are its operations. Such a function receives the Rust types an export returns, and `&T`
for an argument Lean lends. With `import Inlean`, a block's `Inlean.Vec`, `Inlean.VecDeque`,
`Inlean.HashMap` and `Inlean.HashSet` are Rust's `Vec`, `VecDeque`, `HashMap` and `HashSet` inside
Lean as well, or an `Arc` of one where the block instantiates it `as Arc`: the Rust value crosses
unconverted, and its operations run the standard library's code. Conversions are the `Codec` types
of `inlean-runtime`.

---

Principle 2 of five. [All principles](README.md).

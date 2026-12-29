# Choosing a level

A Rust type of the crate takes part in a block at one of three levels:

| Level | What Lean code does with the value | What is not checked | Section |
| --- | --- | --- | --- |
| primitive | computes with it as the Lean type it is converted to at each crossing | that the conversions are total and a round trip returns the same value | [Your own types](primitive-types.md) |
| opaque | carries it, unconverted, and passes it to trusted functions if any | nothing about the type; that each trusted function is a function | [Opaque types](opaque-types.md) |
| foreign | carries it, unconverted; trusted functions operate on it, and proofs use its model | nothing about the type itself; that each trusted function matches its model | [Foreign types](foreign-types.md) |

Each level has its table in `Cargo.toml`: `types`, `opaque` and `foreign`, and `trusted` for
functions. Naming a type in `opaque` or `foreign` adds no trust by itself; only an entry under
`trusted` does.

A function whose Lean code needs nothing of a type needs no level for it: a type parameter
carries a value of any Rust type that is `Clone`, with no entry in `Cargo.toml` (see [Generic
functions](types.md#generic-functions)).

Use a primitive type when the value means the same as a Lean type and Lean code should compute
with it. Use an opaque type when Lean code only stores, passes on and returns the value, and the
type needs a name in the block, because a trusted function reads it or makes one, or a type of
the block that is not generic has a field of it. Use a foreign type when Lean code needs
operations on the value that Rust implements, and proofs need to know what those operations do.

A collection of elements has two forms with the same Rust type: a collection of `import Inlean`
(see [Collections](collections.md)), and Lean's own `Array`, `List`, `Std.HashMap` and
`Std.HashSet`, which are converted at the boundary.

- A collection of `import Inlean` crosses as one small object each way, whatever its size. A
  function that takes one by value and returns it changes it in place, and one that is lent a
  collection and only reads it copies nothing. Held `as Arc`, a collection that is returned
  unchanged, kept by the caller, or read out of another collection is shared by its pointer.
  Inside Lean each operation is a call of Rust's code, reading an element converts it, and only
  the operations listed in [Collections](collections.md#operations) exist. The Rust functions
  are inlean's trusted code, tested against their models.
- Lean's own collections are rebuilt at each crossing, element by element or entry by entry: a
  `Vec` of 16 strings takes about 400 ns into Lean and back by value, a `Std.HashMap` of 16
  entries about 2.8 µs. Inside Lean they are Lean's own verified code, with all of Lean's
  library over them, and an element is read without a conversion.

Use a collection of `import Inlean` when the collection is large, crosses often, or is kept by
Rust code between calls. Use Lean's own when Lean code does most of the work on it within a
call, or needs more of Lean's library than the collection's operations. Those include a fold,
`any`, `all`, `filter`, `map` and `find?`, but each call of the function they take converts
the element it is given.

---

[Guide](README.md)

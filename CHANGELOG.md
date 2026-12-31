# Changelog

## Unreleased

### Changed

- An operation of a collection of `import Inlean` that takes the collection and returns it, such as
  `push`, `set` or `insert`, changes it inside its Lean object when nothing else refers to it. It
  used to free the object and make a new one for the result. The same goes for a trusted function
  that takes an opaque or a foreign value and returns one of the same type. The operations on one
  element of a `Vec` or a `VecDeque` are inlined into generated code. On an Apple M1 Pro, a sieve to
  10,000,000 over a `Vec UInt8` went from 332 to 113 ms, and 3,000,000 binary searches in a `Vec
  UInt64` of 1,000,000 numbers from 545 to 335 ms.
- `Vec.foldl` is a loop in Lean, compiled for the function it is given. It used to be Rust's loop,
  which calls the function for each element and takes and returns every number as an object. A sum
  over a `Vec UInt64` of 4,096 numbers went from 17.7 to 1.6 ns per element. An element that the
  function ignores is no longer read, so it is not copied. The other operations that take a
  function, `VecDeque.foldl` among them, call it from Rust's loop as before. A proof that unfolded
  `Vec.foldl` to its model by `rfl` now needs the simp lemma `foldl_eq`, which is not new. See
  [operations that take a function](docs/guide/collections.md#operations-that-take-a-function).
- `arr[i.toNat]!` at an `i` of `UInt8`, `UInt16`, `UInt32`, `UInt64` or `USize` reads the array at
  the integer. It used to make a `Nat` of `i` first, and still does where the code uses that `Nat`
  for something else too. An `arr[i]!` at any index no longer loads the default of the element's
  type, which it never returned: an index outside the array is a panic, as before. 3,000,000 binary
  searches in an `Array UInt64` of 1,000,000 numbers went from 999 to 723 ms.
- The operations of `ByteArray` and `FloatArray` are inlined into generated code. A sieve to
  10,000,000 over a `ByteArray` went from 85 to 57 ms.
- Stored results are still format 7, and results committed to `.inlean/` by 0.3.0 and 0.3.1 are used
  and work as before. Lean now gives another result for a block that uses `Vec.foldl`, so
  `INLEAN_VENDOR=check` reports its committed result as different until `INLEAN_VENDOR=1 cargo
  build` writes it again, which needs Lean 4.36.0. See [committed
  results](docs/guide/building.md#committed-results).

## 0.3.1 - 2026-12-30

### Fixed

- A type that is only in the type of a Lean function that a trusted function takes, as `Even` in
  `@[extern "log"] def log (f : Even → UInt32) : UInt32`, gets its Rust definition. It used to be
  rustc's error E0425, "cannot find type `Even` in this scope", unless another signature mentioned
  the type. The same goes for a `Std.HashMap` or a `Std.HashSet` that is only in the result of
  such a function. See [functions as
  arguments](docs/guide/rust-functions.md#functions-as-arguments).
- `Unit` is `()` as a parameter and a result, of an exported function, of a trusted function and
  of a Lean function that one takes. So a type that Lean represents as a `Unit` crosses by itself:
  a structure or a one-constructor inductive type whose only stored field is a `Unit`, with a
  proof beside it or without, a structure that holds only such a structure, and a generic
  structure of one field at `Unit`. These used to fail with the general error, "a type that cannot
  cross into Rust yet", and crossed only inside another type, such as an `Option`. A collection of
  `import Inlean` can hold them too: the operations that take or return an element by itself, such
  as `push`, used to fail with the same error. See [types at the boundary](docs/guide/types.md).

## 0.3.0 - 2026-12-29

### Added

- An exported function can have type parameters: `def pick {α : Type} (a b : α) (first : Bool) :
  α` becomes `pub fn pick<T0: Clone>(a: T0, b: T0, first: bool) -> T0`, where it used to fail the
  build. Lean carries the caller's values unconverted, in arrays, lists, options, results, pairs
  and the block's own types as well, and nothing is added to what is trusted. A class instance, a
  function, a map or a collection of `import Inlean` over a type parameter fails the build. See
  [generic functions](docs/guide/types.md#generic-functions).
- A structure with a proof as a field, such as `structure Sorted where items : Array UInt32; sorted
  : items.toList.Pairwise (· ≤ ·)`, crosses into Rust, where it used to fail the build. It becomes a
  struct with private fields, a method that reads each field and `into_parts`. Only Lean code can
  make a value, so every value in Rust satisfies what Lean proved of it, and nothing is tested when
  one crosses. A type parameter of such a structure fails the build, and so do a `Std.HashMap`, a
  `Std.HashSet`, an opaque or a foreign type or a type of the crate's own inside it and a proof in a
  constructor of an inductive type. See [structures that carry a
  proof](docs/guide/types.md#structures-that-carry-a-proof).

### Changed

- Breaking: stored results are format 7, and results committed to `.inlean/` by 0.2.0 to 0.2.3
  (format 6) are not read. A crate that commits its results deletes the directory after
  upgrading, runs `INLEAN_VENDOR=1 cargo build`, which needs Lean 4.36.0, and commits what it
  wrote. Until then its build needs Lean, and `INLEAN_VENDOR=check` reports each result as
  missing. See [committed results](docs/guide/building.md#committed-results).
- The contract of `inlean::Primitive` covers both directions: the two conversions undo each other. A
  Lean value that goes to Rust and comes back is the same value, and `from_lean` panics at a Lean
  value that the Rust type has no value for, where the contract used to ask for a total function. A
  `from_lean` that saturates, wraps or cuts off has to panic instead: with such a type as an element
  of a collection of `import Inlean`, a theorem could be false of the program. The contract also
  says that a value of the Rust type stays what it is while Rust holds it: a clone is the same
  value, and it does not change through a shared reference. Nothing checks the contract. The markers
  of `inlean-numeric` keep to it. See [your own
  types](docs/guide/primitive-types.md#what-the-conversions-must-keep-to).
- The guide says what a trusted function that returns an `Inlean.HashMap` or an `Inlean.HashSet` is
  trusted for: also the order of its listing. It changes a map it was given, by the operations its
  model names, and makes none with `HashMap::new()` or `collect()`, or a theorem about a listing can
  be false of the program. To make a new map, take the empty one as an argument. See [a function that
  returns an
  Inlean.HashMap](docs/guide/rust-functions.md#a-function-that-returns-an-inleanhashmap).
- The error for a proof as a parameter of an export also says that the function can take a structure
  that holds the argument with its proof.

### Fixed

- A soundness bug, in 0.2.0 to 0.2.3: a function proved to return `true` could return `false`. A
  `Std.HashMap` or a `Std.HashSet` is rebuilt from its entries each time it crosses, and may come
  back as another Lean value, which lists its entries in another order. This happened in the middle
  of a computation to one read out of a collection of `import Inlean`, returned by a trusted
  function, or given by a trusted function to a Lean function. Blocks that do this used to build and
  now fail: a collection of `import Inlean` with an element that is or holds a `Std.HashMap` or a
  `Std.HashSet` at any depth, an `@[extern]` declaration that returns one, and one that takes a
  function with such an argument. In a collection, hold the entries as an `Array (κ × α)`, or an
  `Inlean.HashMap`. From a trusted function, return the entries as an array in an order that its
  model states, and build the map in Lean. A `Std.HashMap` or a `Std.HashSet` as a parameter or the
  result of an exported function, and as a parameter of a trusted function, works as before. See
  [elements](docs/guide/collections.md#elements) and [maps and sets of Lean's
  library](docs/guide/rust-functions.md#maps-and-sets-of-leans-library).
- An operation of a collection of `import Inlean` works in a crate that names a type of its own under
  `[package.metadata.inlean.types]` for a Lean type that the operation takes or returns itself. The
  crate's type is now used for the elements alone. It used to be a rustc error, "mismatched types" at
  the macro: with `Nat` named, for `size` and `isEmpty`, for `get?` and `getD` of a `Vec` or a
  `VecDeque`, and for `v[i]`, `set` and `truncate`; with `Bool` named, for `contains`, `any`, `all`,
  `filter` and `find?`; and with `Option String`, `Array String` or a pair named, for the operations
  that return or take one, such as `back?`, `toArray` and a `for` loop.
- An `@[export]` on a declaration that Lean compiles no code for fails the build at the
  declaration, with the reason: a function that returns a type or a proposition, a structure or
  inductive type, a theorem or a `noncomputable` definition. It used to be dropped without a
  word, and the block built without the Rust function. Remove the attribute, or have the function
  return a value, such as a `Bool` for a proposition.
- A type parameter that the fields of a type only pass on to the type itself, as in `inductive E
  (α : Type) | a (n : UInt8) | b (t : E α)`, is inlean's error that no field uses it, also when
  it is passed on through an `Array` or another type of the block. It used to be a rustc error
  about generated code.
- A type of the block named like a generated type parameter (`T0`, `T1` and so on) fails the
  build where the two would meet, in the signature of a generic export or in a type with
  parameters, and the error says to rename the type. So does a type with parameters named `C0`,
  `C1` and so on, which the generated code uses itself. The parameter used to hide the type, and
  rustc reported mismatched types.
- The error for a class instance, a function or a map over a type parameter in a field, as in
  `structure S (α : Type) where m : Std.HashMap String α`, names the field and says what a type
  with parameters can hold. It used to give the general list of supported types, which has
  `Std.HashMap` in it.
- The README and crate documentation of `lean` no longer say that it is on crates.io or released
  with `inlean`, and it has no crates.io or docs.rs badge. It says to add the crate through git,
  with `cargo add lean --git https://github.com/shergin/inlean`, and that a crate published on
  crates.io depends on `inlean` instead.

## 0.2.3 - 2026-12-23

### Added

- `inlean` has a test of its own: an enum over several Rust types crosses as one opaque type,
  a lent value reaches the trusted function as the caller's own, and values given come back
  moved, not cloned. [`whichever`](https://crates.io/crates/whichever) writes the enum's trait
  impl. It is a dev-dependency, so users of `inlean` still build no third-party crate.

## 0.2.2 - 2026-12-23

### Added

- The guide shows several Rust types behind one opaque Lean type: an enum over them, with its
  trait impl written by [`whichever`](https://crates.io/crates/whichever), carries values of
  every kind through Lean, and a theorem over the opaque type holds for each of them. See
  [Several Rust types behind one Lean type](docs/guide/opaque-types.md#several-rust-types-behind-one-lean-type).

### Fixed

- The README, the guide, DESIGN.md and the README of `inlean-macros` no longer say that the
  crate is also published as `lean`. crates.io reserves that name, so `lean` 0.2.1 was never
  published and `cargo add lean` finds nothing. The crate stays in the repository.

## 0.2.1 - 2026-12-16

### Added

- `Nat::limbs` and `Int::magnitude` lend the 64-bit limbs of a number, least significant first
  and without leading zeros, as an `inlean::Limbs`, which derefs to `[u64]`; nothing is copied
  or allocated. `Nat::from_limbs_iter` makes a number from an iterator of limbs, gathering up
  to 512 bits on the stack. `Int::from_parts` makes an integer from a sign and a `Nat`, and
  `Int::is_negative` gives the sign. An `Int` beyond `i128` no longer has to go through
  decimal digits. See [Nat and Int](docs/guide/types.md#nat-and-int).
- `inlean-numeric`, a crate of primitive types for big-integer libraries: with the feature
  `num-bigint-04` or `num-bigint-05`, `Nat` and `Int` can be `num-bigint`'s `BigUint` and
  `BigInt`; with `ruint-1`, `BitVec w` can be `ruint`'s `Uint<w, w/64>`. A crate names the
  markers under `[package.metadata.inlean.types]`. The crate is released with `inlean`, at the
  same version. See [big-integer libraries](docs/guide/numeric.md).
- `lean`, the `inlean` crate under another name: every item of `lean` is `inlean`'s, exported
  again, and a type such as `Nat` is the same type under both names. A crate adds it with
  `cargo add lean` and writes `lean::lean!`; it needs no dependency on `inlean`, because the
  macros of `lean` generate code that names the runtime through `lean`. The crate is released
  with `inlean`, at the same version. What is named for inlean keeps its name: the
  `[package.metadata.inlean.*]` tables, `import Inlean`, the `INLEAN_` environment variables
  and `.inlean/`. See [its README](crates/lean/README.md).
- CI builds `inlean-numeric` with no features, with each feature alone and with all of them,
  and runs its tests and the examples of its documents.

### Changed

- The runtime's common operations are inlined into generated code. On an Apple M1 Pro, a loop
  that sums an array of structures went from 12.3 to 1.7 ns per element, and `Array.qsort` of
  10,000 numbers from 255 to 94 ns per element.
- Debug builds check object kinds and field bounds in the runtime: a mistake in generated code
  panics instead of reading the wrong memory.

### Fixed

- `Array.replicate` of a heap value with more than 2^32 copies could free the value more than
  once. A reference count that overflows now stops, and the object is never freed.

## 0.2.0 - 2026-12-05

### Added

- `BitVec w` crosses the boundary: as `u8`, `u16`, `u32`, `u64` or `u128` for those widths, and
  as `[u64; w/64]` for any other multiple of 64. Other widths fail the build. `Nat` converts
  from and to 64-bit limbs (`Nat::from_limbs`, `to_limbs`, `[u64; N]`). See [types at the
  boundary](docs/guide/types.md#bitvec).
- A crate's own types: a type that implements `inlean::Primitive` and is named under
  `[package.metadata.inlean.types]` stands for a Lean type everywhere, such as a 256-bit
  integer for `BitVec 256`. See [your own types](docs/guide/primitive-types.md).
- Opaque types: a block declares `opaque Name : Type`, the crate names a Rust type for it under
  `[package.metadata.inlean.opaque]`, and the Rust value crosses unconverted. See [opaque
  types](docs/guide/opaque-types.md).
- Rust functions in a block: an `@[extern]` declaration runs the Rust function that the crate
  names under `[package.metadata.inlean.trusted]`, and its Lean body is the model that proofs
  use. The docs of each export that reaches it say so. See [Rust functions in a
  block](docs/guide/rust-functions.md).
- Foreign types: a structure or inductive type of the block named under
  `[package.metadata.inlean.foreign]` is held as a Rust value, with its Lean definition as the
  model. See [foreign types](docs/guide/foreign-types.md).
- Rust's `Vec`, `VecDeque`, `HashMap` and `HashSet` in a block, with `import Inlean`: held as
  the Rust collections, their operations run Rust's code, and proofs use models in Lean. A
  block declares the element types of each with `instantiate`, and `instantiate ... as Arc`
  holds the collection in an `Arc`. See [collections](docs/guide/collections.md).
- A declaration bound to a Rust function can take a Lean function, which the Rust function
  receives as a closure, and can be generic in a type. The collections gain `foldl` (`fold` on
  a map or a set), `any`, `all`, `filter`, `map` and `find?`. See [functions as
  arguments](docs/guide/rust-functions.md#functions-as-arguments) and [operations that take a
  function](docs/guide/collections.md#operations-that-take-a-function).
- A reference to an opaque or foreign value or to a collection of `import Inlean`, passed to an
  exported function, is lent for the call instead of cloned. See [passing
  arguments](docs/guide/types.md#passing-arguments).
- `inlean::Generic`, the type rustc names when a trusted function is not generic in a type its
  declaration is generic in.
- The guide, under [`docs/guide/`](docs/guide/README.md), which holds the reference that was in
  the README.
- CI tests all four build hosts, macOS and Linux on ARM64 and x86-64, with stable Rust, and
  macOS ARM64 and Linux x86-64 also with Rust 1.88. It runs the runtime's tests under Miri, the
  collections tests included.
- The test suite compiles and runs every Rust and Lean example of the README and the guide,
  and checks that each matches its document and prints what its comments say.

### Changed

- Breaking: a parameter of an exported function that may own something is `impl Pass<T>`,
  which takes the value, moved in, or a reference, copied or lent. In 0.1.0 these were `&[T]`
  for an array or list, `&HashMap` and `&HashSet` for a map or set, `&` the generated type for
  a structure or inductive type, `impl Into<String>` for a string, and `impl Into<Vec<u8>>` and
  `impl Into<Vec<f64>>` for `ByteArray` and `FloatArray`. `Pass` also takes a `&str` for a
  `String`, a slice or an array for a `Vec`, and `Box`, `&Rc`, `&Arc` and `Cow` forms. `Nat` and
  `Int` parameters are unchanged. See [passing
  arguments](docs/guide/types.md#passing-arguments).
- Breaking: `inlean` exports `Generic`, `Int`, `Nat`, `ParseIntError`, `ParseNatError`, `Pass`,
  `Primitive` and `TooLarge`. `FromLean` and `ToLean` are gone; the conversions are internal to
  the runtime.
- Breaking: stored results are format 6, and results committed to `.inlean/` by 0.1.0
  (format 2) are not read.
- `@[extern]` fails the build only when the crate does not name the Rust function for it.
- `Nat` and `Int` are `Send` and `Sync`. Each holds a number of its own, so a clone of a number
  too large for the pointer bits copies its limbs.
- A `String`, `Vec<u8>` or `Vec<f64>` given by value moves into Lean without a copy at any
  depth, and a result moves out where nothing else in Lean refers to it.
- A block over fixed-width scalars, enumerations and structures that Lean represents as one
  scalar field expands to Rust with no `unsafe`.
- A big number is one allocation, and objects of up to 128 bytes are recycled through a
  per-thread pool.

### Removed

- `Inlean.Map`. Use `Inlean.HashMap` with `instantiate HashMap K V`. It lists its entries in
  the order the Rust map does, not in insertion order, and its model says nothing about that
  order. It has no `insertMany`, `mapValues`, `modify`, `alter`, `toList` or `ofList`. Proofs
  use simp lemmas down to a `content` of type `Std.HashMap` instead of a list of entries. It
  crosses unconverted as a `HashMap<K, V>`.

### Fixed

- A `lean! { ... }` block's functions now resolve in rust-analyzer once `cargo check` has
  compiled the block. In 0.1.0 they never did: the compiler and rust-analyzer print the block's
  tokens differently, and the cached expansion was looked up by that text.
- Scratch files are named uniquely per call, not per process. Blocks checked on several threads
  of one process raced on the driver file the first time it was written.

### Upgrading from 0.1

1. Change the dependency to `inlean = "0.2"`.
2. Call sites that pass `&[T]`, `&vec`, `&map`, `&str` or a reference to a generated type
   compile unchanged. Arguments that `Into` accepted and `Pass` does not need a change: a
   `char` or `Box<str>` for a `String` (`.to_string()`), a `&str` or `String` for a `ByteArray`
   (`.as_bytes()`, `.into_bytes()`), and a `&mut` slice (`&*`).
3. Remove uses of `inlean::FromLean` and `inlean::ToLean`. The conversions are internal now; a
   type of the crate's own takes part through `inlean::Primitive`.
4. Replace `Inlean.Map` with `Inlean.HashMap`, add an `instantiate HashMap K V` line for each
   pair of key and value types, and rewrite proofs that depended on insertion order or on the
   list model.
5. If the crate commits `.inlean/`, delete the directory and write it again with
   `INLEAN_VENDOR=1 cargo build`, which needs Lean 4.36.0.

## 0.1.0 - 2026-12-04

First release. Lean 4.36.0 in a Rust file with `lean!` and `lean_file!`, checked at compile
time and translated to Rust: scalars, `Nat` and `Int`, strings, arrays and lists, `Option`,
pairs, `Except`, `Std.HashMap` and `Std.HashSet`, `Inlean.Map`, generated structs and enums, and
results committed to `.inlean/`.

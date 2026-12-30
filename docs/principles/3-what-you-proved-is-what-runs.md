# What you proved is what runs

A theorem in a block is checked on every build. The Rust that runs computes what Lean
computes for the same definition. A Rust caller cannot break an assumption a proof relies on.

A crate can have a Rust function of its own run in place of a Lean declaration. Then the
second sentence holds for that declaration only if the function is right, and the crate says
so by name in its `Cargo.toml`. No other code runs in place of a block's Lean code.

## Why

A proof about one program and an executable built from another is worse than no proof,
because it is believed. This is the principle that gives the others their value, and it is
the one that must not lose a conflict.

## Consequences

- Real Lean checks every block. There is no parser or checker of our own.
- A declaration that depends on `sorry`, or on an axiom outside Lean's standard three,
  fails the build. So does one whose executed code is not the code the proofs are about,
  unless the crate's `Cargo.toml` names the Rust function that runs for it.
- What a crate trusts is written down where a reviewer reads it, one declaration at a time,
  and the documentation of every exported function names the trusted functions its code
  can reach. Trust is never implied by what a block says, and never inherited silently.
- Around a trusted function, everything that can be checked is: the function must take
  what the Lean declaration passes and return what it returns, and a type that a Rust value
  stands for is one that no compiled Lean code builds or takes apart.
- Real Lean is the oracle for everything generated code computes. A primitive, a
  conversion or a translation rule without a test against Lean is not finished.
- The generated code follows what Lean's compiler produced, step by step, and the runtime
  provides what Lean's runtime provides. We do not improve on either.
- An exported function is safe to call with any value of its argument types. Anything a caller could
  get wrong is rejected, such as a proof as an argument. A value with a proof as a field has a type
  that only Lean code can make a value of.

## What is verified and what is trusted

A proof is about the user's definitions. Everything below them is trusted, and it is the
same kind of trust Lean asks for itself: Lean's kernel is the only thing that checks
proofs, and its compiler, its runtime and its built-in data structures are trusted to
behave as their definitions say.

inlean adds to the trusted part its translator, its runtime, and the standard collections
it implements with Rust's own: `Vec`, `VecDeque`, `HashMap` and `HashSet`, each defined by a
model in Lean that the Rust collection is trusted to match. That is acceptable for building
blocks whose behaviour is well understood and can be tested exhaustively against Lean's
definition. It is not acceptable for the user's own logic. Every trusted piece is listed
under *Spelled today*, and each has an oracle test.

A model says no more than the Rust collection keeps to. A hash map lists its entries in an
order that depends on more than the entries, so its model does not give the order: it says
that a listing is some order of what the map holds, and that two maps are the same value
only if they were made the same way. A theorem about such a map is then true of every order
the Rust map can produce.

A crate can add to the trusted part for itself, and only for itself. A declaration marked
`@[extern]` has no code for Lean to compile. When the crate's `Cargo.toml` names a Rust
function for it, that function runs in its place. A proof that mentions the declaration is
about its Lean definition, which is then a model: the function is trusted to return what
the model returns for every argument, and to be a function at all, with the same result
for the same arguments and no effect a caller could observe. It may stop with a panic where
the model has a value; it may not return a different one. A declaration without a
definition, written `opaque`, asks for the second only. The same goes for a type of the
block that a Rust value stands for: its Lean definition is a model, which trusted
functions alone may use, and the Rust type is trusted to behave as the model says under
those functions. inlean cannot check any of this, and does not claim to. What a theorem in
such a crate says is: this holds if every listed function matches its declaration.

This is the user's own logic, trusted, which inlean never does on its own. It is acceptable
because the decision is the crate's, it is explicit, and it is narrow: one line of
`Cargo.toml` per declaration, nothing by default, and no way for a block or a dependency
to add a line. The right use is the one the building blocks above have: a function whose
behaviour is well understood and that is tested against its model.

A crate's own conversions, written with `Primitive`, are its code as well, and nothing
checks them either. At the call of an exported function one decides which Lean value an
argument is. Whatever it decides is a value of the Lean type, so the function is called with
an argument its proofs cover, and a wrong conversion passes a value the caller did not mean
to a function that is still what was proved. Inside a collection of the `Inlean` module, and
around a trusted function, a conversion stands in the middle of Lean's computation: a value
goes to Rust and comes back, and Lean's code takes it for the value that left. A proof then
rests on the conversions undoing each other, and on the value staying what it is while Rust
holds it. The crate states both, when it names them in its `Cargo.toml`: a Lean value that
Rust has no value for stops the program, and never comes back as another.

inlean's own conversions are held to the same. One that may give back another Lean value has
no place in the middle of a computation, and where it would stand there the build fails.

## Not this

- Accepting a block because an earlier, different block was checked.
- A primitive that is believed correct because it is simple.
- An escape hatch that lets a caller assert a precondition instead of Lean proving it.
- A Rust function that runs in place of Lean code without the crate's `Cargo.toml` naming it.
- A trusted function whose precondition nobody proves. The Lean code that calls a trusted
  declaration proves what the declaration asks for, as it does for any other.

## On record

`panic!` and out-of-bounds `arr[i]!` panic in Rust. Lean prints a message and continues
with a default value. A violated assumption should not pass unnoticed in a program that
was verified so that it would not have one.

## Held by

The differential tests in `tests/e2e/tests/` compare every exported test function with Lean's
`#eval` on the same inputs. `crates/inlean-runtime/tests/*_oracle.rs` do the same for the runtime's
primitives. `tests/e2e/tests/ui.rs` holds one failing build for each thing the trust policy rejects.
Every end-to-end test also asserts that a call leaves no live object behind. The runtime's own tests
that need no Lean also run under Miri in CI, which checks its `unsafe` code for undefined behaviour
and leaked memory. The tests in `tests/foreign/tests/` compare each trusted function of their blocks
with its model, and `crates/inlean-codegen/tests/foreign.rs` holds every rejection around trusted
functions and foreign types. The tests in `tests/collections/tests/` run each operation of the
collections of `import Inlean` against Rust's own collection and against Lean's,
`crates/inlean-codegen/tests/collections.rs` holds every rejection around them, and
`crates/inlean-runtime/tests/collections.rs` holds the properties of the standard library that the
model of a hash map rests on. `tests/primitive/tests/collections.rs` and
`tests/numeric/tests/collections.rs` read values of a crate's own types back out of a collection.
`tests/e2e/tests/sealing.rs` checks that Rust code cannot make or change a value that carries a
proof.

## Spelled today

Trusted, beyond Lean itself: the IR-to-Rust translator (`inlean-codegen`), the runtime
(`inlean-runtime`: objects, `Nat`, `Int`, strings, arrays, closures), and the conversions at the
boundary. The collections of the `Inlean` module are Rust's `Vec`, `VecDeque`, `HashMap` and
`HashSet`, since 2026-12-05. Each operation is a model function in `Inlean.lean` and a Rust function
in the runtime's `collections` module, paired by one list in the generator (`library_function`). A
block uses them through declarations that `instantiate` writes, and Lean's driver takes a
declaration for such an operation only if its body is exactly the model function, applied to the
declaration's own parameters (`modelOf?`), so that a block cannot bind inlean's function to a model
of its own. The model functions are `noncomputable`, and compiled code that looks inside a
collection's model is rejected like code that looks inside a foreign type. The first two types of
this kind, `Inlean.Map` and `Inlean.UInt`, were removed on 2026-12-04, before foreign types existed.
`Std.HashMap` is Lean's own verified code, translated like any other. Opaque types add nothing to
the trusted part: Lean code cannot look inside or make a value of a type declared `opaque Name :
Type`, so a theorem about it holds for every Rust value that stands for it. Neither does a structure
of the block with a proof as a field: its Rust type has private fields, in a module of its own, and
no constructor, so a value of it came from Lean, and what it holds is limited to Rust types that
inlean chose, whose values do not change while Rust holds them and come back as the same Lean value.
It takes no type parameters, so its Rust type is that of one Lean type, the one the proof was made
at. Neither does a type parameter of an exported function: a theorem about the function is about
every type, so it holds for the one the Rust caller chooses. A bound declaration can take a Lean
function, which the Rust function calls through a closure that converts each argument and the
result, and can be generic in a type: a value of that type is the Lean object, which the Rust
function cannot look inside, keep past the call, or take as a value of another type parameter, since
each type parameter is a Rust type of its own. A `Std.HashMap` or a `Std.HashSet` is rebuilt from
its entries on each crossing and may come back as another Lean value, so the generator refuses one,
at any depth, where Rust hands a value to Lean in the middle of a computation: as an element of a
collection of the `Inlean` module, in what a bound declaration returns, and in what its Rust
function gives to a Lean function. The conversions of a type the crate names under
`[package.metadata.inlean.types]` are the crate's, and a theorem about a collection that holds one,
or about a bound declaration over one, rests on their undoing each other. What a crate trusts for
itself is in its `Cargo.toml`: each entry under `[package.metadata.inlean.trusted]` names an
`@[extern]` declaration and the Rust function that runs for it. An entry under
`[package.metadata.inlean.foreign]` names a structure or inductive type of a block and the Rust type
whose values stand for it; like an opaque type it adds no trust until a trusted function is bound to
it. The generator refuses an `@[extern]` declaration that is not listed, a listed declaration that
an export reaches and that is not `@[extern]`, and a Rust type for a type that compiled code builds
or takes apart, which Lean's driver reports from the compiler's code before types are erased. Each
export's documentation ends with a line `Trusted, not checked:` for every listed function it can
reach. `bv_decide` and `native_decide` trust Lean's compiler, so they are rejected unless the using
crate sets `trust-compiler = true` under `[package.metadata.inlean]` in its `Cargo.toml`, where a
reviewer sees it.

---

Principle 3 of five. [All principles](README.md).

# What is proved, and what is trusted

This page lists what fails the build, and says what a theorem in a block is about and what it
trusts.

## What fails the build

Any error Lean reports, including a proof that does not go through; `sorry` (Lean's placeholder
for a missing proof); any axiom other than Lean's standard three (`propext`, `Classical.choice`,
`Quot.sound`); `native_decide` and `bv_decide`, which trust compiled code instead of the kernel;
`unsafe`, `@[implemented_by]` and `@[init]`; `@[export]` on something Lean compiles no code for,
such as a function that returns a type; and `@[extern]`, unless the crate names the Rust
function that runs for the declaration (see [Rust functions in a block](rust-functions.md)).

A crate that binds declarations to Rust functions, or has Rust values stand for types of a
block, also fails the build on: a declaration listed under `[package.metadata.inlean.trusted]`
that an export reaches and that is not `@[extern]`; a path in that table that does not start
with `crate::` or `::`; a function that a bound declaration takes whose type depends on its
argument, or whose arguments or result cannot cross; a `Std.HashMap` or a `Std.HashSet` in what
a trusted function returns or gives to a Lean function it takes; a collection of a type the
declaration is generic in; compiled code that builds or takes apart a foreign type; a type named
in the wrong table, `opaque` or `foreign`; and a foreign type that the block does not define,
that takes parameters, or that Lean passes as a number (see [Foreign types](foreign-types.md)).
A trusted function whose signature does not match its declaration, a trusted function that is
not generic in each type its declaration is generic in, and a type that a trusted function
returns, or gives to a Lean function it takes, that is not `Sync`, are reported by rustc at the
macro. Whether a trusted function computes what its declaration says is not checked, and cannot
be.

A block that uses the collections of `import Inlean` also fails the build on: a collection used
at element types it does not `instantiate`, an `instantiate` of the wrong form, an element that
is or holds a `Std.HashMap` or a `Std.HashSet`, a key type without `LawfulBEq` or whose Rust
value may not compare as the Lean value does, compiled code that looks inside a collection or
calls a model function, a declaration bound to a function of inlean's library that is not
exactly that function, and one bound to a fold of it at a fixed type to accumulate (see
[Collections](collections.md)).

`native_decide` and `bv_decide` prove a claim by running compiled code, so a proof that uses
them trusts Lean's compiler, not only its kernel. That is why accepting them is an opt-in, made
per crate and visible in review: `trust-compiler = true` under `[package.metadata.inlean]` in
the crate's `Cargo.toml`.

A structure that [carries a proof](types.md#structures-that-carry-a-proof) also fails the build if
it holds, at any depth, a `Std.HashMap`, a `Std.HashSet`, an opaque or a foreign type, or a type
whose Rust type the crate chose under `[package.metadata.inlean.types]`, if a field is named like a
method its Rust type has, and if it takes a type parameter. So do a proof in a constructor of an
inductive type and a proof as a parameter of an exported function.

An exported function with type parameters also fails the build on a type parameter that its
parameters and result do not mention, on a type of the block in its signature that is named like
a generated type parameter (`T0`, `T1` and so on), and on a class instance, a function, a map or
a collection of `import Inlean` over one (see [Generic functions](types.md#generic-functions)).

Errors point at the Lean code in your Rust file. With this block at the top of `src/main.rs`:

```rust
inlean::lean! {
    @[export saturating_double]
    def saturatingDouble (x : UInt32) : UInt32 :=
      if x <= 2147483647 then 2 * x else 4294967295

    theorem saturatingDouble_max : saturatingDouble 4294967295 = 4294967295 := by decide
}
```

a `sorry` in place of `by decide` prints:

```
error: `saturatingDouble_max` depends on `sorry`
 --> src/main.rs:6:13
  |
6 |     theorem saturatingDouble_max : saturatingDouble 4294967295 = 4294967295 := sorry
  |             ^^^^^^^^^^^^^^^^^^^^
```

## What "proved" means here

What is verified is your definitions: a theorem in a block is a theorem about them. What is
trusted is everything that turns them into the Rust that runs: Lean's compiler, inlean's
translator and runtime, the conversions at the boundary, and the collections of `import Inlean`
([principle 3](../principles/3-what-you-proved-is-what-runs.md)). Differential tests cover that
step: the suite compares the generated code with real Lean on roughly 45,000 results, including
big-number arithmetic and string positions, and checks that calls leave no live objects behind.
This is the same shape of trust as Lean's own native code, which goes through Lean's compiler, a
C emitter and a C runtime.

A collection of `import Inlean` is Rust's own, and a proof is about its model in Lean. Each
operation runs a function of inlean's runtime that is trusted to compute the operation's model
function, and that is tested against the model and against Lean's own `Array` and `Std.HashMap`.
inlean checks that a block cannot pair one of these functions with a model of its own (see
[Collections](collections.md)). A model says no more than the Rust collection keeps to, so a
theorem about a hash map holds for whatever order the Rust map lists its entries in.

An element of such a collection is converted when it is put in and when it is read, so a theorem
about the collection also rests on those conversions giving back the same Lean value. Where the
element is or holds a type whose Rust type the crate chose under
`[package.metadata.inlean.types]`, the conversions are the crate's own code, and the crate
states that they undo each other and that a value stays what it is while Rust holds it ([Your
own types](primitive-types.md#what-the-conversions-must-keep-to)). Nothing checks that. Outside
a collection and a trusted function, such a conversion only decides which Lean value an argument
is and which Rust value a result is.

A structure that carries a proof adds nothing to what is trusted. Its Rust type has private fields
and no constructor, so a value of it is one that Lean returned, or a clone of one, and it goes back
into Lean as the same value. It holds values of the Rust types inlean chose alone, which do not
change while Rust holds them.

A crate can add to what is trusted, for itself only: each entry under
`[package.metadata.inlean.trusted]` has a Rust function run in place of a Lean declaration (see
[Rust functions in a block](rust-functions.md)). A theorem in such a crate is still a theorem
about the Lean definitions, the models of bound declarations and foreign types included. It
holds for the program if every listed function returns what its model returns, and is a function
where there is no model. Nothing checks that, and the documentation of each exported function
names the trusted functions its code can reach. For a function that returns an `Inlean.HashMap`
or an `Inlean.HashSet`, or gives one to a Lean function, what the model returns includes the
order in which the map lists its entries: a theorem about a listing holds only if the function
changes a map it was given, as its model does, and makes none of its own ([A function that
returns an Inlean.HashMap](rust-functions.md#a-function-that-returns-an-inleanhashmap)). A crate
with no such entry, and no type of its own under `types`, trusts nothing more than the above.

---

[Guide](README.md)

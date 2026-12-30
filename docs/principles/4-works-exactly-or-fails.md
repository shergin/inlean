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

## On record

Some errors are rustc's, and point at the block as a whole. Four are about what a crate names in its
`Cargo.toml` or binds by hand:

- a Rust type named for an opaque or a foreign type that is not `Clone`;
- a trusted function whose Rust type is not what its Lean declaration needs;
- a Rust type that a trusted function returns, or gives to a Lean function it takes, and that is not
  `Sync`;
- a declaration of an operation of a collection written by hand that does not lend the parameters
  that the one `instantiate` writes lends.

The generator sees the path a crate wrote in `Cargo.toml`, not the type or function behind it, and
passes a parameter as the declaration says, so it cannot make these checks itself; it can only write
code that fails to compile. For the first three the error names the user's type or function, a note
of rustc's points at its definition, and for `Sync` the names of the trait and the function in the
notes say why it is required. An error at the Lean declaration would be better, and needs generated
code that carries the declaration's position.

Two are gaps in what the generator writes: a type of the block, or a `Std.HashMap` or a
`Std.HashSet`, that is only in the type of a Lean function that a bound declaration takes, and, in a
block inside a function body, a bound declaration, a collection of `import Inlean` or a structure
that carries a proof with a field of a type of the block that carries none. The generated code then
uses a name that is not there.

## Held by

`tests/e2e/tests/ui.rs` and its expected outputs: each rejection, its wording and its
position. `crates/inlean-codegen/tests/emit.rs` covers the rejection paths of the
translator.

## Spelled today

Rejected today, by name: types with parameters that are not types, indexed types, a function or a
proof as a parameter of an export, a proof in a constructor of an inductive type, a `Std.HashMap`,
a `Std.HashSet` or a type that the crate names or chooses the Rust type of inside a structure that
carries a proof, a field of such a structure named like a method of its Rust type, a type parameter
of such a structure, thunks, IO, `@[init]`, `Fin n` and `Subtype`, `Unit` as a parameter or a
result by itself and a structure whose only stored field is one, map keys that hold a float or a
map, map keys that are or hold a type the crate names in `Cargo.toml`, opaque types with
parameters, an opaque type at the boundary that `Cargo.toml` gives no Rust type, a type named in
the wrong table of `Cargo.toml`, a foreign type that the block does not define, that takes
parameters or that Lean passes as a number, compiled code that builds or takes apart a foreign
type, an `@[extern]` declaration that `Cargo.toml` does not list, a listed declaration that an
export reaches and that is not `@[extern]`, a function that a bound declaration takes whose type
depends on its argument or whose arguments or result cannot cross, a `Std.HashMap` or a
`Std.HashSet` in what a bound declaration returns or in what its Rust function gives to a Lean
function, a collection of a type that a declaration is generic in, an `@[export]` on a declaration
that Lean compiles no code for (a function that returns a type, for example), a type parameter of
an export that its parameters and result do not mention, a type parameter of a type of the block
that no field holds a value of, also where a field passes it on to the type itself, a type of the
block that would have the name of a generated type parameter (`T0`, `T1` and so on) where the two
would meet, a type with parameters named `C0`, `C1` and so on, a class instance, a function or a
map over a type parameter of an export, or over one of a type with parameters in a field of that
type, a key of a map or set of `import Inlean` whose Rust value may not compare as the Lean value
does, an element of such a collection that is or holds a `Std.HashMap` or a `Std.HashSet`, compiled
code that looks inside such a collection, a declaration bound to a function of inlean's library
that is not exactly that function, a declaration bound to a fold of that library at a fixed type to
accumulate, and any primitive not yet in the runtime. A collection used at element types the block
does not `instantiate` is Lean's error that the instance is missing, with a line added that says
what to write; an error Lean gives once for each declaration that `instantiate` writes is reported
once. What is rustc's error at the macro is listed under *On record*; a trusted function that takes
two type parameters of its declaration as one type, or asks for one to be `'static`, is of the
wrong Rust type. Whether a trusted function computes what its declaration says cannot be checked:
it is the crate's stated claim, and each export's documentation names the trusted functions it
relies on.

---

Principle 4 of five. [All principles](README.md).

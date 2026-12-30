# Writing a block

A block is Lean code in a Rust source file. This page covers the forms a block can take, what
Lean code in a block may use, and what it cannot use yet.

## Three ways to write a block

| Form | Use it for |
| --- | --- |
| `lean! { ... }` | definitions and proofs in plain ASCII |
| `lean!(r#" ... "#)` | anything with Unicode (`∀`, `≤`, `⟨⟩`) or primes (`x'`) |
| `lean_file!("src/x.lean")` | real proofs |

The token form must lex as Rust. Unicode operators, primes in names, `//`, backslash and
backtick do not, and `·` for proof bullets must be written `.`. The raw string form, used in the
examples of [types at the boundary](types.md), has none of these limits. For anything longer,
keep the Lean in its own file. A `.lean` file gets Lean's own editor support (goals, hovers,
errors as you type) if a `lean-toolchain` file containing `leanprover/lean4:v4.36.0` sits in or
above its directory. The path is relative to the crate's `Cargo.toml`, and the crate is rebuilt
when the file changes: `inlean::lean_file!("src/proofs.lean")`.

## What a block may contain

Inside a block, Lean code may use `Nat` and `Int` (arbitrary precision), strings, arrays, lists,
byte arrays, `Std.HashMap` and `Std.HashSet` (Lean's own implementation), structures, `Option`,
closures, `for` loops, float literals and the usual math functions, along with recursion, `match`,
`where` clauses and helper functions. With `import Inlean` it may also use Rust's own `Vec`,
`VecDeque`, `HashMap` and `HashSet` (see [Collections](collections.md)). A declaration of the block
can also be a Rust function of the crate, which the crate trusts to compute what the declaration
says (see [Rust functions in a block](rust-functions.md)). A block over fixed-width scalars only,
with no structure that carries a proof in an exported signature, expands to safe Rust. Any other
block expands to `unsafe` functions over inlean's own object runtime, behind safe wrappers.

Exported functions are `pub` in the Rust module where the macro is used. Each block is its own
Lean file: blocks do not see each other's definitions.

## Limits

Differences from Lean: `panic!` and an out-of-bounds `arr[i]!` panic in Rust, where Lean prints a
message and continues. Lean rejects `@&` (borrowed) parameters on exports.

Not at the boundary yet:

- types with parameters that are not types (`Vec3 (n : Nat)`), indexed types, `Fin n` and `Subtype`;
- types with a parameter that no field uses or that fields only pass on to the type itself, a class
  instance, a function or a map over a type parameter as a field, and a type named like a generated
  type parameter (`T0`, `T1`, ...) where a generic export or a type with parameters has that
  parameter (see [Structures and inductive types](types.md#structures-and-inductive-types));
- a proof as a parameter of an export, a proof in a constructor of an inductive type, and a structure
  with both a proof as a field and a type parameter. Without the parameter, a structure can [carry the
  proof](types.md#structures-that-carry-a-proof);
- `Unit` as a parameter or a result by itself, and a structure whose only stored field is one;
- opaque types with parameters;
- functions as arguments of an export, and, in an export with type parameters, a class instance, a map
  or a collection of `import Inlean` over one (see [Generic functions](types.md#generic-functions)).

`@[export]` on something Lean compiles no code for, such as a function that returns a type, a theorem
or a `noncomputable` definition, fails the build.

Not inside a block yet: thunks, `Float.toString`, IO, and a function of more than 16 parameters used
as a value. A block that reaches a missing runtime primitive fails to compile and names it.

In a block inside a function body, three things do not compile, and rustc reports a name it cannot
find: a declaration bound to a Rust function, a collection of `import Inlean`, and a structure that
carries a proof with a field of a type of the block that carries none. Put such a block in a module,
which can itself be inside the function.

An unsupported boundary type fails like this:

```
error: `force` takes `t : Thunk UInt32`, a type that cannot cross into Rust yet (supported: the fixed-width integers, Bool, Char, Float, Float32, Nat, Int, String, BitVec of 8, 16, 32 or a multiple of 64 bits, structures and inductive types of the block, ByteArray, FloatArray, Std.HashMap, Std.HashSet, opaque and foreign types that Cargo.toml gives a Rust type, the collections of `import Inlean`, and Array, List, Option, Except and pairs of these)
 --> src/main.rs:3:9
  |
3 |     def force (t : Thunk UInt32) : UInt32 := t.get
  |         ^^^^^
```

---

[Guide](README.md)

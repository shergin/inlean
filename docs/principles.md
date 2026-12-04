# Principles

inlean lets a Rust program contain Lean: definitions and their proofs, written where they
are used, checked by Lean, and compiled to Rust with the rest of the application.

These five principles say what a user of inlean gets. Each is an outcome, not a technique.
The techniques that deliver it are listed under it and may change; the outcome may not.
A change that bends a principle changes this file in the same commit.

1. **It feels like Rust, not like a foreign tool.**
2. **Lean values are Rust values.**
3. **What you proved is what runs.**
4. **It works exactly, or it fails at compile time and says why.**
5. **Lean stays out of your program.**

Each principle below has the same parts. *Why* is the failure it prevents. *Consequences*
are what follows for the design. *Not this* is what it rules out. *Held by* names the tests
that would fail if it stopped being true. *Spelled today* ties it to the current code; that
part may go stale, the rest must not.

How the pieces work is in [DESIGN.md](../DESIGN.md). How to use them is in the
[README](../README.md).


## 1. It feels like Rust, not like a foreign tool

You add one dependency and write Lean where you need it. Cargo builds it. An error shows at
the line of your Rust file that holds the Lean code. The editor resolves the functions and
`cargo doc` lists them.

### Why

A verified function that needs its own project, its own build step and its own command is
used once, for the one function that justified the trouble. Small functions with a property
worth proving are common, and they only get proved when doing so costs about as much as
writing a test.

### Consequences

- The Lean toolchain is found or fetched by the build. Nobody installs it by hand.
- A block is checked by the same `cargo build` that compiles everything else. No second
  command exists, so no step can be forgotten.
- Lean's messages are reported at the Rust line and column of the code they are about.
- Exported functions are ordinary Rust items: they have signatures, documentation and
  visibility like any other.
- A file of Lean can be used instead of an inline block, so that Lean's own editor support
  works on it. That is an alternative way to write the same thing, not a second workflow.

### Not this

- A command the user runs to generate or refresh code.
- A second project next to the crate, or a build script in the user's crate.
- Configuration that must exist before the first build works.
- A dependency tree of third-party crates under the macro.

### Held by

`tests/e2e/tests/forms.rs` builds blocks in every input form. `tests/e2e/tests/ui.rs`
checks, for each kind of failure, that the error is reported at the right line and column.

### Spelled today

The macros are `lean!` and `lean_file!`. The build script of `inlean-codegen` resolves or
downloads Lean 4.36.0. Under rust-analyzer the macro answers from its cache and never starts
Lean, so a new block resolves in the editor after the first `cargo check`.


## 2. Lean values are Rust values

A function written in Lean takes and returns the types a Rust program already uses: `Vec`,
`String`, `HashMap`, `Result`, plain structs and enums. Those values work with the rest of
the Rust ecosystem as they are.

### Why

A boundary that speaks its own types pushes a conversion layer onto every caller. The layer
is where the mistakes go, and it makes the verified function a guest in the program instead
of a part of it.

### Consequences

- The Rust type in a signature is the one a Rust programmer would have chosen for that
  data, with Rust's naming: `snake_case` fields and parameters, `UpperCamelCase` variants.
- A structure or inductive type declared in a block becomes a Rust struct or enum with
  public fields and the derives Rust code expects.
- Several Lean types may share one Rust type. The conversion is chosen from the Lean type.
- A value moves across the boundary without a copy whenever Lean's representation of it is
  the same Rust value.
- Where a standard Rust type and a Lean type mean the same thing, the Lean side may be
  *implemented by* the Rust type. See the first tension below.

### Not this

- Wrapper types that a caller has to learn in order to pass ordinary data.
- Handles to Lean objects in a public signature.
- Running existing Lean programs. inlean is for Lean written as part of a Rust program;
  it has no IO, no tasks and no interface for other languages.

### Held by

`tests/e2e/tests/boundary.rs`, `types.rs`, `generic.rs`, `maps.rs`, `keys.rs` and
`except.rs` pass Rust values in and read Lean's results back for every supported type, and
compare both directions with what Lean itself computes.

### Spelled today

`Nat` and `Int` are `inlean::Nat` and `inlean::Int`, which convert from and to the machine
integers. `String`, `ByteArray` and `FloatArray` move. `Array` and `List` are slices in and
`Vec` out. `Except` is `Result`. `Std.HashMap` and `Std.HashSet` are the `std` collections.
Conversions are the `Codec` types of `inlean-runtime`.


## 3. What you proved is what runs

A theorem in a block is checked on every build. The Rust that runs computes what Lean
computes for the same definition. A Rust caller cannot break an assumption a proof relies on.

### Why

A proof about one program and an executable built from another is worse than no proof,
because it is believed. This is the principle that gives the others their value, and it is
the one that must not lose a conflict.

### Consequences

- Real Lean checks every block. There is no parser or checker of our own.
- A declaration that depends on `sorry`, or on an axiom outside Lean's standard three,
  fails the build. So does one whose executed code is not the code the proofs are about.
- Real Lean is the oracle for everything generated code computes. A primitive, a
  conversion or a translation rule without a test against Lean is not finished.
- The generated code follows what Lean's compiler produced, step by step, and the runtime
  provides what Lean's runtime provides. We do not improve on either.
- An exported function is safe to call with any value of its argument types. Anything a
  caller could get wrong is rejected: a proof as an argument, a proof as a field.

### What is verified and what is trusted

A proof is about the user's definitions. Everything below them is trusted, and it is the
same kind of trust Lean asks for itself: Lean's kernel is the only thing that checks
proofs, and its compiler, its runtime and its built-in data structures are trusted to
behave as their definitions say.

inlean adds to the trusted part its translator, its runtime, and any standard data
structure it implements with a Rust type. That is acceptable for building blocks whose
behaviour is well understood and can be tested exhaustively against Lean's definition. It
is not acceptable for the user's own logic. Every trusted piece is listed under *Spelled
today*, and each has an oracle test.

### Not this

- Accepting a block because an earlier, different block was checked.
- A primitive that is believed correct because it is simple.
- An escape hatch that lets a caller assert a precondition instead of Lean proving it.

### On record

`panic!` and out-of-bounds `arr[i]!` panic in Rust. Lean prints a message and continues
with a default value. A violated assumption should not pass unnoticed in a program that
was verified so that it would not have one.

### Held by

The differential tests in `tests/e2e/tests/` compare every exported test function with
Lean's `#eval` on the same inputs. `crates/inlean-runtime/tests/*_oracle.rs` do the same
for the runtime's primitives. `tests/e2e/tests/ui.rs` holds one failing build for each
thing the trust policy rejects. Every end-to-end test also asserts that a call leaves no
live object behind.

### Spelled today

Trusted, beyond Lean itself: the IR-to-Rust translator (`inlean-codegen`), the runtime
(`inlean-runtime`: objects, `Nat`, `Int`, strings, arrays, closures), and the conversions
at the boundary. `Std.HashMap` is at present Lean's own verified code, translated like
any other. `bv_decide` and `native_decide` are rejected, because both trust Lean's
compiler; an opt-in is planned.


## 4. It works exactly, or it fails at compile time and says why

Nothing is partly supported. What inlean cannot handle is a compile error that names the
thing, at the line where it is written.

### Why

A tool for code that has to be right loses its purpose the first time it quietly does
something approximate. And a limit is cheap to live with when it is stated in one sentence
at the place it applies.

### Consequences

- A type that cannot cross the boundary is rejected by name, with the list of types that
  can.
- A primitive the runtime lacks is named in the error, with the function that needs it.
- A feature is added whole: every case it has in Lean, tested against Lean, or not at all.
- An error is reported once, at the user's declaration, not once per library function
  that happens to be involved.

### Not this

- A fallback that behaves differently from Lean.
- A runtime failure where a compile error was possible.
- An error that points at the macro as a whole, or one produced by rustc about generated
  code the user never saw.

### Held by

`tests/e2e/tests/ui.rs` and its expected outputs: each rejection, its wording and its
position. `crates/inlean-codegen/tests/emit.rs` covers the rejection paths of the
translator.

### Spelled today

Rejected today, by name: types with parameters that are not types, indexed types, proof
fields, thunks, IO, map keys that hold a float or a map, and any primitive not yet in the
runtime.


## 5. Lean stays out of your program

What comes out is ordinary Rust, compiled with the rest of the application. Nothing of
Lean is linked or shipped. The result cross-compiles, inlines and optimizes like any crate.

### Why

A verified function that brings a runtime written in another language, a C toolchain and a
platform list of its own has changed what kind of program it is in. The cost of proving one
function should not be paid by the whole build.

### Consequences

- The runtime is written in Rust, for Rust callers only, and is as small as pure functions
  allow.
- Code over plain scalars expands to safe Rust that calls nothing but small inline
  functions.
- Lean is needed to build, never to run.
- The macro and the runtime depend on no third-party crate.

### Not this

- Linking Lean's runtime, or any C code.
- A runtime that has to be started, configured or shut down.
- Features in the runtime that only a standalone Lean program would need.

### Not yet true

Building a crate that uses `lean!` still needs Lean on the build machine, and so does
building anything that depends on such a crate. Results of Lean stored in the repository
and shipped with the package would remove that. It is the largest gap between this
principle and the code.

### Held by

The workspace has no third-party dependency outside the test crates. The differential
tests run the generated code with nothing of Lean in the process.

### Spelled today

`inlean-runtime` is about four thousand lines. Lean objects are not `Send`, because Lean's
reference counts are not atomic; that limits where a `Nat` or an `Int` can go, and is a
cost of this principle worth revisiting.


## Where the principles pull against each other

Each tension has a resolution so far. A new case is decided the same way unless this
section is changed.

**Rust's types against Lean's verified library (2 and 3).** Deeper interoperation asks for
Lean's data structures to *be* Rust's, and Rust's are not verified in Lean. Decided
2026-12-04: for standard containers this is fine. A map backed by Rust's `HashMap`, with a
Lean model it is tested against, is trusted in the same way Lean's own `Array` is. What a
user proves is still about their own definitions, stated in terms of the model. The line
is at building blocks with well-understood behaviour: maps, sets, arrays, strings,
numbers. The user's logic is never trusted, only proved.

**Zero setup against a small footprint (1 and 5).** No manual step means the first build
downloads Lean, which is large. The planned answer is results stored with the package, so
that only the author of a block needs Lean.

**More types against no partial support (2 and 4).** Every type added to the boundary has
cases that are awkward. The rule: a type is supported in full or rejected by name. A type
that mostly works is not added.

**Rust idiom against Lean's behaviour (2 and 3).** Where Rust and Lean disagree about what
a failure is, Rust's convention is used at the boundary only if no result can differ:
`Except` is `Result`, and a Lean `panic!` is a Rust panic. Anything that would change a
computed value follows Lean.

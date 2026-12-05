# inlean: inline Lean 4 in Rust, compiled to Rust

The crate is `inlean` on crates.io. This document is the original brief reshaped by a research
spike and a working prototype. Everything stated as fact here was checked against Lean 4.36.0
and rustc 1.88 / 1.100 on macOS ARM64 unless another platform is named; the section "Checked
facts" lists the measurements.

```rust
inlean::lean! {
    @[export saturating_double]
    def saturatingDouble (x : UInt32) : UInt32 :=
      if x <= 2147483647 then 2 * x else 4294967295
}

assert_eq!(saturating_double(21), 42);
```

## What this is for

Seamless use of Lean from a Rust program: Lean code is built with the rest of the application,
by cargo, into ordinary Rust, and its values appear as Rust types that work with the Rust
ecosystem. Running existing Lean programs is not the goal.

The principles that guide the project, and how conflicts between them are decided, are in
[docs/principles/](docs/principles/README.md). This document describes how the pieces work.

## Status

Works today, end to end:

- Functions over `UInt8..UInt64`, `USize`, `Int8..Int64`, `ISize`, `Bool`, `Char`, `Float`,
  `Float32`, including recursion, tail-call loops, `match`/`if` chains, helper functions, `where`
  clauses and constants. The expansion is safe Rust.
- Three input forms: `lean! { ... }`, `lean!(r#"..."#)`, `lean_file!("path.lean")`.
- Lean errors reported at the right Rust line and column; theorems checked on every uncached
  build; `sorry`, extra axioms, `native_decide`, `bv_decide`, `unsafe`, `@[implemented_by]` and
  `@[extern]` fail the build, `@[extern]` unless the crate names a Rust function for the
  declaration.
- On-disk cache keyed by snippet text, Lean version and driver; a cached rebuild adds no
  measurable time.

- The toolchain is found (`INLEAN_LEAN_TOOLCHAIN`, elan) or downloaded, checksum-verified and
  pruned, by the macro and only when a block has to run Lean. A fresh project with only this
  crate as a dependency and no Lean installed built and ran the example on macOS ARM64 in 66 s,
  measured when a build script still did the download. On the Linux x86-64 CI runner the
  download and unpacking take about 30 s.
- CI runs the full test suite on macOS ARM64 (macos-26) and Linux x86-64 (ubuntu-24.04), with
  Rust stable and 1.88, and all of it passes. macOS x86-64 and Linux ARM64 have not been run.
  The runtime's tests that need no Lean also run under Miri on Linux x86-64, which checks
  the runtime's `unsafe` code for undefined behaviour and leaked memory.

- Its own object runtime: reference-counted objects, structures and inductive types,
  closures, lazily initialized constants, arbitrary-precision `Nat` and `Int`, strings and
  arrays. Lean code may use these freely inside, float literals included.
- At the boundary: `Nat` as `inlean::Nat`, `String` as `String`, `Array α` as `Vec<T>`,
  `Option α` as `Option<T>`, pairs as tuples, `BitVec w` as an unsigned integer or 64-bit
  limbs, nested freely; and any Lean type as a Rust type the crate names in its `Cargo.toml`.
  A parameter that may own something is `impl Pass<T>`: the value, which moves into Lean, or a
  reference, which is copied.
- Opaque types: a type the block declares `opaque Name : Type` stands for a Rust type the
  crate names in its `Cargo.toml`, and Lean carries the Rust value itself, unconverted.
- Trusted functions and foreign types: an `@[extern]` declaration of the block runs a Rust
  function that the crate names under `[package.metadata.inlean.trusted]`, and a structure or
  inductive type of the block can stand for a Rust type named under
  `[package.metadata.inlean.foreign]`, with its Lean definition as a model that only those
  declarations use.

- Structures and inductive types declared in a block cross the boundary as generated Rust
  structs and enums.

Not built yet: the string primitives outside `lean.h` (a snippet that reaches a
missing primitive fails to compile and names it).

## What changed from the brief, and why

1. **The "final IR" is still the right input, but it is no longer what the C backend reads.**
   Since Lean 4.30 the C emitter consumes impure LCNF, and the RC, boxing and reset/reuse passes
   moved there. `Lean.IR.Decl` is now a one-to-one lowering of that final LCNF, kept for the
   interpreter. It is the only form whose bodies are persisted for imported modules (in `.ir`
   files), and a non-`module` file loads all of it, so `Lean.IR.findEnvDecl` returns the body of
   any standard library function. The driver reads that.

2. **The toolchain is looked up where Lean is run, and only when it is run.** The brief had a
   build script fetch it and proposed a shared directory convention for the code that runs
   Lean to find it. A build script runs for everyone who builds the crate, so it would look
   for Lean, and download it, even when every block has a committed result (item 4). Instead
   `inlean-codegen` finds or downloads the toolchain in one place, `src/toolchain.rs`, the
   first time a block has to run Lean, and keeps the answer for the rest of the compiler
   process. One mechanism, nothing to keep in agreement.

3. **A missing toolchain is not an error until a block needs Lean.** Lean is needed only for a
   snippet that has no committed result and is not cached. The error is raised then, at the
   snippet, and says how to install Lean. This is what makes item 4 possible.

4. **Add a committed expansion cache (the sqlx offline model). This is the most important
   addition.** As briefed, every crate that depends, even transitively, on a crate using `lean!`
   downloads 640 MB and unpacks 3.2 GB on first build, and cannot build offline, on docs.rs, in
   Nix or Bazel sandboxes, or on Windows. With the results of Lean stored in the repository and
   shipped in the package, only the author and CI need Lean; CI re-checks everything. The local
   cache already stores exactly the data needed (Lean's output per snippet), so this is a second
   lookup directory plus a write mode.

5. **A file form is first class, not an afterthought.** Nobody writes a non-trivial Lean proof
   without Lean's own editor support. `lean_file!("src/x.lean")` plus a `lean-toolchain` file
   gives the Lean language server on the file and has no lexical limits. The token form is for
   short ASCII definitions; the raw string form covers the rest inline.

6. **Exported signatures come from Lean types, not IR types.** In the IR `Bool` is `u8`, `Char`
   and `Int32` are `u32`. The driver reports the Lean-level type of every exported parameter and
   the wrapper converts (`bool`, `char`, `i32`). Exports taking a proof or a type are rejected: a
   Rust caller cannot supply a proof, and dropping it would make a safe wrapper unsound.

7. **The runtime exists from the first milestone.** "No runtime" for scalars buys nothing: the
   user already depends on the facade crate. Every Lean primitive, `lean_uint32_shift_left`
   included, is one Rust function with the C function's exact semantics, testable on its own.
   The expansion calls it instead of inlining arithmetic.

8. **`bv_decide` and `native_decide` are rejected by default, and need an opt-in.** Both add
   axioms that say "this compiled check returned true". That is correct under the brief's rule,
   but `bv_decide` is the main tactic for fixed-width integer proofs, the brief's core use case.
   Proposed opt-in: `[package.metadata.inlean] trust-compiler = true` in the using crate's
   `Cargo.toml`, visible in review.

9. **Under rust-analyzer the macro never runs Lean.** Its macro server returns no source text
   and reports every token at line 1, column 1 (a protocol that fixes this exists but is off by
   default), and it re-expands on every keystroke. There the macro answers from the cache, by
   exact text for the string and file forms and by token sequence for the token form, and
   otherwise expands to nothing. `cargo check` on save reports the real result.

10. **Prior art exists.** Two projects already run Lean on a Rust runtime; see below for why
    inlean still has its own.

## Prior art

Two projects published in the last ten weeks translate Lean's compiler output to Rust and run it
on a Rust runtime, both Apache-2.0:

- **lungo** (`machinefabric/lungo-rs`): `build.rs` plus a Lake project and `include_lean!`; a
  full runtime port including IO and tasks; differential tests against Lean's native backend;
  also emits Go, Python, Swift, TypeScript, C. Supports Lean 4.34.1 and 4.35.0.
- **leanfran** (`conao3/lean-leanfran`): `lean!` over a raw string, a `leanfran sync` command that
  runs Lake and writes generated Rust into the repository, seven host languages. Lean 4.35.0.

Neither offers what this design is about: one dependency, no command, no Lake project, no
`build.rs`, inline tokens, proofs checked by the ordinary `cargo build` with errors on the Rust
line. Both runtimes are shaped by serving several host languages through a C interface, and more
than half of lungo's is IO, tasks and a wire format.

**Decision (2026-12-04): inlean has its own runtime.** It only has to serve Rust callers and
pure functions, which makes it a fraction of the size, lets it be compiled with the application
and inlined into it, and lets the boundary types be Rust types. Both projects are Apache-2.0 and
remain a reference where Lean's C sources are not enough.

## Architecture

```
lean! { ... }          proc macro (inlean-macros)
   │  recover exact text, pad and dedent so Lean's columns map back by two constants
   ▼
inlean-codegen::expand
   │  cache hit? ──────────────────────────────────────────────┐
   ▼                                                           │
lean --run Driver.lean snippet.lean        (real Lean 4.36.0)  │
   │  elaborates the snippet as one non-module file            │
   │  stdout: Lean's messages as JSON lines, then one object:  │
   │    exports + Lean-level signatures, IR of everything they │
   │    reach, declarations that break the trust policy        │
   ▼                                                           ▼
policy check ─► IR (ir.rs) ─► Rust source (emit.rs) ─► TokenStream
                                   calls ::inlean::__rt (inlean-runtime)
```

Crates: `inlean` (facade: macros plus the runtime re-exported as `__rt`), `inlean-macros`,
`inlean-codegen` (plain library, so the translator is testable and usable from tools),
`inlean-runtime`. No third-party dependencies: the JSON reader and SHA-256 are in-tree, which
keeps the macro's build time and supply chain minimal.

### Recovering the text

`Span::call_site().source_text()` returns the whole invocation, comments included (stable since
1.66). The content between the delimiters is padded so that its first line starts at its real
column, then the common indentation is removed, so the cache key does not change when a block is
re-indented. A Lean position maps back by adding a line offset and a column offset.

Inside another macro's expansion the call site is that macro's body. The macro detects this (the
first token is not where the text says) and rebuilds the text from each token's line and column
(stable since 1.88). Comments are lost on that path, layout is kept.

Errors are spanned from the first to the last token Lean's range covers. For the string and file
forms only the literal can be spanned, so the message carries `file:line:column`.

### Lexical limits of the token form (checked)

Fine: `->`, `<-`, `=>`, `fun`, Greek identifiers, `λ`, `/- -/` and `/-- -/` comments, char and
string literals, `s!"..."`, `#[..]`, `p.2.1`, `@&`, `$`, `|>.`, Rust keywords as names, comments
with an even number of apostrophes.

Rejected by Rust's lexer: `→ ≤ ∧ ∨ × ⟨ ⟩ · ₁ « »`, primes (`x'`), `//`, backslash (so `/\` and
`\/` too), backtick, an odd apostrophe in a comment. There is no ASCII spelling of `⟨a, b⟩`.

### Translation

One Rust function per IR declaration, named with Lean's own symbol mangling, in a hidden module;
one `pub fn` wrapper per export beside it.

- **Join points** become labeled blocks that evaluate to the join point's arguments, followed by
  its body: `let (p,) = 'j_1: { ...; break 'j_1 (v,); }; body`. Jumps only go forward to a join
  point of an enclosing scope; the emitter checks this and reports an error otherwise.
- **Self tail calls** become parameter reassignment and `continue` of a loop around the body,
  as Lean's C emitter does with `goto _start`.
- **Externs** map by name: `lean_<type>_<op>` is `rt::scalar::<type>::<op>`. Erased arguments
  are dropped, as in C. An extern the runtime lacks is a compile error naming it. An extern of
  the block that the crate binds to a Rust function is called through a shim (see Trusted
  functions and foreign types).
- **Constants** (declarations without parameters) are functions for scalars and `OnceLock`
  cells for objects. Lean's own C backend now initializes closed terms lazily too
  (`lean_obj_once`), so lazy initialization is equivalent.
- **`IntN.ofNat <literal>`** is folded in safe Rust, because Lean leaves it as a run-time `Nat`
  conversion.
- **Float literals** make a snippet need the object runtime: `0.5` compiles to
  `Float.ofScientific 5 true 1`, which is Lean code over `Nat`.
- **Unsupported code** is reported once per exported function, at its name, with the first
  reason found on the way from it. A signature that cannot cross into Rust is reported instead
  of anything in the body.

### Objects

A snippet whose functions use only unboxed scalars is emitted as safe Rust. Any other snippet
is emitted whole in a second form: every function is an `unsafe fn` over `rt::Obj`, with the
`inc`/`dec` instructions Lean's compiler placed, as its C emitter would write them. The stored
IR has reset/reuse already expanded into `isShared`, `set` and `del`, which has no safe RAII
equivalent, so a safe expansion would mean recompiling the standard library from an earlier
phase. `#![forbid(unsafe_code)]` in a user crate does not reject `unsafe` in a proc macro's
expansion (checked). The wrapper of an export is always a safe function.

The runtime (`inlean-runtime`) follows `lean.h`:

- **`Obj`** is a pointer to a header, or a number in the pointer bits with the lowest bit set.
  The header is a reference count, a size, a field count and a tag. A count of zero marks a
  persistent object, which is never counted, freed or updated in place.
- **Freeing** uses a work list on the heap, so a long list does not overflow the stack.
- **Small objects are recycled.** An object of up to 128 bytes goes to a per-thread free list
  for its size instead of back to the system allocator, and the next object of that size is
  taken from there. Lean code allocates for nearly every operation, so this speeds up all
  object-heavy code, not only big numbers. The pool itself has no destructor, so reaching it
  costs no check on each allocation; a separate guard returns its blocks to the system when
  the thread ends.
- **Constructor objects** hold object fields, then word-sized scalars, then other scalars; the
  emitter passes field positions as Lean computed them, and the runtime turns them into byte
  offsets for the target.
- **Closures** hold a function pointer, its arity and the arguments fixed so far. `apply`
  handles too few, exactly enough and too many arguments. Functions of more than 16 parameters
  cannot be closures yet.
- **Constants** that are objects are computed on first use in a `OnceLock`, made persistent,
  and then shared by all threads.
- **`Nat`** is a number in the pointer bits when it fits a word minus one bit, and otherwise a
  heap object with 64-bit limbs, which follow the header in the same allocation. The
  arithmetic is in-tree and schoolbook (Knuth's algorithm D for division): no dependency, fine
  for numbers of a few hundred digits, slow for thousands. It builds a result of up to 512
  bits in a buffer on the stack and allocates once, for the result. A power of two is built by
  a shift, and a number is reduced modulo one by a mask, not by division; this is the
  operation behind every `BitVec` result. The loops index plain slices of limbs, Knuth's
  algorithm estimates each quotient digit with word-sized divisions, and freeing a number
  skips the walk over child objects, since it has none.
- **Strings, byte arrays, float arrays and arrays are one kind of object**: a header
  followed by a Rust value, which is a `String`, a `Vec<u8>`, a `Vec<f64>` or a `Vec` of
  objects. The operations are written once, generic in the
  value: make an object of a value, borrow the value, make the value exclusive for an update
  in place (the object itself if nothing else refers to it, a copy otherwise), and take the
  value out (the value itself if nothing else refers to the object, a copy otherwise). A
  conversion to Rust is the last of these, which is why a string or a byte array can leave
  Lean without a copy. The object is allocated like any other: a string or an array object
  is 32 bytes and comes from the per-thread pool.
- **External objects** hold a value of a type the runtime does not know: the Rust value of an
  opaque type (see Opaque types). The tag is 254, the one Lean uses for objects foreign to its
  runtime. The header is followed by a pointer to a class, which knows how to free the object
  and drop the value, and then the value; the header's `other` byte gives the class's
  offset, so freeing finds it without knowing the type. It is the generic held object of
  strings and arrays with the class added, allocated like any other object. A type aligned to
  more than 8 bytes, such as one holding a `u128`, does not fit the pool's blocks and gets a
  block of its own from the system allocator.
- A debug build counts live objects per thread (`live_objects()`), so tests can assert that a
  call leaves nothing behind.

### The boundary

The types in an export's signature are what "seamless" means in practice.

| Lean | Rust parameter | Rust result |
| --- | --- | --- |
| `UIntN`, `IntN`, `USize`, `ISize`, `Bool`, `Char`, `Float`, `Float32` | `uN`, `iN`, `usize`, `isize`, `bool`, `char`, `f64`, `f32` | same |
| `Nat`, `Int` | `impl Into<Nat>`, `impl Into<Int>`: a machine integer, the type, or a reference to it | `inlean::Nat`, `inlean::Int` |
| `BitVec w`, w = 8, 16, 32, 64, 128 | `u8`, `u16`, `u32`, `u64`, `u128` | same |
| `BitVec w`, w any other multiple of 64 | `[u64; w/64]`, least significant limb first | same |
| `String` | `impl Pass<String>` | `String` |
| `ByteArray`, `FloatArray` | `impl Pass<Vec<u8>>`, `impl Pass<Vec<f64>>` | `Vec<u8>`, `Vec<f64>` |
| `Array α`, `List α` | `impl Pass<Vec<T>>` | `Vec<T>` |
| `Option α` | `impl Pass<Option<T>>` | `Option<T>` |
| `α × β` | `impl Pass<(A, B)>` | `(A, B)` |
| `Except ε α` | `impl Pass<Result<T, E>>` | `Result<T, E>` |
| `Std.HashMap κ α`, `Std.HashSet κ` | `impl Pass<HashMap<K, V>>`, `impl Pass<HashSet<K>>` | `HashMap<K, V>`, `HashSet<K>` |
| a structure or inductive type of the block | `impl Pass<T>`, `T` the generated Rust struct or enum | the generated type |
| a primitive type the crate names in `Cargo.toml` | `impl Pass<T>`, `T` the primitive's `Rust` type | `T` |
| an opaque type of the block that the crate names in `Cargo.toml` | `impl Pass<T>`, `T` the named Rust type | `T` |

A parameter follows one rule. A scalar and a `BitVec` word are the Rust type itself, since
they are copied either way. `Nat` and `Int` are `impl Into<Nat>` and `impl Into<Int>`, since a
caller has a machine integer more often than the type. Every other type is `impl Pass<T>`,
where `T` is the type of the result column. Nested types use that form
(`Array (Option String)` is `Vec<Option<String>>`). `Unit` inside another type is `()`, so
`Except String Unit` is `Result<(), String>`. Lean names the error type of `Except` first and
Rust names it last; the generated signature follows Rust.

`inlean::Pass<T>` is public. It is implemented for `T`, which moves into Lean, and for `&T`,
which is copied. It is also implemented for `Box<T>`, `&Box<T>`, `&Rc<T>`, `&Arc<T>` and
`Cow<'_, T>`; for `&str` and `Cow<'_, str>` when `T` is `String`; and for `&[E]`, `&[E; N]`,
`[E; N]` and `Cow<'_, [E]>` when `T` is `Vec<E>`. A call written against a borrowed signature,
such as `f(&words)`, `f(&[a, b])`, `f("text")` or `f(&job)`, therefore compiles, and passing
the value is how a caller moves it. The forms apply to the argument as a whole: inside a
`Vec`, a tuple or an `Option` the elements are the owned type, so an array of `&str` is not a
`Vec<String>`.

The direction is interoperation with the types Rust programs already use, so several Lean
types share one Rust type: `Array` and `List` are both `Vec`, and `ByteArray` and
`Array UInt8` are both `Vec<u8>`. The Rust type therefore does not determine the conversion.
Generated code names it: a type that implements the runtime's `Codec` trait and mirrors the
Lean type. The codec of a type from Lean's library has the type's name, as in
`codec::Array<codec::Option<codec::String>>`. A generated struct or enum comes with a codec of
its own, generic in the codecs of its type arguments.

A `Codec` has the Rust type that owns a value (`Rust`), how Lean passes the type (`Repr`: an
object, `Obj`, or the unboxed scalar Lean uses for it), and three safe conversions:

- `into_lean(Rust) -> Value<Self>`, for a value that is given up. What can move is moved.
- `to_lean(&Rust) -> Value<Self>`, for a value that stays with the caller. A copy.
- `from_lean(Value<Self>) -> Rust`. What nothing else refers to is taken out, the rest copied.

`Value<C>` is a Lean value together with its type and the one reference its holder owns.
Dropping it releases the reference. That is what makes the conversions safe functions. The
one unsafe claim at the boundary is `Value::from_raw`, where a wrapper states what the Lean
function returned. A wrapper whose block uses only scalars makes its result with the safe
`Value::from_scalar` instead, and has no `unsafe`. A parameter of the form `impl Pass<T>`
becomes a `Value` through `into_lean` or `to_lean`, chosen by the form of the argument. A
conversion of a primitive type of the crate may panic; it leaves no Lean object behind, since
what was made so far is held by `Value`s or a guard and released as the panic unwinds.

What is copied and what is moved:

- A `String`, `Vec<u8>` or `Vec<f64>` given by value becomes the Lean object without a copy,
  because the runtime keeps exactly that Rust value inside the object (see Objects). This
  holds at any depth: inside a `Vec`, an `Option`, a pair, a `Result`, a struct or an enum. A
  value given by reference is copied.
- A result is taken apart by the rule Lean's own compiled code follows: an object that
  nothing else in Lean refers to is taken, so its fields and its buffer move out and a string
  that went in by value comes back in the same buffer; an object that is still shared is
  copied. A string that Lean holds twice in a result comes back as two `String`s, one of them
  a copy.
- An `Array` or `List` itself is rebuilt element by element in both directions: Lean's
  compiler assumes that the elements of an `Array` are objects, so a `Vec<u32>` cannot be one
  as it is, and a `List` is one object per element. The elements move as above.
- A map or set cannot be laid out from outside, since the place of an entry depends on Lean's
  hash of its key. For each map or set type in a signature the driver adds two functions to the
  snippet, from and to an array of entries, built from Lean's own `ofArray` and `toArray`. The
  Rust side converts through them. Keys must be `Eq + Hash` in Rust. Generated types derive
  both unless they hold a float or a map; a key type that cannot be hashed is rejected with a
  message that says so, and so is a key type that is or holds a type the crate names in
  `Cargo.toml`, which may not be `Eq + Hash`.
- A type that Lean passes as a scalar crosses as that scalar, with no box: an enumeration (an
  inductive type whose constructors have no fields), a structure that Lean represents as its
  one field when that field is a scalar, and a primitive type of the crate whose Lean type is
  one of these or a scalar. As an element of an array, or a field of a polymorphic type, it
  is boxed, as Lean boxes it.
- A value of an opaque type is not converted at all: the object holds the Rust value itself,
  which moves in and moves back out (see Opaque types).

### Cost of a crossing

`benches/crossing` (`cargo run --release -p inlean-bench`) times a Lean function that returns
its argument, so one call is one crossing in and one crossing out, dropping the result
included. Apple M1 Pro, rustc 1.100 nightly, release build, median nanoseconds per call.
"Before" is commit c01499e, before parameters took `impl Pass<T>` and values moved at any
depth.

| Value | Before | Now |
| --- | --- | --- |
| `UInt64` | 0.4 | 0.4 |
| a crate's own type over a structure of one `UInt64` | 14.4 | 0.4 |
| `String`, 64 bytes, by value | 36.5 | 15.9 |
| `String`, 64 bytes, as `&str` | 53.1 | 30.8 |
| `Array String`, 16 strings of 32 bytes, as `&[String]` | 1615 | 625 |
| the same, as a `Vec<String>` by value | not possible | 401 |
| a structure of two `String`s and a `UInt32`, by reference | 209 | 79 |
| the same, by value | not possible | 41 |
| `Option String`, 64 bytes, by value | 75 | 22 |
| `ByteArray`, 1024 bytes, by value | 52 | 34 |
| `ByteArray`, 1024 bytes, as `&[u8]` | 76 | 54 |
| `BitVec 256` as `[u64; 4]`, above 2^200 | 13 | 14 |
| a crate's own string type (`Arc<str>`, 64 bytes) | 117 | 68 |
| `Nat`, 2^100, by reference | 4.2 | 4.2 |
| `List Nat`, 64 small numbers | 982 | 680 |
| `Std.HashMap String Nat`, 16 entries | 3900 | 2765 |
| an opaque type holding a `String`, 64 bytes, by value | not possible | 14 |
| the same, by reference | not possible | 43 |
| an opaque `Rc<String>`, by value | not possible | 2.1 |
| an opaque `[u8; 1024]`, by value | not possible | 126 |

Three costs did not change, for reasons outside the conversions:

- A wide integer costs one small object each way, because Lean keeps a `BitVec` as a `Nat`.
- A list costs one object per element, because that is what a Lean list is.
- A map or set goes through an array of pairs and Lean's own constructors, because the place
  of an entry depends on Lean's hash of its key.

An opaque value costs one object each way and no conversion. What the object holds is the value
itself, so a large value kept inline is copied into the object and out again: 1024 bytes cost
126 ns where an `Rc` of the same data costs 2 ns. A large opaque value belongs behind a pointer.

The same benchmark times calls from Lean into trusted functions: a `Nat.fold` of 10,000 steps
inside one exported call, median nanoseconds per step.

| Step | |
| --- | --- |
| the loop alone | 7.2 |
| a trusted function over `UInt64` | 7.2 |
| the same function, translated from Lean | 7.2 |
| `mulDiv` over `BitVec 64`, trusted, in a `u128` | 93 |
| the same, its model over `Nat`, translated from Lean | 163 |
| the size of a `String` of 64 bytes, lent with `@&` | 7.5 |
| the same, owned | 35 |
| the size of a `String` of 4 KiB, lent | 7.6 |
| the same, owned | 97 |
| the low bits of a `Nat`, 2^100, lent | 9.6 |
| the same, owned | 10.6 |
| `incr` of a foreign counter held as a `u64` | 8.4 |
| the same on a Lean structure over `Nat` | 12.3 |
| an update of a foreign `Vec<u64>` of 16 elements | 22.6 |
| the same, of 65,536 elements | 22.2 |

A call of a trusted function over scalars costs nothing that can be measured: the function
between Lean's code and the Rust function is inlined. Where Rust has the better representation
it wins. `mulDiv` multiplies in a `u128` where its model goes through `Nat`; 60 ns of both rows
is an addition on the `BitVec 64` around the call, which Lean keeps as a `Nat`. A lent string
costs the same at any length. An owned one is copied here, because the loop still holds it;
one that Lean holds the only reference to is moved. A foreign value that a function takes and
returns stays unique, so the function changes it in place: an update costs the same at 16 and
at 65,536 elements. A foreign value crossing an export costs what an opaque value costs, 2 ns
for the counter.

### Wide integers

`BitVec w` crosses as `u8`, `u16`, `u32`, `u64` or `u128` when w is one of those widths, and
as `[u64; w/64]` with the least significant limb first when w is any other positive multiple
of 64, so `BitVec 256` is `[u64; 4]`. It crosses by value in both directions, at any depth.
The codec is `codec::BitVec<W>` over a `Word` type.

- **Exact widths only.** A Rust type of another width would have bit patterns that no
  bit vector of width w has, and the conversion would have to truncate, panic or fail at run
  time. Each of those is a partial conversion, which principle 4 rules out. Any other width
  is rejected at compile time with the list of supported types.
- **Limbs, not a type of inlean's own.** Fixed-width integer libraries (`ruint`,
  `primitive-types`, `ethnum` and others) all expose their words as `u64` or `u128` limbs,
  little-endian. A plain array is what each of them converts from and to without a copy
  of anything but the limbs, and it adds no type to learn. `Nat` has the same conversions:
  `Nat::from_limbs(&[u64])`, `Nat::to_limbs()`, `Nat::from([u64; N])` and
  `<[u64; N]>::try_from(&nat)`, which fails with `TooLarge`.
- **Lean keeps a bit vector as the natural number it encodes.** Crossing therefore copies the
  limbs once and allocates nothing for a value below 2^63, which is a number in the pointer
  bits. An operation on a value of 2^63 or more makes a heap object, as every `Nat`
  operation does.

### A crate's own primitive types

A crate can choose the Rust type of a Lean type: any type, from any crate. It implements
`Primitive` on a marker type of its own, with `type Lean` the type inlean gives the Lean type by
default, `type Rust` the type wanted, and safe functions between them, and names the marker
under `[package.metadata.inlean.types]`:

```toml
"BitVec 256" = "crate::U256Primitive"
```

The key is the Lean type as written after abbreviations are unfolded; an `abbrev U256 :=
BitVec 256` is matched by `"BitVec 256"`. The path must start with `crate::` or `::`, since the expansion is used in modules the manifest knows nothing about.
Generated code names `<Path as Primitive>::Rust` as the type and `codec::Via<C, Path>` as the
codec, where `C` is the default codec; `Via` converts through `C` and then the primitive. A
parameter is `impl Pass<T>`, so the caller passes the value or a reference. A result and a
field are `T`. A generated struct or enum with a field of such a type derives `Clone`,
`Debug` and `PartialEq` only: nothing is known about the foreign type, so `Eq` and `Hash` are
not assumed.

The functions are `to_lean(&Rust) -> Lean` for a value that stays with the caller,
`from_lean(Lean) -> Rust`, and `into_lean(Rust) -> Lean` for a value that is given up. The last
is optional: by default it calls `to_lean`, and a crate implements it when the value owns
something that can move, such as a buffer. Either way the `Lean` value is the conversion's own
and moves into Lean through `C::into_lean`, so it is not copied a second time. The trait's
documentation states the contract: the functions are total, and a value that goes to Lean and
comes back is the same value. A function written in Lean is proved for every value of its
Lean types, and that is only worth something if every Rust value is one of them.

`Via` takes its representation from `C`. A primitive whose Lean type Lean passes as a scalar
(a fixed-width integer, an enumeration, a structure Lean represents as a scalar field)
therefore crosses as that scalar, with no object, and costs what the scalar costs.

Why a trait on a marker type, named once in `Cargo.toml`, and not a conversion at each call:

- **One declaration.** The choice is made once per crate and holds in every block, every
  signature and every generated type, so no caller writes a conversion.
- **Generated types carry the user's type.** A struct declared in Lean gets a field of the
  chosen type. A conversion at the call could not reach inside it.
- **No orphan-rule problem.** A trait implemented by the crate for a third-party type would
  need either the trait or the type to be local. The marker is local, so neither has to be.
- **No `unsafe` in user code.** The functions are between Rust values; the object
  runtime stays behind the default codec.

The same works for any Lean type, not only bit vectors. `Nat` can be a fixed 512-bit integer
with `type Lean = inlean::Nat`, `Nat::from_limbs` one way and `<[u64; 8]>::try_from(nat)` the
other.

### Cost of wide integers

Measured on an Apple Silicon laptop, release build, through the boundary, with
`ruint::aliases::U256` as a primitive type of the crate:

| | per call |
| --- | --- |
| a 256-bit wrapping add, `BitVec 256` | about 74 ns |
| a constant-product swap formula (`amountIn * 997 * reserveOut / (reserveIn * 1000 + amountIn * 997)`, `none` on overflow), `BitVec 256` over `Nat` | about 235 ns |
| the same formula written directly with checked `ruint` operations | about 31 ns |

The runtime's kernels alone, on operands of two and three limbs: add 21 ns, multiply 21 ns,
divide 58 to 68 ns, allocating and freeing one small object about 8 ns.

The `BitVec` numbers came down in steps: 775 ns for the add and 1300 ns for the formula before
any tuning, 100 ns and 335 ns after the first round (a power of two built by a shift and
reduced by a mask, one allocation per big number, results built on the stack, recycling of
small objects), and the numbers above after the second (loops over plain slices, word-sized
division steps, fast release of numbers, a pool without a destructor check on each allocation). The native
baseline, measured more carefully, is 31 ns, not the 55 ns recorded before.

The floor is structural. Lean's compiler represents every value wider than 64 bits as a heap
object, so each intermediate result is an allocation and a release, about 8 ns the pair on
macOS, mostly thread-local access, plus arithmetic over a limb vector of any length. On this
formula that comes to about eight times a native fixed-width library.

`Inlean.UInt w`, a type with native operations on the limbs, was removed on 2026-12-04: it is a
foreign type, not a primitive one. That mechanism now exists (see Trusted functions and foreign
types); the type has not been brought back. With it a 256-bit
wrapping add took about 46 ns, against 74 ns for `BitVec`, and the swap formula about 252 ns.

### Opaque types

A primitive type is converted into Lean's own representation. An opaque type is not converted
at all: Lean carries a Rust value it cannot look inside, such as a handle, a parsed URL or an
`Arc` of the program's state. The block declares the type in plain Lean, `opaque Url : Type`,
and the crate names its Rust type under `[package.metadata.inlean.opaque]`:

```toml
"Url" = "crate::Url"
```

The key is the name of the Lean type, the value the path of the Rust type, starting with
`crate::` or `::`. A generic type is named through a type alias of the crate
(`pub type SharedConfig = Arc<Config>;`, then `"Config" = "crate::SharedConfig"`). No trait
is implemented and no code is written. A parameter is `impl Pass<T>` like any other; a result,
an element and a field are `T`. A structure or inductive type of the block may have a field of
an opaque type, and its Rust definition gets a field of the Rust type. The codec is
`codec::Opaque<T>`.

**Why it is sound.** Lean has no way to look inside a value of a type declared
`opaque Name : Type`, and no way to make one. The type has no constructors and no eliminator,
the kernel does not unfold it, and it has no `Inhabited` instance. The routes around that
(`sorry`, `unsafe`, `unsafeCast`, `@[implemented_by]`, `@[extern]`, a proof as a parameter) are
already rejected by the trust policy or by the boundary, except an `@[extern]` declaration the
crate binds to a Rust function, which is then the one place a value can be made or read. Lean's compiler passes such a value as
an object (`tobj`), and compiled code only passes it on, takes another reference to it and
gives references up (checked against Lean 4.36.0). Code that cannot inspect a value cannot
depend on what it is, so a theorem about a function over an opaque type holds for every Rust
value of the named type. The driver reports which types of the block are opaque
(`collectOpaques` in `Driver.lean`), and the generator refuses a Rust type named for a Lean type
that is not opaque: a Rust value may only stand for a type Lean cannot look inside. A
structure or inductive type of the block is named in a table of its own (see Trusted functions
and foreign types), and the message for a name in the wrong table says which one it belongs in.

**Representation and cost.** The value sits in an external object (see Objects). By value it
moves in, and it moves back out when nothing else in Lean refers to it, so a value that went in
comes back as the same value, with no clone. A value passed by reference is cloned. The cost
is one small object each way. A value that Lean holds in two places comes out as one moved
value and one clone. When Lean gives up the last reference to a value it did not return, the
Rust value is dropped at that point.

**Requirements.** The Rust type is `Clone`, because Lean may hold one value in several places
and each must become a Rust value of its own; a type that cannot or should not be cloned goes
in an `Rc` or an `Arc`. It is `'static`. As a field of a generated struct or enum it must also
be `Debug` and `PartialEq`, since the generated type derives `Clone`, `Debug` and `PartialEq`;
it does not derive `Eq` or `Hash`, and an opaque type cannot be a map key.

**Errors.** An opaque type in an exported signature or in a field of a generated type with no
Rust type in `Cargo.toml` fails the build and says what to add. A Rust type named for a Lean
type there that the block does not declare `opaque` fails the build. A path that does not start with
`crate::` or `::` fails the build. A Rust type that is not `Clone` is reported by rustc (the
trait bound `T: Clone` is not satisfied) at the macro.

**Limits.** The type must be declared in the block itself and have no parameters:
`opaque Handle (α : Type) : Type` cannot cross. Since nothing can make a value in Lean, the type
has no `Inhabited` instance, so `xs[i]!` and `get!` over such values are Lean errors; `xs[i]?`
or pattern matching is used instead. Lean cannot compare, hash or print an opaque value.

### Trusted functions and foreign types

Two things let a crate bring its own Rust into a block. An `@[extern]` declaration of the block
runs a Rust function that the crate names under `[package.metadata.inlean.trusted]`: the
declaration is *bound*, and the function is *trusted*. A structure or inductive type of the
block that the crate names under `[package.metadata.inlean.foreign]` is a *foreign type*: Lean
carries a Rust value for it as for an opaque type, and its Lean definition is a *model* that
only the bodies of bound declarations may use. The bodies of bound declarations are models
too. Proofs are about models; the trusted functions run.

```toml
[package.metadata.inlean.foreign]
"Counter" = "crate::Counter"

[package.metadata.inlean.trusted]
"Counter.incr" = "crate::Counter::incr"
"mulDiv" = "crate::mul_div"
```

Each kind of thing has its own table: `types` for primitive types, `opaque` for types declared
`opaque`, `foreign` for types with a definition, `trusted` for functions. Naming a type in
`opaque` or `foreign` adds nothing to what is trusted: without a trusted function no compiled
code can make or read a value of it. Only `trusted` entries are trusted.

**What the driver reports.** Three things beside the exports:

- `bound`: the signatures of the block's `@[extern]` declarations, in the same form as the
  exports' (`boundDecls` and `exportJson` in `Driver.lean`). The types these signatures use get
  Rust definitions and map adapters like the exports' types do.
- `inspected`: for each export, and for each function the driver adds for maps and sets, the
  types of the block that code reachable from it builds or takes apart, each with one
  declaration that does so (`inspected` and `scanCode`). It is read from the compiler's LCNF
  code of the base phase, kept in `Compiler.LCNF.baseExt`, where types are not yet erased: a
  constructor names its type, a field access is a `proj` with the structure's name, and a
  `cases` names the type it matches on. The final IR cannot answer the question. Its
  projections are untyped, and the projection of a structure that Lean represents as its one
  field is not there at all, since the value is the field. Two more forms count as looking
  inside. `T.ctorIdx` of a type with several constructors compiles to a call of
  `getObjTagNat`, a read of the object's tag, with no projection or match, so the scan looks
  for that call and takes the type from its type argument. A reference to a declaration that
  Lean derives under the type's name and that has no base-phase code of its own, such as a
  projection function or a `ctorIdx` that was not inlined, is taken to read the type
  (`derivedFrom?`). The body of an `@[extern]` declaration is not compiled, so it is not
  scanned: that is the one place the model may be used. References are followed through the
  base-phase code, so a lambda or a specialisation of a library function over the type is
  found where it is compiled.
- `passed`: for each type of the block without parameters, the IR type Lean passes a value
  of it as (`toIRType` of its mono and impure type). This differs from the type's own
  representation for a structure Lean represents as its one field, which is passed as that
  field: `tobj` for a structure over `Nat`, `f64` for one over `Float`.

The opaque types of the block now include Lean's idiom for a type known to have a value,
`def Token : Type := TokenPointed.type` for a `TokenPointed` declared
`opaque TokenPointed : NonemptyType` (`isOpaqueType`). An `opaque` declaration needs a value of
its result type, which `opaque Url : Type` does not provide, so a bound declaration that
returns an opaque type needs this form. Lean passes both forms as `tobj`.

**What the generator checks.** `Options::from_manifest` reads the `foreign` and `trusted`
tables and rejects a path that does not start with `crate::` or `::`. The trust policy's
`@[extern]` violation is dropped for a declaration the `trusted` table lists. A name under
`foreign` is a foreign type if the block defines it as a structure or inductive type (`model`
in `boundary.rs`). Where a signature uses it, `held_problem` rejects it if the block does not
define it, if it takes parameters, or if `passed` is not `obj` or `tobj`, and rejects a type
named in the wrong table: a type the block declares `opaque` under `foreign`, a type it defines
under `opaque`. A number is copied without a reference count and read without a call, so an
object in its place would be used after it is freed, or read as the number. An export whose `inspected` entries
name a foreign type fails with the declaration that looked inside; an entry from a map or set
function fails the block at its first export. Among the declarations the exports reach, one
that the table lists but that has Lean code fails (no Rust function would run for it), and a
bound declaration with a type parameter fails (a Rust function has concrete types). A table
entry for a declaration no export reaches is ignored, since one table serves every block of
the crate. No Rust definition is generated for a foreign type, nor for a type that only a
model mentions, and no codec for a map that only a model mentions: `crossing` in `boundary.rs`
collects the types and maps that the signatures of exports and bound declarations reach, and
stops at opaque and foreign types. The driver does not know which types are foreign, so it
adds its map functions for every map it sees; the ones for a map that does not cross are never
called.

**Why "nothing compiled looks inside", and not "calls are redirected".** Lean's own runtime
types, such as `String`, `Array` and `Nat`, have a representation that is not their Lean
definition, and Lean's compiler handles that by knowing each of them by name. A user structure
gets no such treatment: marking its operations `@[extern]` does not change how a field access or
a `match` elsewhere compiles, which is a direct projection or a case on the object's tag. There
is no call to send to Rust. The only sound arrangement is that no compiled code uses the model
at all, and the driver checks exactly that.

**The shim.** For each bound declaration that the exports reach, the generator emits a hidden
function, `<module>_<symbol>` (the block's hidden module name and Lean's mangled symbol),
beside the hidden module, and the translated code calls it as `super::<module>_<symbol>`
where Lean calls the declaration (`shim` in `emit.rs`). It is an export read in the other
direction, with the same codecs:

- a scalar argument becomes the Rust value through `Codec::from_lean` of
  `Value::from_scalar`;
- an argument Lean gives up becomes the Rust value through `Codec::from_lean` of
  `Value::from_raw`, which takes over Lean's reference;
- an argument Lean lends (`@&`) is wrapped as a `Value` under `ManuallyDrop`, so that its
  reference stays with the caller, and reaches the function as `&Rust` through `Codec::lend`.
  The default `lend` copies the value out for the call; the codecs of `Nat`, `Int`, `String`,
  `ByteArray`, `FloatArray` and `Opaque<T>` lend the value inside the object itself;
- an erased argument, a proof or a type, is not passed;
- the result goes back through `Codec::into_lean` and `Value::into_raw`.

The shim is an `unsafe fn` only when an argument or the result is an object, so a block over
scalars that calls a bound declaration over scalars stays safe Rust. A bound declaration is
never the function of a closure: where code passes one as a function, Lean makes the closure
of a function of its own, such as its `_boxed` function, which calls the declaration like any
other code.

A bound declaration without parameters that returns an object is a constant. Lean's IR treats
any declaration without parameters as one: it reads the value wherever the declaration is
named, stores it in several places without counting a reference, and never releases it after
lending it. A fresh counted object per call would be freed while still in use in the first case
and leaked in the second. So the shim of such a declaration holds a `static VALUE: Constant`,
calls the Rust function once inside its `init`, and returns the kept, persistent value on
every use, as the constants of the block's own code do (see Objects). A declaration without
parameters that returns a scalar is a plain call.
The shim's documentation and each export's say what is trusted: every export whose IR can reach
a bound declaration gets one line per declaration, `Trusted, not checked: <path> runs for
<declaration>.` (`trusted_reached`). A Rust function of the wrong type is a type error that
rustc reports at the macro.

**`Sync`.** Lean extracts a closed term, an expression with no free variables such as
`Counter.zero.incr`, into a constant that is computed once and then read by every thread (see
Objects). A bound declaration can be called in such a term, so what it returns can be in a
value that several threads read at once, through `&T` in a lend or a clone. The shim therefore
calls `codec::returned_by_a_trusted_function::<T>()` for every opaque or foreign Rust type
that its result type can hold (`held_types`). The function requires
`T: codec::KeptByLeanForAllThreads`, a trait every `Sync` type implements. Both exist for their
names: rustc reports the type that is not `Sync` and then says that the type has to implement
the trait, by a bound of the function, which is how the reason reaches the user. A value that only arrives through an export's
argument is never part of a constant, so a type that is not returned by a bound declaration
needs no `Sync`. The same reason keeps `inlean::Nat` and `inlean::Int` out of a returned
foreign type: they are Lean objects with non-atomic counts, and not `Sync`.

**Panics.** A trusted function that panics unwinds through the shim and the generated code as
any Rust panic does. The generated code holds Lean objects as raw pointers with no destructor,
so the objects alive in the frames the panic passes are leaked: never freed, never freed twice,
and never left half-updated, since the runtime changes no object while Rust code runs. A
`catch_unwind` around the export leaves the program usable.

**Lean's own evaluation.** A bound declaration has no native symbol in Lean's process, so
`#eval` and `native_decide` over code that calls one fail with Lean's "Could not find native
implementation of external declaration". The kernel never runs compiled code: `rfl`, `decide`
and `simp` unfold the model.

### Maps

`Std.HashMap` is Lean's own verified implementation, translated like any other code. It cannot
be swapped for Rust's map from outside: Lean's compiler inlines and specializes it into its
callers, so the IR has no `insert` or `get` left to redirect. At the boundary it is a
`HashMap<K, V>`, and `Std.HashSet` a `HashSet<K>`; both cross through the two functions the
driver adds for each map or set type in a signature (see the boundary above).

`Inlean.Map`, a map kept in a Rust `HashMap` and defined in Lean by a list model, was removed
on 2026-12-04 for the same reason as `Inlean.UInt`; the last commit that has it is 6ef957a.
inlean's own Lean library (`import Inlean`) is empty for now. It is still compiled once per
toolchain into the cache and put on Lean's search path.

Lean rejects borrow annotations (`@&`) on exported functions, so an export always takes
ownership of its arguments.

A structure or inductive type that is declared in the block and used in an exported signature
gets a Rust definition next to the functions: a `struct` with public fields for a `structure`,
an `enum` with named fields otherwise. Field names become `snake_case`, constructor names
`UpperCamelCase`. The definitions derive `Clone`, `Debug` and `PartialEq`, and `Eq` and `Hash`
when no field holds a float or a map. A field whose type
can contain the type again is a `Box`, unless a `Vec` already puts it on the heap.

The driver reports, for every such type, how Lean represents it and where each constructor
keeps each field (`getCtorLayout`): object slot, word-sized slot, or byte offset in the scalar
area. The generated conversions follow that layout and cover the special cases: a type whose
constructors have no fields is a small integer, the number of the constructor, and a
structure with one stored field is represented as that field. Both cross as Lean passes them:
an enumeration as that integer, with no object, and such a structure as its field, which is
an unboxed scalar when the field is one. The codec's `Repr` says which.

A type with type parameters becomes a generic Rust type: `structure Pair (α β : Type)` is
`Pair<T0, T1>`, and `Pair Nat String` in a signature is `Pair<Nat, String>`. This needs no
monomorphization, because Lean stores a field of a parameter's type as a boxed object whatever
the argument is, which is the form `Value::into_object` gives every codec's value. Only a
structure with a single stored field of a parameter's type changes representation with its
argument, and the wrapper computes that from the instantiated field type.

Not supported: types with indices or with parameters that are not types (`Vec3 (n : Nat)`),
types that do not use a parameter in any field, and types with a proof as a field, since a
Rust value cannot carry the proof.

Planned: unboxed arrays of the other scalar types, and optional features for `num-bigint` and
`serde`.

Objects are not `Send`: counts are not atomic. A wrapper type is therefore tied to its thread.

## Committed results

What Lean says about a block depends only on the block's text and the Lean release. A crate
can keep those results in `.inlean/` next to its `Cargo.toml` and commit them:

| | |
| --- | --- |
| default | a committed result is used if there is one; otherwise the local cache, otherwise Lean |
| `INLEAN_VENDOR=1` | every block's result is written to `.inlean/` |
| `INLEAN_VENDOR=check` | the build fails if a block's committed result is missing or differs from Lean's |

With the directory committed and shipped in the package, building the crate needs no Lean:
not for people who depend on it, not on docs.rs, not offline. The toolchain is looked up only
for a block that has to run Lean, so such a build never looks for Lean and never downloads
anything.

The variable only affects the packages being built for their own sake, not their
dependencies. It is read through `option_env!` in the expansion, so changing it makes the
compiler expand the blocks again. A file is named by a hash of the block's text, the Lean
release and a format version, and not by anything in inlean's own sources, so a published
crate still finds its results when built with a later patch release of inlean. Stale files are
not removed: delete the directory and run with `INLEAN_VENDOR=1` to start clean.

This makes a release rule. A change of the pinned Lean release (`LEAN_VERSION` in
`src/toolchain.rs`) or of the result format (`FORMAT` in `src/lean.rs`) renames every
committed result, so the `.inlean/` of every crate downstream stops matching and its users
need Lean again. Such a change ships only in a semver-breaking release (0.x to 0.(x+1)), never
in a patch release. A change to the driver or the Lean library that leaves the format alone
does not invalidate committed results.

The intended routine: the author runs `INLEAN_VENDOR=1 cargo build` before committing, and CI
runs `INLEAN_VENDOR=check cargo build`.

## Trust

A proof in a block is a theorem about a Lean definition. What runs is Rust produced from that
definition by Lean's compiler, this translator, and this runtime. None of the three is verified.
This is the same shape as Lean's own native code (compiler, C emitter, C runtime), with new code
in two of the three places, so the differential tests against real Lean are part of the trust
argument, not a nicety. The conversions at the boundary are trusted and tested the same way.

The policy applies to every declaration of a block that has a source range:

| Rejected | Why |
| --- | --- |
| `sorry` | not a proof |
| any axiom except `propext`, `Classical.choice`, `Quot.sound` | not a proof |
| `native_decide`, `bv_decide` | trust the compiler; accepted with `trust-compiler = true` under `[package.metadata.inlean]` in the crate's `Cargo.toml` |
| `unsafe`, `@[implemented_by]` | what runs is not what the proofs are about |
| `@[extern]` not listed under `[package.metadata.inlean.trusted]` in the crate's `Cargo.toml`, `@[init]` | nothing to translate |

Opaque types add nothing to what is trusted. A Rust value of an opaque type stands for a type
the block declares `opaque`, which Lean code has no way to look inside or to make, so a theorem
about a function over it holds whatever the Rust value is. What the runtime does with such a
value, holding it, sharing it and dropping it, is part of the runtime that is trusted already
(see Opaque types).

A crate can add to what is trusted, for itself only
([principle 3](docs/principles/3-what-you-proved-is-what-runs.md)). Each entry under
`[package.metadata.inlean.trusted]` has a Rust function run for an `@[extern]` declaration. The
function is trusted to return what the declaration's model returns for every argument, and to
be a function: the same result for the same arguments and no effect a caller could observe. An
`opaque` declaration has no model and asks for the second only. A foreign type's model is
trusted to describe the Rust type under those functions. Naming a type under `opaque` or
`foreign` adds nothing by itself: without a trusted function no compiled code can make or read
a value of it. A theorem in such a crate holds for the
program if every listed function matches its declaration. inlean checks everything around that
claim: the declaration is listed by name, the function's Rust type is the declaration's, no
compiled code uses a foreign type's model, and each export's documentation names the trusted
functions it reaches. It cannot check the claim itself. A block cannot add an entry, and
neither can a dependency, since the table is read from the crate's own `Cargo.toml`.

`partial def` is accepted: it runs as written and nothing can be proved about it. A block can
run arbitrary code at build time (`#eval`), as any proc macro can. Lean's bundled `leanchecker`
could replay a block through the kernel as a paranoid mode; not planned yet.

Lean's `Float.cbrt` and `Float32.cbrt` call the C library's `cbrt` and `cbrtf`. On Linux,
Rust's `f64::cbrt` and `f32::cbrt` do not reach glibc: on targets other than Apple's and
Windows, Rust's compiler-builtins defines `cbrt` and `cbrtf` itself, as weak symbols (a port of
CORE-MATH's correctly rounded `cbrt`, and FreeBSD's `cbrtf`), and those definitions take the
place of glibc's in the linked program. glibc's `cbrt` is not correctly rounded: CI on
ubuntu-24.04 found 144 results in the differential test 1 to 2 ULP apart from Lean's. On macOS
both sides use Apple's libm and agree. The runtime therefore calls `cbrtf64` and `cbrtf32` on
Linux with glibc, glibc's aliases for the same functions, exported since glibc 2.27 under names
Rust does not define; a program whose Lean code uses `cbrt` needs glibc 2.27 or later on Linux.
Of the other C math functions Lean's floats call, compiler-builtins replaces on Linux only exact
ones (`floor`, `ceil`, `round`, `sqrt`, `fabs`), where every correct implementation gives the
same result; the inexact ones (`sin`, `exp`, `log`, `pow`, ...) are left to the system libm.

## Toolchain

Pinned to one release, `LEAN_VERSION` in `src/toolchain.rs` of `inlean-codegen`. There is no
build script. `toolchain()` (re-exported as `inlean_codegen::lean::toolchain`) is called only
when a block has to run Lean, that is, when it has no committed result and none in the local
cache. It resolves, in order: `INLEAN_LEAN_TOOLCHAIN` if it is set and not empty (a directory
that is not a Lean 4.36.0 toolchain fails the block with an error naming the variable), the
elan toolchain directory of the pinned release, and `<cache>/toolchains/lean-4.36.0-<platform>`
in inlean's cache directory. The answer, an error included, holds for the rest of the compiler
process, so a failed download is not retried for each block.

If no toolchain is found, it is downloaded into the cache directory at that moment, after
`inlean: downloading Lean 4.36.0 (about 640 MB) into <dir>` is printed to stderr. The download
is the official archive from Lean's GitHub release, checked against the SHA-256 that GitHub
publishes for the asset (a table in `toolchain.rs`). It uses the system's `curl` and `tar` to
keep dependencies at zero: the `.tar.zst` when `zstd` is installed, otherwise the `.zip` with
`unzip`. The archive is unpacked into a scratch directory and renamed into place, under a lock
directory so that concurrent builds download once. Static libraries, the bundled LLVM and
`.ilean` files are not unpacked: 2.3 GB on disk instead of 3.2 GB.

`INLEAN_OFFLINE`, `CARGO_NET_OFFLINE` and `DOCS_RS` (set on docs.rs) forbid the download.
Cargo's `--offline` flag does not set `CARGO_NET_OFFLINE` for the compiler (checked with cargo
1.100), so the macro cannot see it. When downloading is forbidden or fails, or the table has
no archive for the platform (Windows), the block fails with an error that says why and how to
install Lean: with elan, or by pointing `INLEAN_LEAN_TOOLCHAIN` at a toolchain.

## Milestones

0. Spike. **Done.**
1. Scalar functions end to end, error mapping, cache. **Done.**
2. Theorems checked, trust policy. **Done.**
3. Toolchain download and pruning, done by the macro and only for a block that needs Lean.
   **Done** on macOS ARM64, where the download was run when a build script still did it, and on
   Linux x86-64, where CI runs it. macOS x86-64 and Linux ARM64 have not been run. Then the
   `trust-compiler` opt-in, and warnings through rustc instead of stderr.
4. Committed results: read from `<crate>/.inlean/`, write with `INLEAN_VENDOR=1`, verify in CI. **Done.**
5. Object runtime. **Done**: objects, structures, closures, constants, `Nat`, `Int`, strings,
   arrays. Remaining primitives are added as snippets need them.
6. The boundary. **Done**: `Nat`, strings, arrays, `Option`, pairs, generated structs and
   enums, generic types, `Int`, `List`, byte and float arrays, maps and sets, `BitVec`,
   primitive types the crate chooses, opaque types, and trusted functions with foreign
   types.
7. A native driver (compiled once per toolchain) to cut the 1.2 s per uncached block to about
   0.3 s.

## Known gaps in what is built

- Non-tail recursion, mutual recursion included, stays recursion: a deep call chain overflows
  the Rust stack. Lean's native code has the same limit but detects it.
- Warnings from Lean are printed to stderr and are not attached to a span.
- A panic in a trusted function leaks the Lean objects held by the generated code it unwinds
  through.
- A trusted function over a foreign type cannot be compared with its model by exporting the
  model, since no compiled code may use the model; it is tested in Rust alone.
- Three errors are rustc's and point at the block, not at the Lean declaration: a Rust type
  that is not `Clone`, a trusted function whose Rust type does not match its declaration, and a
  returned Rust type that is not `Sync`. Pointing at the declaration needs generated code that
  carries its position, which the token form of a block has and, on stable Rust, the string
  and file forms do not.
- A foreign type cannot take parameters, so a container of the crate's own, such as a map
  with a Lean model, is not possible yet.
- A bound declaration cannot be an effect: one that returns `IO` is not supported, as no
  `IO` is.
- Greek identifiers in the token form trigger rustc's `mixed_script_confusables` lint.
- The rust-analyzer path (cache only) is written from rust-analyzer's source and documentation;
  it has not been run inside an editor.

## Open decisions

1. Big-number arithmetic: keep the in-tree schoolbook code, or depend on `num-bigint`.
2. Visibility of exports. Now: `pub` in the enclosing module, so a private module keeps them
   private. Alternative: a visibility prefix in the macro input.
3. Lean's `panic!` and out-of-bounds `arr[i]!`: Lean prints a message and continues with a
   default value. The runtime panics instead, so a violated assumption cannot pass unnoticed.
   This is the one place where it deliberately differs from Lean.
4. `Send`/`Sync` of object wrappers (a Rust type that a bound declaration returns must already
   be `Sync`, because constants are shared): Lean's scheme (non-atomic counts, objects marked shared when
   they cross threads) or atomic counts throughout.

## Checked facts

- Lean 4.36.0, released 2026-11-16. Archives 608 to 648 MB compressed, 3.2 GB unpacked;
  macOS ARM64 archive SHA-256
  `49acada8749ad1343eff1224a3d2510ac61ed53363d37b5e738e8c587e7deabd`.
- Warm `lean` on the example: 0.2 s. The driver, interpreted with `import Lean`: 1.1 to 1.4 s,
  of which 0.3 s is the snippet. Precompiling the driver to `.olean` saves about 0.2 s; a native
  driver would not load `Lean` at all.
- IR of the example: Lean rewrites `2 * x` to `x <<< 1`; two externs, `lean_uint32_dec_le` and
  `lean_uint32_shift_left`.
- A block with six exports using `Nat`, `List`, `Array`, `String` and a structure reaches 29
  IR functions and 26 runtime primitives. `Init` references 636 distinct C symbols in total:
  about 250 fixed-width integer operations, 110 float, 57 IO, 57 string, 21 `Nat`, 19 array,
  14 `Int`, 14 byte array.
- Lean reports positions as 1-based line, 0-based column in code points; rustc as 1-based line,
  1-based column in characters.
- A user-declared axiom and `native_decide` produce no message from Lean; only `collectAxioms`
  finds them. `bv_decide` and `native_decide` appear as per-use axioms named
  `<decl>._native.<tactic>.ax_<n>`.
- rust-analyzer's default macro server: `source_text()` is `None`, `line()`/`column()` are 1. It
  sets `RUST_ANALYZER_INTERNALS_DO_NOT_USE` on the server process; there is no official marker.
- Lean's compiler gives only its own runtime types (`String`, `Array`, `Nat` and the like) a
  representation other than their definition, by knowing them by name. On a structure of the
  user's, `@[extern]` operations change nothing elsewhere: a field access compiles to a direct
  projection and a `match` to a case on the object.
- In the base-phase LCNF code (`Compiler.LCNF.baseExt`) a field access is `proj` with the
  structure's name and a `cases` names its type. In the final IR a projection is untyped, and a
  structure that Lean represents as its one field has no projection at all.
- `T.ctorIdx` is `@[implemented_by]` an always-inlined call of `getObjTagNat` for a type with
  several constructors, and a constant 0 for a type with one.
- How Lean passes a parameterless type: `structure Token where u : Unit` as `tagged`, a
  structure of one `Float` as `f64`, of one `Bool` and an enumeration as `u8`, of one `Nat` as
  `tobj`, of one `String` and of two fields as `obj`. `opaque T : Type` and a `def T : Type :=
  P.type` for `opaque P : NonemptyType` are passed as `tobj`.
- `BitVec w` is a `tobj` in the IR, also for w of 64 or less, so a lent `BitVec` parameter is
  `@& tobj`; Lean drops `@&` on a scalar parameter such as `UInt64`.
- A closed term that calls a bound declaration is extracted into a constant
  (`h._closed_0 := zero + zero` for `def h (n : Nat) := zero + zero + n` with `zero` bound).
- `#eval` of a bound declaration fails with "Could not find native implementation of external
  declaration"; `decide` and `rfl` over one go through the kernel and use its model.
- Lean's IR treats a declaration without parameters as a constant: for a bound
  `Counter.zero`, `#[c, Counter.zero, Counter.zero]` pushes the one object twice with no
  `inc`, and code that lends the value never releases it.
- `forallBoundedTelescope` with `whnfType := true` and no binders to find still unfolds the
  type, so `Shared` defined as `SharedPointed.type` comes back as `SharedPointed.1`; the driver
  keeps the result type as written for a declaration without parameters (`withSignature`).
- Unstable in proc macros as of rustc 1.100: `Span::join`, `Literal::subspan`, `Diagnostic`,
  tracked paths. Hence token-range spans via a spanned `compile_error!`, and `include_bytes!` to
  track `lean_file!` inputs.

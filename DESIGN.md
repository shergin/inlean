# inlean: inline Lean 4 in Rust, compiled to Rust

The crate is `inlean` on crates.io. `lean`, the same crate under another name, is in the
repository but not on crates.io, which reserves the name. This document is the original brief
reshaped by a research spike and a working prototype. Everything stated as fact here was checked
against Lean 4.36.0 and rustc 1.88 / 1.100 on macOS ARM64 unless another platform is named; the
section "Checked facts" lists the measurements.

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
  clauses and constants. The expansion is safe Rust, unless a structure that carries a proof
  crosses.
- Three input forms: `lean! { ... }`, `lean!(r#"..."#)`, `lean_file!("path.lean")`.
- Lean errors reported at the right Rust line and column; theorems checked on every uncached
  build; `sorry`, extra axioms, `native_decide`, `bv_decide`, `unsafe`, `@[implemented_by]`,
  `@[init]` and `@[extern]` fail the build, `@[extern]` unless the crate names a Rust function
  for the declaration. So does an `@[export]` that Lean compiles no code for.
- On-disk cache keyed by block text, Lean version and driver; a cached rebuild adds no
  measurable time.
- The toolchain is found (`INLEAN_LEAN_TOOLCHAIN`, elan) or downloaded, checksum-verified and
  pruned, by the macro and only when a block has to run Lean. A fresh project with only this
  crate as a dependency and no Lean installed built and ran the example on macOS ARM64 in 66 s,
  measured when a build script still did the download. On the Linux x86-64 CI runner the
  download and unpacking take about 30 s.
- CI runs the full test suite on macOS ARM64 (macos-26), Linux x86-64 (ubuntu-24.04), Linux
  ARM64 (ubuntu-24.04-arm) and macOS x86-64 (macos-15-intel) with Rust stable, and on the two
  x86-64 systems with Rust 1.88 as well, and all of it passes. The runtime's tests that need no
  Lean, `collections` included, also run under Miri on Linux x86-64, which checks the runtime's
  `unsafe` code for undefined behaviour and leaked memory.
- Its own object runtime: reference-counted objects, structures and inductive types,
  closures, lazily initialized constants, arbitrary-precision `Nat` and `Int`, strings and
  arrays. Lean code may use these freely inside, float literals included.
- At the boundary: `Nat` and `Int` as `inlean::Nat` and `inlean::Int`, `String` as `String`,
  byte and float arrays as `Vec<u8>` and `Vec<f64>`, `Array α` and `List α` as `Vec<T>`,
  `Option α` as `Option<T>`, `Except ε α` as `Result<T, E>`, pairs as tuples, `Std.HashMap` and
  `Std.HashSet` as the `std` collections, `BitVec w` as an unsigned integer or 64-bit limbs,
  nested freely; and any Lean type as a Rust type the crate names in its `Cargo.toml`, such as
  the types of `num-bigint` and `ruint` through `inlean-numeric`. A parameter that may own
  something is `impl Pass<T>`: the value, which moves into Lean, or a reference, which is
  copied, or lent when Lean holds the type unconverted.
- Opaque types: a type the block declares `opaque Name : Type` stands for a Rust type the
  crate names in its `Cargo.toml`, and Lean carries the Rust value itself, unconverted.
- Trusted functions and foreign types: an `@[extern]` declaration of the block runs a Rust
  function that the crate names under `[package.metadata.inlean.trusted]`, and a structure or
  inductive type of the block can stand for a Rust type named under
  `[package.metadata.inlean.foreign]`, with its Lean definition as a model that only those
  declarations use.
- Collections: `import Inlean` gives a block Rust's `Vec`, `VecDeque`, `HashMap` and
  `HashSet`, held as Rust values, or in an `Arc` with `instantiate ... as Arc`, with
  operations that run the standard library's code and models in Lean that proofs use. The
  trust is inlean's, and the crate names nothing.
- Functions as arguments: a bound declaration can take a Lean function, which the Rust function
  receives as a closure, and can be generic in a type. The collections have a fold, `any`,
  `all`, `filter`, `map` and `find?`, all on top of that but the `foldl` of a `Vec`, which is a loop
  in Lean.
- Generic exports: an exported function with type parameters is a generic Rust function, and
  Lean carries values of the types its caller chooses, unconverted.
- Structures and inductive types declared in a block cross the boundary as generated Rust
  structs and enums.
- Structures that carry a proof: a structure with a proof as a field is a Rust struct with private
  fields, which Rust code reads and passes back and only Lean code makes.

Not built yet: the string primitives outside `lean.h` (a block that reaches a
missing primitive fails to compile and names it).

## What changed from the brief, and why

1. **The "final IR" is still the right input, but it is no longer what the C backend reads.**
   Since Lean 4.30 the C emitter consumes impure LCNF, and the RC, boxing and reset/reuse passes
   moved there. `Lean.IR.Decl` is now a one-to-one lowering of that final LCNF, kept for the
   interpreter. Its bodies are persisted for imported modules (in `.ir` files), and a
   non-`module` file loads all of it, so `Lean.IR.findEnvDecl` returns the body of any standard
   library function. The driver reads that. The earlier base and mono phases are persisted too
   (`baseExt`, `monoExt`); see Objects for why they are not the input.

2. **The toolchain is looked up where Lean is run, and only when it is run.** The brief had a
   build script fetch it and proposed a shared directory convention for the code that runs
   Lean to find it. A build script runs for everyone who builds the crate, so it would look
   for Lean, and download it, even when every block has a committed result (item 4). Instead
   `inlean-codegen` finds or downloads the toolchain in one place, `src/toolchain.rs`, the
   first time a block has to run Lean, and keeps the answer for the rest of the compiler
   process. One mechanism, nothing to keep in agreement.

3. **A missing toolchain is not an error until a block needs Lean.** Lean is needed only for a
   block that has no committed result and is not cached. The error is raised then, at the
   block, and says how to install Lean. This is what makes item 4 possible.

4. **Add a committed expansion cache (the sqlx offline model). This is the most important
   addition.** As briefed, every crate that depends, even transitively, on a crate using `lean!`
   downloads 640 MB and unpacks 3.2 GB on first build, and cannot build offline, on docs.rs, in
   Nix or Bazel sandboxes, or on Windows. With the results of Lean stored in the repository and
   shipped in the package, only the author and CI need Lean; CI re-checks everything. The local
   cache already stores exactly the data needed (Lean's output per block), so this is a second
   lookup directory plus a write mode.

5. **A file form is first class, not an afterthought.** Nobody writes a non-trivial Lean proof
   without Lean's own editor support. `lean_file!("src/x.lean")` plus a `lean-toolchain` file
   gives the Lean language server on the file and has no lexical limits. The token form is for
   short ASCII definitions; the raw string form covers the rest inline.

6. **Exported signatures come from Lean types, not IR types.** In the IR `Bool` is `u8`, `Char`
   and `Int32` are `u32`. The driver reports the Lean-level type of every exported parameter
   and the wrapper converts (`bool`, `char`, `i32`). Exports taking a proof are rejected: a
   Rust caller cannot supply one, and dropping it would make a safe wrapper unsound. A type
   parameter becomes one of the Rust function (see Generic exports).

7. **The runtime exists from the first milestone.** "No runtime" for scalars buys nothing: the
   user already depends on the facade crate. Every Lean primitive, `lean_uint32_shift_left`
   included, is one Rust function with the C function's exact semantics, testable on its own.
   The expansion calls it instead of inlining arithmetic.

8. **`bv_decide` and `native_decide` are rejected by default, and need an opt-in.** Both add
   axioms that say "this compiled check returned true". That is correct under the brief's rule,
   but `bv_decide` is the main tactic for fixed-width integer proofs, the brief's core use case.
   The opt-in is `[package.metadata.inlean] trust-compiler = true` in the using crate's
   `Cargo.toml`, visible in review.

9. **Under rust-analyzer the macro never runs Lean.** Its macro server returns no source text
   and reports every token at line 1, column 1 (a protocol that fixes this exists but is off by
   default), and it re-expands on every keystroke. There the macro answers from the cache, by
   exact text for the file form and by token sequence for the token and string forms, and
   otherwise expands to nothing. A string's text cannot be found by text there: rebuilt from a
   literal at line 1, column 1, its first line is indented differently from the compiler's.
   `cargo check` on save reports the real result.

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
   │  elaborates the block as one non-module file               │
   │  stdout: Lean's messages as JSON lines, then one object:  │
   │    exports + Lean-level signatures, IR of everything they │
   │    reach, declarations that break the trust policy        │
   ▼                                                           ▼
policy check ─► IR (ir.rs) ─► Rust source (emit.rs) ─► TokenStream
                                   calls ::inlean::__rt (inlean-runtime)
```

Crates: `inlean` (facade: macros plus the runtime re-exported as `__rt`), `inlean-macros`,
`inlean-codegen` (plain library, so the translator is testable and usable from tools),
`inlean-runtime`. `lean` exports `inlean` again under that name, with a hidden pair of the same
macros whose expansions call `::lean::__rt`, so that a crate can depend on `lean` alone. No
third-party dependencies: the JSON reader and SHA-256 are in-tree, which keeps the macro's build
time and supply chain minimal. Beside them, `inlean-numeric` has the primitive types for
big-integer libraries, each library an optional dependency behind a feature (see Big-integer
libraries).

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
  the block that the crate binds to a Rust function, or that is an operation of a collection,
  is called through a shim (see Trusted functions and foreign types, and Collections).
- **Constants** (declarations without parameters) are functions for scalars and `OnceLock`
  cells for objects. Lean's own C backend now initializes closed terms lazily too
  (`lean_obj_once`), so lazy initialization is equivalent.
- **`IntN.ofNat <literal>`** is folded in safe Rust, because Lean leaves it as a run-time `Nat`
  conversion.
- **`arr[i.toNat]!`**, for an `i` of `UInt8` to `UInt64` or `USize`, reads the array at the
  integer (`array_get_at` and `array_get_borrowed_at` in `array.rs`) in a block that uses the
  object runtime. The `Nat` that Lean makes of `i` is not made when nothing but such reads uses
  it (`count_uses` and `does_without` in `emit.rs`). An index outside the array is a panic, as at
  a `Nat`. Lean also passes the default of the element's type, which the runtime does not return,
  since it panics: the default is not passed, and a constant that is nothing else is not loaded.
- **Float literals** make a block need the object runtime: `0.5` compiles to
  `Float.ofScientific 5 true 1`, which is Lean code over `Nat`.
- **Unsupported code** is reported once per exported function, at its name, with the first
  reason found on the way from it. A signature that cannot cross into Rust is reported instead
  of anything in the body.

### Objects

A block whose functions use only unboxed scalars is emitted as safe Rust, unless a structure that
carries a proof crosses (see Structures that carry a proof). Any other block is emitted whole in a
second form: every function is an `unsafe fn` over `rt::Obj`, with the
`inc`/`dec` instructions Lean's compiler placed, as its C emitter would write them.

A safe expansion is possible for most code, and was decided against on 2026-12-07. It would
start from Lean's base phase, which is stored for library code, has types and has no reference
counts; `Rc::get_mut` and `mem::replace` do what reset and reuse do, as long as a cell keeps its
Rust type. Of the 3,264 functions that the blocks in `tests/` and `benches/` reach, 93% have Rust
types throughout. Some Lean code never can: a result type that depends on a value, an
existential, a function generic in a monad, polymorphic recursion. So this form would stay, and
inlean would have two backends and its own reference counting to maintain.

`#![forbid(unsafe_code)]` in a user crate does not reject `unsafe` in a proc macro's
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
  the thread ends. A block can be freed on another thread than the one that made it, when an
  `inlean::Nat` or `inlean::Int` is sent there and dropped. It then joins the freeing thread's
  list. That is sound because every block is an allocation of its own from the system
  allocator, which any thread may give back, and a list is only ever touched by its own
  thread. A thread that only frees what others made registers the guard too, on its first
  free (`guard_pool`), so its list goes back to the system when it ends.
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
  skips the walk over child objects, since it has none. `Nat::limbs` and
  `Int::magnitude` lend the limbs of a number as a slice (`Limbs`, which derefs to `[u64]`),
  with nothing copied or allocated, and `Nat::from_limbs_iter` and `Int::from_parts` make a
  number from limbs and a sign, so another library's integer converts in both directions
  without decimal digits.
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
  opaque type (see Opaque types), or of a type parameter (see Generic exports). The tag is
  254, the one Lean uses for objects foreign to its runtime. The header is followed by a
  pointer to a class, which knows how to free the object
  and drop the value, and then the value; the header's `other` byte gives the class's
  offset, so freeing finds it without knowing the type. It is the generic held object of
  strings and arrays with the class added, allocated like any other object. A type aligned to
  more than 8 bytes, such as one holding a `u128`, does not fit the pool's blocks and gets a
  block of its own from the system allocator.
- **Lent objects** stand for an external value without holding it: the header is followed by
  the address of a value that belongs to the caller of an exported function, who lends it for
  the call (`Lent` in `object.rs`, made by `lend_external`). The tag is 253, which Lean's
  runtime uses for `IO.Ref` and `ST.Ref`; inlean's runtime has no primitive that makes a
  reference cell, so no block's code has one. Lean's code
  treats a lent object as any external value: it shares it and gives it up. The two places
  that read an external value look at the tag first: `external` follows the address, and the
  codec never takes the value out of a lent object, since the value is not the object's to
  give. Freeing a lent object frees the object only; the value stays with its owner.
- A debug build counts live objects per thread (`live_objects()`), so tests can assert that a
  call leaves nothing behind. The count is per thread: an object made on one thread and freed
  on another stays counted on the first and is subtracted on the second.

### The boundary

The types in an export's signature are what "seamless" means in practice.

| Lean | Rust parameter | Rust result |
| --- | --- | --- |
| `UIntN`, `IntN`, `USize`, `ISize`, `Bool`, `Char`, `Float`, `Float32` | `uN`, `iN`, `usize`, `isize`, `bool`, `char`, `f64`, `f32` | same |
| `Nat`, `Int` | `impl Into<Nat>`, `impl Into<Int>`: a machine integer, the type, or a reference to it | `inlean::Nat`, `inlean::Int` |
| `BitVec w`, w = 8, 16, 32, 64, 128 | `u8`, `u16`, `u32`, `u64`, `u128` | same |
| `BitVec w`, w any other multiple of 64 | `[u64; w/64]`, least significant limb first | same |
| `Unit` | `()` | same |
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
| a structure or inductive type of the block that the crate names in `Cargo.toml` (a foreign type) | `impl Pass<T>`, `T` the named Rust type | `T` |
| `Inlean.Vec α`, `Inlean.VecDeque α`, `Inlean.HashMap κ α`, `Inlean.HashSet κ` | `impl Pass<Vec<T>>`, `impl Pass<VecDeque<T>>`, `impl Pass<HashMap<K, V>>`, `impl Pass<HashSet<K>>` | `Vec<T>`, `VecDeque<T>`, `HashMap<K, V>`, `HashSet<K>` |
| the same, instantiated `as Arc` | `impl Pass<Arc<Vec<T>>>` and so on | `Arc<Vec<T>>` and so on |
| a type parameter of the function | `T`, the caller's type | `T` |

Lean rejects borrow annotations (`@&`) on exported functions, so an export always takes
ownership of its arguments.

A parameter follows one rule. A scalar, a `BitVec` word and `()` are the Rust type itself,
since they are copied either way. `Nat` and `Int` are `impl Into<Nat>` and `impl Into<Int>`,
since a caller has a machine integer more often than the type. A type parameter is the caller's
type itself (see Generic exports). Every other type is `impl Pass<T>`, where `T` is the type of
the result column. Nested types use that form (`Array (Option String)` is
`Vec<Option<String>>`). `Except String Unit` is `Result<(), String>`: Lean names the error type
of `Except` first and Rust names it last; the generated signature follows Rust.

`inlean::Pass<T>` is public. It is implemented for `T`, which moves into Lean, and for `&T`,
which is copied, or lent where the codec can lend (see below). It is also implemented for
`Box<T>`, `&Box<T>`, `&Rc<T>`, `&Arc<T>` and `Cow<'_, T>`; for `&str` and `Cow<'_, str>` when
`T` is `String`; and for `&[E]`, `&[E; N]`, `[E; N]` and `Cow<'_, [E]>` when `T` is `Vec<E>`. A
call written against a borrowed signature, such as `f(&words)`, `f(&[a, b])`, `f("text")` or
`f(&job)`, therefore compiles, and passing the value is how a caller moves it. The forms apply
to the argument as a whole: inside a `Vec`, a tuple or an `Option` the elements are the owned
type, so an array of `&str` is not a `Vec<String>`.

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

A fourth, `lent(&Rust) -> Value<Self>`, is `unsafe` and hidden: the Lean value of a value that
the caller of an exported function passed by reference. By default it is `to_lean`. The codec
of a held type, `Opaque<T>`, makes a lent object instead (see Objects), so nothing is copied
when the call starts. `Opaque::from_lean` takes the value out only when the object is
exclusive and not lent; from a lent object it clones. So a clone is made exactly where Lean
needs a value of its own: where an operation takes the value without `@&` (`insert`, `push`,
a trusted function), and where the lent value comes back out in the result. Code that only
reads it, through `@&`, reads the caller's value. The caller's value is never changed or moved
out of. `Opaque::update`, hidden as well, is `into_lean` of a change made to what `from_lean`
gives, and keeps the object where `from_lean` would take the value out (see Trusted functions and
foreign types, *The shim*).

`Value<C>` is a Lean value together with its type and the one reference its holder owns. Dropping it
releases the reference. That is what makes the conversions safe functions. A wrapper makes two
unsafe claims. One is `Value::from_raw`, where it states what the Lean function returned; a wrapper
whose block uses only scalars makes its result with the safe `Value::from_scalar` instead, unless a
type that carries a proof crosses (see Structures that carry a proof). The other is `Pass::lend`,
also hidden, through which a parameter of a type Lean holds unconverted becomes a `Value`:
`into_lean` for a value given up, and `Codec::lent` for a reference (`&T`, `&Box<T>`, `&Rc<T>`,
`&Arc<T>`). The wrapper calls it in an `unsafe` block, which claims that every reference Lean takes
to the value is given up before the argument's borrow ends. The claim holds because the argument's
borrow lasts at least until the wrapper returns, and the wrapper converts what Lean returned before
it returns, so a lent value in the result comes out as a clone; and Lean keeps nothing from one call
to the next but constants, which are closed terms and cannot contain an argument. A panic that
unwinds through the generated code leaks the objects in its frames, lent ones included, and a leaked
object is never read again. The block is written only for a parameter whose codec is
`codec::Opaque`, the one that lends. Every other `impl Pass<T>` parameter goes through the safe
`Pass::pass`, which converts, so a wrapper over numbers, strings and the block's own structures
makes no such claim. A conversion of a primitive type of the crate may panic; at the call of an
export it leaves no Lean object behind, since what was made so far is held by `Value`s or a guard
and released as the panic unwinds.

What is copied and what is moved:

- A `String`, `Vec<u8>` or `Vec<f64>` given by value becomes the Lean object without a copy,
  because the runtime keeps exactly that Rust value inside the object (see Objects). This
  holds at any depth: inside a `Vec`, an `Option`, a pair, a `Result`, a struct or an enum. A
  value given by reference is copied, a `&str` or a slice included.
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
  block, from and to an array of entries, built from Lean's own `ofArray` and `toArray`. The
  Rust side converts through them. Keys must be `Eq + Hash` in Rust. Generated types derive
  both unless they hold a float, a map, a collection of `import Inlean` or a type the crate
  names in `Cargo.toml`; a key type that cannot be hashed is rejected with a message that says
  so, and so is a key type that is or holds a type the crate names in `Cargo.toml`, which may
  not be `Eq + Hash`.
- A type that Lean passes as a scalar crosses as that scalar, with no box: an enumeration (an
  inductive type whose constructors have no fields), a structure that Lean represents as its
  one field when that field is a scalar, and a primitive type of the crate whose Lean type is
  one of these or a scalar. As an element of an array, or a field of a polymorphic type, it
  is boxed, as Lean boxes it.
- `Nat` and `Int` are the Lean object itself, with one rule that makes `inlean::Nat` and
  `inlean::Int` `Send` and `Sync`: the object a Rust `Nat` or `Int` holds is never one that
  something else counts. It is a number in the pointer bits, an object whose one reference is
  the `Nat`'s, or a persistent object, which is never counted or freed and which nothing
  writes. Lean counts references without synchronization, and under this rule no count that a
  Rust `Nat` can reach is ever written by two threads. `nat::unshared` gives an equal number
  that shares no count: the object itself when it is a scalar or persistent, otherwise a copy
  of its sign and limbs. `nat::owned` takes over a reference that Lean gives up: the object
  itself when it is also exclusive, otherwise a copy, and the reference is released. So:
  - `from_lean` is `Nat::owning`, through `nat::owned`. A number Lean returns and still holds,
    as in `(n, n)` or a part of a constant that is not persistent yet, is copied; one Lean
    gives up the only reference to is taken.
  - `into_lean` gives the object to Lean, and the Rust `Nat` is gone.
  - `to_lean` of a `&Nat`, which is how an exported function takes a reference, converts a
    clone, so a number too large for the pointer bits is copied.
  - `Clone` is `nat::unshared`, so it copies such a number. `Drop` releases the reference: it
    frees an exclusive object and does nothing to a persistent one.
  - `Codec::lend`, for a trusted function that takes the number with `@&`, wraps Lean's own
    object in a `Nat` that is never dropped (`ManuallyDrop`), and lends a `&Nat` to it for the
    call. Through a `&Nat` nothing writes a count: `clone` copies.

  A number that fits the pointer bits costs nothing extra. A larger one costs a copy where Lean
  would share it.
- A value of an opaque type is not converted at all: the object holds the Rust value itself,
  which moves in and moves back out (see Opaque types). So is a value of a foreign type and a
  collection of `import Inlean` (see Collections). Given by reference, as `&T`, `&Box<T>`,
  `&Rc<T>` or `&Arc<T>`, such a value is lent for the call. Only the argument as a whole is
  lent: a `&Vec<Url>` for an `Array Url` is converted, and each element is cloned.

### Cost of a crossing

`benches/crossing` (`cargo run --release -p inlean-bench`) times a Lean function that returns
its argument, so one call is one crossing in and one crossing out, dropping the result
included. Apple M1 Pro, rustc 1.100 nightly, release build, median nanoseconds per call.
"Before" is commit c01499e, before parameters took `impl Pass<T>` and values moved at any
depth. "Now", the tables after it and those of *Functions as arguments* are of 2026-12-31, the
median of three runs.

| Value | Before | Now |
| --- | --- | --- |
| `UInt64` | 0.4 | 0.4 |
| a crate's own type over a structure of one `UInt64` | 14.4 | 0.4 |
| `String`, 64 bytes, by value | 36.5 | 15.8 |
| `String`, 64 bytes, as `&str` | 53.1 | 32.8 |
| `Array String`, 16 strings of 32 bytes, as `&[String]` | 1615 | 621 |
| the same, as a `Vec<String>` by value | not possible | 388 |
| a structure of two `String`s and a `UInt32`, by reference | 209 | 77 |
| the same, by value | not possible | 39 |
| `Option String`, 64 bytes, by value | 75 | 22 |
| `ByteArray`, 1024 bytes, by value | 52 | 35 |
| `ByteArray`, 1024 bytes, as `&[u8]` | 76 | 53 |
| `BitVec 256` as `[u64; 4]`, above 2^200 | 13 | 13 |
| a crate's own string type (`Arc<str>`, 64 bytes) | 117 | 63 |
| `Nat`, 2^100, by reference | 4.2 | 7.2 |
| `List Nat`, 64 small numbers | 982 | 605 |
| `Std.HashMap String Nat`, 16 entries | 3900 | 2140 |
| an opaque type holding a `String`, 64 bytes, by value | not possible | 13 |
| the same, by reference | not possible | 37 |
| an opaque `Rc<String>`, by value | not possible | 2.7 |
| an opaque `[u8; 1024]`, by value | not possible | 127 |

Three costs did not change, for reasons outside the conversions:

- A wide integer costs one small object each way, because Lean keeps a `BitVec` as a `Nat`.
- A list costs one object per element, because that is what a Lean list is.
- A map or set goes through an array of pairs and Lean's own constructors, because the place
  of an entry depends on Lean's hash of its key.

An opaque value costs one object each way and no conversion. What the object holds is the value
itself, so a large value kept inline is copied into the object and out again: 1024 bytes cost
127 ns where an `Rc` of the same data costs 3 ns. A large opaque value belongs behind a pointer.

The same benchmark times calls from Lean into trusted functions: a `Nat.fold` of 10,000 steps
inside one exported call, median nanoseconds per step.

| Step | |
| --- | --- |
| the loop alone | 1.6 |
| a trusted function over `UInt64` | 1.6 |
| the same function, translated from Lean | 1.6 |
| `mulDiv` over `BitVec 64`, trusted, in a `u128` | 78 |
| the same, its model over `Nat`, translated from Lean | 142 |
| the size of a `String` of 64 bytes, lent with `@&` | 1.6 |
| the same, owned | 27 |
| the size of a `String` of 4 KiB, lent | 1.6 |
| the same, owned | 84 |
| the low bits of a `Nat`, 2^100, lent | 1.9 |
| the same, owned | 10.3 |
| `incr` of a foreign counter held as a `u64` | 2.0 |
| the same on a Lean structure over `Nat` | 1.6 |
| an update of a foreign `Vec<u64>` of 16 elements | 2.1 |
| the same, of 65,536 elements | 2.1 |

A call of a trusted function over scalars costs nothing that can be measured: the function
between Lean's code and the Rust function is inlined. It wins where Rust has the better
representation: `mulDiv` multiplies in a `u128` where its model goes through `Nat`; 47 ns of
both rows is an addition on the `BitVec 64` around the call, which Lean keeps as a `Nat`. Where
Lean's own representation is as good it does not: the counter is an object of its own, whose
value each step reads and writes, and a small `Nat` is a number in the pointer bits. A
lent string costs the same at any length. An owned one is copied here, because the loop still
holds it; one that Lean holds the only reference to is moved. A foreign value that a function
takes and returns stays unique and in its object, so the function changes it in place: an update
costs the same at 16 and at 65,536 elements. A foreign value crossing an export costs what an
opaque value costs, 2 ns for the counter.

The collections of `import Inlean` are measured next to Lean's own, which are converted at the
boundary. First a round trip where the result is passed back in as the next argument, so that
nothing is made or freed between calls; median nanoseconds.

| Value | Rust's collection | Lean's own, converted |
| --- | --- | --- |
| `HashMap<String, u64>`, 16 entries | 12 | 2,000 |
| the same, 4,096 entries | 12 | 538,000 |
| `Vec<String>`, 16 strings of 32 bytes | 12 | 170 |
| the same, 4,096 strings | 12 | 45,400 |
| `Vec<u64>`, 4,096 numbers | 6 | 29,400 |

A collection of the library crosses in about 12 ns at any size: the object that holds it is
made and freed, and nothing in it is touched. A collection passed by reference is lent, which
costs the same; the numbers for that are further down.

Then the work inside Lean, per step of a loop in one exported call:

| Step | Rust's collection | Lean's own |
| --- | --- | --- |
| `push`, then a sum by `v[i]`, over `UInt64` | 5.7 | 11 |
| a lookup with `getD`, string keys, 1,024 entries | 27 | 20 |
| the same, integer keys | 14 | 9.1 |
| an insertion into an empty map, string keys | 108 | 100 |
| the same, integer keys | 54 | 67 |
| an insertion into an empty set of integers | 55 | 65 |
| a membership test in a set of integers | 15 | 5.5 |
| a queue: pop at the front, push at the back | 11 | 21 |
| a read of a 32-byte string from a `Vec` | 42 | 2.5 |
| a count: `getD`, then `insert`, string keys | 79 | 53 |
| a listing of a map and a sum over it, per entry | 55 | 3.3 |

The queue on Lean's side is an array with an index of its front, which is what Lean code
without a deque does. Inside Lean the Rust collection is ahead where a push or a pop is most of
the work, and in insertions of integers. A lookup costs 5 to 9 ns more than in Lean's own map or
set. The last three rows are where it loses most, and each is a consequence
of holding Rust values:

- A read hands out a Rust value, so a string is copied, where Lean's array shares the one it
  has.
- `insert` takes its key, as Rust's does. A key that Lean still holds, here in the array of
  keys, is copied for it, also when the key is in the map already.
- `toArray` builds a Lean array of pairs, an object for each entry and for each part of it, and
  clones the map first when the map is used afterwards; at a map's last use it costs 37.
  `values` costs 10. A fold by callback makes no listing but converts each entry for its call,
  and costs 62 (see *Functions as arguments*).

A map that a function takes and returns is changed in place: a count costs 66 ns in a map of 16
entries and 70 in one of 65,536. When the code keeps the old map, each step clones it, 553 ns
at 16 entries against 191 for Lean's map, which copies its table and shares its keys, and 1.86
ms at 65,536.

With a reference lent, a call that only reads costs what the reading costs, at any size; median
nanoseconds per call:

| Call | Lent | By value | Lean's own, by reference |
| --- | --- | --- | --- |
| one `getD` in a `HashMap<String, u64>` of 16 entries | 60 | 259 | 1,670 |
| the same, 4,096 entries | 59 | 45,700 | 455,000 |
| `size` of a `Vec<String>` of 4,096 strings | 8.1 | 49,100 | 142,000 |
| a sum by index over a `Vec<u64>` of 4,096, per element | 2.1 | 2.1 | 11.2 |
| a trusted function reading an opaque `String` holder | 7 | 18 | |

By value, the call here ends with Lean freeing the collection it was given, which is what the
middle column measures; a collection that is passed back does not pay it. Lean's own collection
is converted from the reference, entry by entry. A function that changes a lent map clones it
once, 0.6 µs at 16 entries and 115 µs at 4,096, where the same change to a map passed by value
and passed back costs 53 ns. A function that returns a lent value clones it on the way out.

Held `as Arc`, a collection saves the copy where something is shared. On a map neither a read nor
a change costs more. A change goes through `Arc::make_mut`, which shows where the change itself
is small: a `push`, then a sum by `v[i]`, costs 9.5 ns per step against 5.9. Median nanoseconds,
the plain collection first:

| | Held as itself | Held `as Arc` |
| --- | --- | --- |
| a lookup, an insertion, a count in place, per step | 27, 109, 66 | 28, 110, 66 |
| a function that returns its argument, a map of 4,096 entries by reference | 115,000 | 11 |
| a read of a row of 1,024 numbers out of a `Vec (Vec UInt64)` | 180 | 12 |
| `(m, m.insert k v)` over a map of 4,096 entries by reference | 227,000 | 114,000 |
| the old map kept while it is changed, 65,536 entries | 1,820,000 | 1,820,000 |

A lent map that comes back out is cloned when it is held as itself and is a pointer when it
is held in an `Arc`. The pair copies the map twice as itself, once for the insertion and
once to return it, and once in an `Arc`. The last row is what an `Arc` cannot help: a change
to a map that something else still holds copies the map either way, and only sharing inside
the map would avoid that.

`Nat` and `Int` hold a number of their own, so that they are `Send` and `Sync`. A number in the
pointer bits costs nothing for it. One beyond them is copied where it could be shared; median
nanoseconds, with the number shared, as measured before the change of 2026-12-05, and now:

| | Shared | Now |
| --- | --- | --- |
| `Nat` 42, by reference | 1.6 | 1.6 |
| `List Nat`, 64 small numbers | 660 | 605 |
| `Nat` 2^100, by reference | 4.0 | 7.2 |
| `Nat` 2^100, `clone` and drop in Rust | 4.3 | 7.4 |
| `Nat` 2^4000 (63 limbs), `clone` and drop in Rust | 4.0 | 47 |
| a trusted function that takes a `Nat` of 2^100 that Lean still holds | 10 | 10 |
| a membership test in a `HashSet<Nat>`, small numbers | 91 | 13 |
| the same, numbers of two limbs | 190 | 17 |

The copy grows with the number: 2^4000 by reference costs 47 ns. The hash is that of the limbs,
where before it was that of a decimal string. In a collection of the library a small `Nat`
costs more than a `UInt64`, 6.5 ns against 5.7 for a push and a sum, and 26 against 14 for a
lookup by key, and one of two limbs what Lean's arithmetic on a big number costs, 44 ns for the
push and sum.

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
`Debug` and `PartialEq` only: nothing is known about the type, so `Eq` and `Hash` are
not assumed.

The functions are `to_lean(&Rust) -> Lean` for a value that stays with the caller,
`from_lean(Lean) -> Rust`, and `into_lean(Rust) -> Lean` for a value that is given up. The last
is optional: by default it calls `to_lean`, and a crate implements it when the value owns
something that can move, such as a buffer. Either way the `Lean` value is the conversion's own
and moves into Lean through `C::into_lean`, so it is not copied a second time.

The trait's documentation states the contract, which nothing checks: the two conversions undo each
other. `to_lean` and `into_lean` return for every Rust value, and a Rust value that goes to Lean and
comes back is the same value: a function written in Lean is proved for every value of its Lean
types, and that is only worth something if every Rust value is one of them. A Lean value that goes
to Rust and comes back is the same value too. `from_lean` may stop with a panic at a Lean value that
the Rust type has no value for, and never returns another in its place. This direction matters where
a value leaves Lean and comes back within one computation, as an element of a collection of
`import Inlean` does (see Collections). A panic there ends the computation without a result, so no
theorem about its result is false. For the same reason a value of the Rust type stays what it is
while Rust holds it: a clone of it is the same value, and it does not change through a shared
reference.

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
other, with a panic where that fails. For the types of big-integer libraries the markers are in
`inlean-numeric` (see Big-integer libraries).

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

### Big-integer libraries

`inlean-numeric` has the primitive types for the integers of other crates: `BigUint` and
`BigInt` of `num-bigint` for `Nat` and `Int`, and `Uint<BITS, LIMBS>` of `ruint` for
`BitVec BITS`. Each is a marker that implements `Primitive`, and a crate names it under
`[package.metadata.inlean.types]`, as in `"Nat" = "::inlean_numeric::num_bigint_04::BigUint"`.
The guide's [Big-integer libraries](docs/guide/numeric.md) shows the use.

- **A crate of its own, not features of `inlean`.** The core keeps no external dependencies,
  and a library's major version never becomes part of `inlean`'s public API. The crate is in
  this repository. The cost: a crate other than `inlean` cannot implement
  `From<BigUint> for inlean::Nat` (the orphan rule), so the choice is the crate-wide one of the
  `types` table. With `"Nat"` named, a parameter takes the library's type or a reference to
  it, not a machine integer such as `5u32`.
- **One feature for each library and major version.** A feature is named for both
  (`num-bigint-04`, `num-bigint-05`, `ruint-1`) and adds one module (`num_bigint_04`,
  `num_bigint_05`, `ruint_1`), which exports the library it was built with. `inlean-numeric`
  is released with `inlean` at the same version, so it cannot change its major version when a
  library does: a new major version of a library is a new feature beside the old one.
- **A marker is named after the Rust type the user gets**: `num_bigint_04::BigUint` gives a
  `num_bigint::BigUint`, and `ruint_1::U256` a `ruint::aliases::U256`.
- **Converted at each crossing.** A value crosses with a copy of its limbs: `Nat::limbs` and
  `Int::magnitude` lend inlean's, and `Nat::from_limbs_iter` and `Int::from_parts` take the
  library's. A number of up to 512 bits allocates nothing but the result; a larger one also uses
  one temporary buffer. `num-bigint` takes only 32-bit digits and copies them into its own, so a
  `BigUint` above 128 bits is made from a buffer of such digits, on the stack up to 512 bits and
  on the heap above. `Nat::from_limbs_iter` gathers up to 512 bits on the stack, and a larger
  number in a heap buffer, before it allocates the object. Inside Lean a number is still
  inlean's own object, and its arithmetic is still inlean's in-tree code (see Open decisions,
  item 1): a library named here is never what Lean computes with.
- **Exact.** `Primitive` asks for conversions that undo each other. Every `BigUint` is a `Nat`
  and the reverse, and every `BigInt` an `Int` and the reverse, so nothing can fail in either
  direction. `Uint<BITS, LIMBS>` is checked to have `BITS == 64 * LIMBS`; any other `Uint` has
  bit patterns that are not values, and could not stand for a `BitVec`. The check is a constant
  assertion evaluated when the conversions are instantiated, so a wrong width fails `cargo
  build` and `cargo test` but not `cargo check` or rust-analyzer; it concerns only an alias a
  crate defines for another width, since the aliases of `ruint_1` are all exact. `BitVec 64` and
  `BitVec 128`, which inlean gives as `u64` and `u128`, have the markers `U64` and `U128`.
  `alloy-primitives` re-exports the types of `ruint`, so its `U256` is covered where it is built
  with `ruint` 1. The crate is `#![forbid(unsafe_code)]`.
- **Not included.** `crypto-bigint`: its guarantees of constant time and of zeroized memory
  would end at the boundary. Other libraries, such as `malachite`, `rug` and `dashu`, can be
  added as features on demand.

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
comes back as the same value, with no clone. A value passed by reference is lent: Lean gets a
lent object that points at the caller's value (see Objects and the boundary), reads it there,
and clones it only where an operation takes it or it comes back out. The cost is one small
object each way. A value that Lean holds in two places comes out as one moved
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

### Generic exports

An exported function with type parameters becomes a generic Rust function:
`def pick {α : Type} (a b : α) (first : Bool) : α` is
`pub fn pick<T0: Clone>(a: T0, b: T0, first: bool) -> T0`. Lean compiles the function once, for
every type, and one wrapper serves every Rust type.

**The signature.** Type parameter number `i` is `T{i}`, as in a generated type, and the function's
documentation says which Lean parameter it is. It is not a parameter of the Rust function. Lean's
code has an erased parameter for it, which the wrapper fills with what Lean passes, `box(0)`. A
parameter whose type is exactly a type parameter is `T{i}` by value. `impl Pass<T0>` would not
do: `&X` is a `Pass<X>` and a `Pass<&X>`, so rustc could not infer `T0` from `pick(&x, &y, true)`.
By value, `T0` is `&X` there, and nothing is cloned. Any other type that mentions a type parameter
follows the rules above with `T{i}` in it, and there the inference works, since the argument's own
form says where the `T{i}` is.

**Representation.** The codec is `codec::Carried<T>`. It holds the value in the external object
that `codec::Opaque<T>` uses: `into_lean` moves the value in, `to_lean` clones it, and `from_lean`
takes it out of an exclusive object and clones it otherwise. It never lends. `map_default` in
`boundary.rs` picks it by the signature a type is part of (`Signature`): in that of a bound
declaration, where Lean calls Rust, a type parameter is still `Generic<'a, N>`, the Lean object
(see Functions as arguments). A bound declaration that a generic export calls gets the caller's
value as such an object, and cannot look inside.

**Why it is sound.** Lean's code for the function does not know the type, so it can only pass a
value on, share it and give it up, as with an opaque type. A theorem about the function
quantifies over every type, so it holds for the one the caller chooses. Nothing is added to what
is trusted.

**Requirements.** The type is `Clone`, because Lean may hold one value in several places and each
comes out as a Rust value of its own. It need not be `'static`, `Send` or `Sync`. A value of the
caller's type enters only through an argument and leaves only through the result. What Lean keeps
from one call to the next is constants, and a constant is a closed term, which cannot hold an
argument. So every value is returned, dropped during the call, or, when a panic unwinds, leaked
and never touched again.

`codec::Opaque<T>` does ask for `'static`, and has to. A crate names an opaque type by a path, and
a path can name a type whose lifetime parameter is left out. A trusted function could then return
such a value borrowed from a Lean object, and Lean could keep it in a constant forever. A type
parameter has no such way in: a trusted function sees it as `Generic<'a, N>` and cannot make one.

**Errors.** A type parameter that neither a parameter's type nor the result mentions is rejected,
because a Rust caller could not choose it; one that only the result mentions is fine. A class
instance, a function, a `Std.HashMap` or a `Std.HashSet` over a type parameter is rejected with a
message that says what a generic export can carry (`cannot_cross` in `boundary.rs`). A collection
of `import Inlean` over one is rejected by `held_problem`, since the block instantiates it at
concrete types. A type that is not `Clone` is rustc's error, at the call.

### Structures that carry a proof

A structure of the block with a proof as a field is generated as a struct with private fields:
`structure Sorted where items : Array UInt32; sorted : items.toList.Pairwise (· ≤ ·)` is `pub struct
Sorted { items: Vec<u32> }`, with `items(&self) -> &Vec<u32>` and `into_parts(self) -> Vec<u32>`. In
the code such a type is called sealed. A checked constructor is an export the user writes, one that
returns `Option Sorted` or a `Sorted` it proves; none is generated.

**The definition.** It has the fields, names and derives of any other generated struct. Proofs have
no Rust counterpart, and the type's documentation gives each with its proposition. A method returns
by value what an export takes by value, and a reference otherwise. A field whose method would hide
`clone`, `clone_from`, `eq`, `ne`, `fmt`, `hash` or `into_parts` is rejected. A struct with no
stored field has one private field of type `()`: without it, `Witness {}` would be a value.

**Why a module.** The macro expands inside the user's module, and a private field is visible in the
module that defines it. So the sealed types of a block, with their methods and codecs, are in a
private module of their own beside the block's hidden module, `{module_name}_sealed`, and are
exported again by name. It starts with `use super::*;`, through which it sees the other generated
types.

**Why it is sound.** A theorem about a function that takes a `Sorted` uses the proof in the value. A
value of the Rust type exists only if a conversion from Lean made it or it is a clone of one: no
other code can name the fields, and there is no `&mut` to them. The conversions are those of any
structure over its stored fields and test nothing. What Lean proved of the value still holds when it
comes back, and nothing is added to what is trusted, if two things are true: it comes back as the
same Lean value of the same Lean type, and it does not change while Rust holds it. The next two
rules see to that.

**What a sealed type may hold.** A proof is about one Lean value, not about every value that Rust
holds to be equal to it, and it outlives the call that made it. inlean knows that a value stays what
it was only of the Rust types it chose itself: a shared reference to one changes nothing, a clone is
a copy, and all conversions but one give back the same Lean value after Lean → Rust → Lean. The
collections of `import Inlean` are among them, since they cross as they are. Three kinds of type are
rejected at any depth, by `unstable` in `boundary.rs`, which looks in the fields of a sealed type
and in what those hold, with type arguments filled in:

- `Std.HashMap` and `Std.HashSet`, which are rebuilt on each crossing from their entries, in the
  order Rust lists them. Two maps with the same entries can be different Lean values, whose `toList`
  differ.
- A type under `[package.metadata.inlean.types]`. Nothing checks that its conversions keep their
  contract, or that such a value stays as it was while Rust holds it.
- An opaque or a foreign type. The generator sees the path of the Rust type and not the type, which
  may change through a shared reference, share state with a clone the caller keeps, or have a
  `Clone` that is not a copy. The contract of a trusted function does not cover that: a function
  that reads a counter is honest, and it is the caller who counts.

The rule also covers the elements of a collection of `import Inlean`. The collection crosses as it
is, but it lends its elements to Rust, and each read in Lean converts one.

**One Rust type, one Lean type.** A sealed type takes no type parameters, so its Rust type stands
for one Lean type, with the instances its definition fixes. With a parameter it would not: `Array
Nat` and `List Nat` are both `Vec<Nat>`, and in a generic export or a trusted function a type
parameter is whatever Rust type the caller has. A value of `structure Is (α : Type) where a : α; h :
α = Array Nat` made at one of them could be passed where Lean has another, and `cast` along `h`
would read an object of one kind as another. The codec has no codec parameters for the same reason,
so no codec or `Primitive` that gives back another value than it was given can stand for a field's.
A plain generic type of the block, or a generic export, can be used at a sealed type: it holds the
value as it is.

**Why the block is over objects.** The hidden functions of a block over numbers are safe Rust, which
is right when any number is an argument they are defined for. One that takes a sealed value
represented as a number relies on the proof. So a block in which a sealed type crosses is always
emitted in the other form: its functions, and those that stand before trusted functions, are `unsafe
fn`, and the claim that the arguments are values Lean made is the wrapper's.

**Numbers.** `Value::from_scalar` is a safe function that makes a value from any scalar. So `Codec`
has a hidden constant, `ANY_SCALAR`: whether every scalar of `Repr` is a value of the type. It is
`true` by default and `false` in the codec of a sealed type, and `from_scalar` asserts it at compile
time. A codec with the representation of another takes that one's constant: `Via`, `Boxed`, and a
generated one for a structure represented as a field that carries a proof or is a type parameter.
Inside these codecs the conversion is an `unsafe` cast, whose claim is that the structure is its
field.

**In an enum.** The variants of a Rust enum are as public as the enum, so a proof in a constructor
of an inductive type is rejected. The message says to move the fields and the proof to a structure,
which the constructor then holds.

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

The opaque types of the block include Lean's idiom for a type known to have a value,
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
bound declaration that takes a function it cannot convert fails (see *Functions as
arguments* below). A table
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

A function that takes a value of a held type (codec `Opaque<T>`) and returns one of the same type,
as `Vec.set` and `Counter.incr` do, usually returns the value it took, changed. The shim calls it
through `Opaque::update`, with the first argument of the result's type that Lean gives up. Where
nothing else refers to the object and it is not a lent one, the value moves out of the object for
the call and what the function returns moves in, so no object is freed or made. Otherwise the
function gets a clone and its result a new object, as through `from_lean` and `into_lean`.

A shim is `#[inline]`: the code that calls it is in another module, which rustc may compile apart
from it.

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

**What may come back into Lean.** What a trusted function returns becomes a Lean value in the middle
of a computation, and Lean's code takes it for the value the declaration has at these arguments. So
do the arguments that a trusted function gives to a Lean function it takes. A conversion there has
to give the Lean value that the model gives. For a `Std.HashMap` or a `Std.HashSet` it may give
another: the value is rebuilt from its entries, in the order Rust's map lists them (see
Collections). Even a function that returns its argument, as its model does, would break a theorem
about it. So `shim` rejects a result that is or holds one, and `callback` an argument of a Lean
function, with the search that finds one in an element (`rebuilt` in `boundary.rs`). Accepted are a
parameter of a bound declaration, lent or not, and the result of a Lean function: these go to Rust
only. A parameter or the result of an export crosses once, and an argument is whatever Lean value it
then is. A type that the declaration is generic in is the Lean object, unconverted, so it can stand
for a map.

What to do instead is to return the entries as an array and build the map in Lean. The function
still has to return the array its model gives, so it fixes the order, as by sorting. The message says
so.

**A map or a set of the library, returned by a crate's function.** An `Inlean.HashMap` comes back
into Lean unconverted, so nothing is rebuilt, and the generator accepts one as a result and as an
argument of a Lean function. What the crate is trusted for is the model, and the model has a `shape`,
which stands for all that the order of a listing depends on: the hash keys, the capacity and the
history (see Collections). So the claim holds of a function that returns a map or a set it was given,
changed by the operations its model names, in the model's order. A map made in Rust has hash keys of
its own, which are never those of `Shape.initial`, and one whose capacity was changed by anything
else has a history that the model does not: `reserve`, `shrink_to_fit`, `extend`, which reserves
first, or an `entry` or a `get_mut` in place of an `insert`, which makes room before it looks for the
key. For a new map the declaration takes an empty one, and Lean passes `{}`, which is the only way to
the hash keys of the process. A theorem about `content` does not depend on any of this; one about a
listing does. Rejecting such results would also reject the functions that keep to the rule, and the
generator cannot tell them apart. So this is the crate's claim, like any other about a trusted
function. `tests/foreign/tests/tables.rs` tests two such functions against their models, in what the
maps hold and in their listings.

**`Sync`.** Lean extracts a closed term, an expression with no free variables such as
`Counter.zero.incr`, into a constant that is computed once and then read by every thread (see
Objects). A bound declaration can be called in such a term, so what it returns can be in a value
that several threads read at once, through `&T` in a lend or a clone. The shim therefore calls
`codec::returned_by_a_trusted_function::<T>()` for every opaque or foreign Rust type that its
result type can hold (`held_types`). The function requires `T: codec::KeptByLeanForAllThreads`,
a trait every `Sync` type implements. Both exist for their names: rustc reports the type that is
not `Sync` and then says that the type has to implement the trait, by a bound of the function,
which is how the reason reaches the user. A value that only arrives through an export's argument
is never part of a constant, so a type that is not returned by a bound declaration needs no
`Sync`. A value that a bound declaration's Rust function gives to a Lean function it takes can
be part of one too: the Lean function can return it. So the shim also calls
`codec::given_to_a_lean_function::<T>()`, with the same bound, for every opaque or foreign Rust
type that the argument types of such a function can hold, and rustc names that function in its
notes. `inlean::Nat` and `inlean::Int` are `Sync` (see the boundary), so a returned foreign type
may hold them.

**Panics.** A trusted function that panics unwinds through the shim and the generated code as
any Rust panic does. The generated code holds Lean objects as raw pointers with no destructor,
so the objects alive in the frames the panic passes are leaked: never freed, never freed twice,
and never left half-updated, since the runtime changes no object while Rust code runs but the one
that `Opaque::update` took the value out of. Nothing else refers to that one, and it is freed as
the panic unwinds; the value was the function's, which drops it. A `catch_unwind` around the export
leaves the program usable.

**Lean's own evaluation.** A bound declaration has no native symbol in Lean's process, so
`#eval` and `native_decide` over code that calls one fail with Lean's "Could not find native
implementation of external declaration". The kernel never runs compiled code: `rfl`, `decide`
and `simp` unfold the model.

### Functions as arguments

A bound declaration can take a Lean function, and be generic in a type. The folds and the `filter`
of the collections rest on both, but for `Vec.foldl` (see Collections), and a crate's own trusted
functions can use them as well ([the guide](docs/guide/rust-functions.md#functions-as-arguments)).

**What the driver reports.** `typeJson` describes a function type as
`{"kind":"fun","params":[..],"ret":..}`, and leaves the two out when a type in it depends on an
argument. A parameter of the declaration whose type is a sort is a type the declaration is
generic in, and another parameter's type names it as `{"kind":"param","index":i}`, `i` its
place among those parameters. The collectors of types, maps and opaque types look through
function types. `modelOf?` lets a declaration pass its own type parameters to a model function:
each parameter of the declaration is still given to it once, in order.

**The shim.** A Lean function arrives as a closure object, lent or given up. The shim wraps it
in a `Function` (`object.rs`), under `ManuallyDrop` when it is lent, and gives the Rust
function a Rust closure that `callback` in `emit.rs` writes: it converts each argument with
`Codec::to_lean` into a Lean value of its own, boxes it as an object, calls the closure through
`Function::call`, and converts the object that comes back with `Value::take` and
`Codec::from_lean`. `Function::call` takes a reference to the closure before `apply` gives one
up, so the closure lives across calls. An argument is not lent, as an argument of an export is:
what the Lean function returns goes back into Lean as it is, and could carry a lent value past
the call. The closure borrows the `Function` from the shim's frame, so it is not `'static`, and
it holds an `Obj`, so it is not `Send`: the Rust function can neither keep it nor hand it to
another thread. A function type that depends on its argument, one that takes or returns a
function, and one over a type that cannot cross are rejected by name.

**Type parameters.** A type parameter is erased: Lean passes nothing for it, and the Rust
function has no parameter for it. A value of it is `Generic<'a, N>` (`types.rs`), the Lean
object with its reference, with the codec `codec::Generic<'a, N>`; the shim is
`fn name<'a>(...)`. The Rust function is generic in the type, can clone, drop, keep and return
the value, and cannot look inside it. Two things keep it from giving Lean a value of one type
as a value of another. `N` is the type's place among the declaration's type parameters, so
each is a Rust type of its own, and a function that takes two of them as one type is a type
error. The lifetime is the shim's, so the type is not `'static`: a value cannot be stored in a
place that outlives the call, nor told apart with `Any`. A type parameter inside a collection of
the library has no Rust type, since the collection's is that of its elements, and is rejected
(`held_problem`).

**Panics.** A panic in Rust code that the Lean function reaches unwinds through it, the closure,
the Rust function and the shim, as a panic in a trusted function does. The closure gave up its
reference before the Lean code ran, so what is lost is what the Lean code in flight held: in
the tests, none at all for a step that had passed everything on, and one object for a step of a
map's `filter` that held the key it was given.

**Cost.** Each call boxes a number and copies a string, a structure or a collection held as
itself; median nanoseconds per element over 4,096 elements, lent unless said:

| Work | By callback | Without |
| --- | --- | --- |
| sum of a `HashMap String UInt64`: `fold`, against `toArray` and `Array.foldl` | 62.4 | 53.8 |
| the same over 16 entries | 63.9 | 63.4 |
| the even numbers of a `Vec UInt64`, by value: `filter`, against `toArray`, `filter`, `ofArray` | 16.7 | 11.4 |
| the same over 16 elements | 17.7 | 21.3 |
| the even values of a `HashMap String UInt64`, by value: `filter`, against a rebuild by `toArray`, `filter`, `ofArray` | 71.4 | 81.3 |
| the same over 16 entries | 72.1 | 97.7 |

`Array.foldl` over a Lean `Array UInt64` of 4,096 costs 9.4, and `Std.HashMap.filter` over a
map converted from the same Rust map 151 per entry with the conversion. Over 4,096 elements a
callback is no faster than a listing, except in `filter` on a map: the cost of a step is the
conversion of what the closure takes, a boxed number and a new Lean string, which a listing pays
too. What the operations save is the rebuilt collection in `filter`, and the code: `filter` and
`map` keep the Rust collection and change it in place.

Over numbers a callback loses to a loop in Lean, which boxes none. So `Vec.foldl` is such a loop
(see Collections), and costs what a loop over `v[i]` does, per element:

| Work | `foldl` | `v[i]` | `foldl` by callback, before |
| --- | --- | --- | --- |
| sum of a `Vec UInt64` | 1.6 | 2.1 | 17.7 |
| the same over 16 elements | 2.1 | 2.7 | 19.4 |
| lengths of 32-byte strings of a `Vec String` | 45.3 | 45.3 | 51.1 |

"Before" is commit 802c811, measured on the same day.

### Collections

inlean's own Lean library, `import Inlean`, holds four collections of Rust's standard library:
`Vec`, `VecDeque`, `HashMap` and `HashSet` ([the guide](docs/guide/collections.md) describes
their use). In a block each is the Rust collection itself, held in an external object as a
foreign value is, and its Lean structure is a model that only proofs use. Unlike a foreign type,
nothing is named in `Cargo.toml`: the operations are inlean's trusted functions, as the runtime
is.

**Two halves, and the list that pairs them.** Each operation exists twice:

- a model function in `crates/inlean-codegen/lean/Inlean.lean`, in the namespace
  `Inlean.<Collection>.Model`, written in plain Lean over the model, such as
  `Inlean.HashMap.Model.insert`;
- a generic Rust function in `crates/inlean-runtime/src/collections.rs`, in safe Rust, such as
  `hash_map::insert<K: Eq + Hash, V>(HashMap<K, V>, K, V) -> HashMap<K, V>`.

`library_function` in `emit.rs` pairs them, by the name of the model function. It is the one
place that says which Rust function computes which model, and each of its lines is a claim of
the trusted part. A declaration that is exactly a function of the library with no line there
fails with "is `<name>` of inlean's library, which this version of inlean has no Rust function
for". `isEmpty`, `Vec.foldl`, `HashMap.ofArray`, `HashSet.ofArray`, `for` and `m[k]?` are Lean
code over the operations and are translated like any other code. A map's or a set's `ofArray` is a
fold of `insert`, so that it is the model by construction; a `Vec`'s is an operation, since a
Lean array already crosses as a `Vec`.

The operations that take a function are a fold, `any`, `all`, `filter` and, on `Vec` and
`VecDeque`, `map` and `find?`. A fold is generic in its accumulator (see *Functions as
arguments*). Their models are Lean's own operations on `items` for `Vec` and `VecDeque`; on a
map or a set `any` and `all` are over `content.toList`, `filter` filters `content` and gives a
new shape, and a fold is a fold over `toArray`, so it goes in the listing's order, which the
runtime's `iter()` keeps. A map's `retain` removes in place, so the listing of the result is
that of the map less what was removed; the model does not say so.

`Vec.foldl` is not its operation. It is a loop in Lean over the size and the operation behind
`v[i]`, marked `@[specialize]` (`Vec.foldl.go`), and `foldl_eq` proves it equal to the model. Lean
compiles the loop for the function it is given, so a number reaches the step as itself, where
Rust's loop calls the step as a closure, with every argument and the result an object. An element
is converted where the step reads it, and one that the step ignores is not read. The operation
`Vec.Ops.foldl` and the Rust function `vec::foldl` stay: a result that a crate committed when
`Vec.foldl` was the operation calls them (see *Stored results*).

The Rust functions name no element type: the shim calls each with the Rust values of its
arguments, and rustc finds `K` and `V` from the collection. An argument that Lean gives up
arrives by value, so `insert` changes the map in place when Lean held the only reference, and the
map stays in its Lean object (`Opaque::update`, see Trusted functions and foreign types). A
collection or an index that Lean lends (`@&` in the declarations `instantiate` writes) arrives
as a reference. A lent key arrives as `impl Borrow<K>`: a reference where the key is an object,
the value where it is a number, which Lean never lends. An index is a `&Nat`; one that is not a
`usize` names no place, so `get?` gives `none` and `set` and `truncate` change nothing, as the
models say. `getD` of a `Vec`, a `VecDeque` or a `HashMap` is an operation of its own
(`get_or`) and not `get?` followed by `Option.getD`: it returns the value with no `Option`
object, and its fallback is lent and copied only when it is the answer. The `Vec` operation
behind `v[i]` takes no proof and panics if the index is out of range, which Lean has proved it
is not.

**Why an instantiation is declared.** Lean's compiled code has no types. A call of a
polymorphic function passes every element as a boxed object and says nothing about what it is,
so one Rust function behind a polymorphic `HashMap.insert` could not know that the key is a
`String` and the value a `u64`. The only place Lean keeps the types to compile time is the type
of a declaration. So each operation at each element type is a declaration of its own, with
concrete types, bound to a Rust function as on the foreign level. `instantiate HashMap String
UInt64`, a macro of the library, writes them:

- one declaration per operation, `Inlean.Instances.«HashMap String UInt64».insert`, named after
  the types as written with single spaces (`written`), marked
  `@[extern "Inlean.HashMap.Model.insert"]`, with the model function applied to its parameters
  as its body;
- an instance `Inlean.Instances.«HashMap String UInt64».ops` of the class
  `Inlean.HashMap.Ops String UInt64`, whose fields are those declarations.

The functions a block calls, `HashMap.insert` and the rest, are `@[inline]` functions over the
class. Lean's compiler unfolds an instance it knows, so compiled code calls the declaration for
the type directly. Checked with Lean 4.36.0 on a prototype of the library: `(v.push x).push
(x + 1)` over a `Vec UInt64` compiles to two calls of the `push` for `UInt64` with `x` passed as
a `u64`, where Lean's own `Array UInt64` boxes every element; a function generic over the class,
`def f [Vec.Ops α] (v : Vec α)`, is specialised where it is called at a known type and calls the
same declarations. The macro rejects a wrong number of types and a name that is not one of the
four collections.

**The class and its laws.** Each class `<Collection>.Ops` has, beside each operation, a law
that the operation is its model function, as `push_eq : ∀ v a, push v a = Vec.Model.push v a`.
The simp lemmas a block uses (`items_push`, `content_insert`, `toArray_perm` and the rest) are
proved from the laws, so they hold for every instance and a function generic over the class can
be proved about. In the instance `instantiate` writes, every law is `rfl`: the declaration's
body is the model function, and the kernel unfolds it. An instance written by hand has to
prove the same laws, and its fields are either compiled code, which cannot call a model
function or look inside the model, or declarations that pass the check below.

**Authenticity: `modelOf?`.** A block can write `@[extern "..."]` with any name in it, so
without a check it could have inlean's Rust function run under a model of its own choosing:
`@[extern "Inlean.Vec.Model.size"] def fakeSize (v : @& Vec String) : Nat := v.items.size + 1`
would run `vec::size` while every proof about `fakeSize` counts one more. The driver's
`modelOf?` takes a declaration for an operation only if all of these hold:

- it has exactly one `@[extern "<name>"]` entry, and `<name>`, read as a Lean name, is a
  declaration of the module `Inlean` (`ofLibrary`, from the module index in the environment's
  header);
- it has no universe parameters;
- its value is a `fun` over its parameters whose body is an application of that constant. The
  constant's implicit and instance arguments, the types and instances it is used at, are all
  given and closed (no bound, free or meta variables). The arguments that follow are the
  declaration's own parameters, all of them, in order, and nothing else: the function's
  written-out parameters are counted from its type, so a value put in the place of one, as
  in `Vec.Model.push Vec.Model.empty a`, is not taken for a type. A declaration may take
  fewer parameters than the function has and leave the rest to it; it is then the function
  all the same.

The comparison is of terms, and nothing is unfolded. This rules out a body that is something
else, that swaps two parameters or fixes one (`Vec.Model.push v "x"`), and a declaration
generic in its element type, which no Rust function could serve. For a declaration that passes,
the driver reports the model's name as `model` with the declaration's signature, the
`@[extern]` violation of the trust policy is not raised, and the generator calls the paired
function through a shim, whatever the crate's `trusted` table says. For one that fails and
names a function of the library, the violation carries that name and the message is
"`fakeSize` is bound to `Inlean.Vec.Model.size` of inlean's library, but it is not that function
applied to its own parameters in order, ...". The trusted claim is then one sentence per
operation, the same for every crate: this Rust function computes this model function.

**No compiled code looks inside a collection.** `inspected` reports the types of the
library that reachable code builds or takes apart, as well as the block's own (`ofLibrary` in
the type filter), and the generator treats a collection as a type a Rust value stands for
(`collection` in `inspection_problem` and `inspection_elsewhere`). Without this, `v.items.size`
in an export would compile to a projection of the external object, a read of memory that holds
a Rust `Vec`. The message says that only the operations may be used and that `items` and
`content` are for proofs.

**Why the model functions are `noncomputable`.** So that no compiled code can call one:
Lean's compiler refuses with its own error, "failed to compile definition, consider marking it
as 'noncomputable'". At run time a block holds the Rust value, which a model function would
read as the Lean structure. The declarations `instantiate` writes have a model function as
their body, but they are `@[extern]`, and the body of an `@[extern]` declaration is never
compiled.

**The hash map model.** A trusted function has to be a function: equal arguments, equal
results. Rust's map lists its entries in an order that depends on more than the entries: two
maps built apart with the same 64 entries list them differently, because each `RandomState`
has its own hash keys, and the order after an insertion depends on the capacity and on what was
removed before. If the model were the entries alone, Lean could prove two maps equal that list
differently, and a theorem about a listing would be false of the program. So the model has two
parts:

```lean
structure HashMap (K V : Type) [BEq K] [Hashable K] where
  content : Std.HashMap K V   -- what is in the map
  shape : Shape               -- what else the order of listing depends on
```

`Shape` is an opaque type in the idiom for a type known to have a value
(`def Shape : Type := ShapePointed.type`), and three opaque `noncomputable` functions speak of
it:

- `Shape.initial`, the shape of every map that an `empty` makes;
- `Shape.next shape step`, the shape after a change that `step` says all about: a value of
  `HashMap.Step K V` (`insert k v`, `erase k`, `filter p`) for a map, and of `HashSet.Step K`
  for a set. Each kind of table has its own type of steps, so that no history gives a set and a
  map one shape. When the steps were tuples, inserting `(k, v)` into a set of pairs was the
  same step as inserting `k` and `v` into a map, and Lean could prove that the two list alike,
  where Rust hashes the pair in one and the key in the other;
- `Shape.order shape entries : { listed // listed.Perm entries }`, the order in which a map of
  this shape lists `entries`. Its type is all that is known of it: some permutation.

`Model.toArray` is `(m.shape.order m.content.toList).val.toArray`, and `keys` and `values` are
its two projections, so all three are in one order. `HashSet` is the same over `Std.HashSet`.

The model must not say the order. Anything it said would have to be what Rust does, which
depends on hash keys drawn at random for each process and on the layout of the standard
library's table. Lean can prove only what holds for every permutation: `toArray_perm` and what
follows from it, the size of a listing and which entries are in it.

The model is sound because a Rust map's behaviour, its listing order included, is a function of
its whole state, and `content` with `shape` stand for that state. Lean holds two equal map
values in two ways. One value shared in two places, where an update or a by-reference argument
makes one of them a clone: that rests on a property of the standard library that is not in its
documentation, that a clone of a `HashMap` or `HashSet` lists its entries in the same order as
the original, now and after the same further changes, and that `keys()`, `values()` and
`into_iter()` list in one order. And two maps made by the same operations from `empty`: every
empty map and set is made with one set of hash keys, drawn once for the process (`hash_keys`
in `collections.rs`, a `OnceLock<RandomState>`), so any two empties of a type are one value
in Rust as in Lean, whichever declaration made them. That is what makes "the shape of a new
map" one value. A map that comes in from Rust keeps its own hash keys; it is an argument, of
which Lean assumes nothing.

**Keys, on both sides.** The Rust map compares and hashes the Rust value of a key, and the model
compares Lean values with `==`, so the two equalities must be one. On the Lean side every
operation of a map or a set asks for `LawfulBEq K`, so `==` is equality; a structure gets it
from `deriving DecidableEq`, not from `deriving BEq`. On the Rust side the rule for keys of
`Std.HashMap` applies (`unhashable`): the key's `Eq` and `Hash` must be derived from its
structure, so it may not hold a float, a map, a type the crate names in `Cargo.toml`, or a
collection of the library, for which Lean has no equality. `held_problem` reports it for every
signature, of an export or of a bound declaration, that mentions the collection.

**The operation's own types.** With a type of the crate's own named for `Nat`, a `Vec Nat` is a
`Vec` of the crate's type, and `Vec.size` still returns an `inlean::Nat`: the functions of
`collections.rs` are generic in the elements only, and name inlean's Rust types for the rest. The
signature of the declaration does not say which `Nat` is which. For `getD` of a `Vec Nat` it is
`(Vec Nat, Nat, Nat) → Nat`, where the first `Nat` alone is an index. So the driver reports a second
signature beside `model`, under `stated` (`statedJson`): the types that the model function's own
type gives to the parameters of the declaration and to the result, where the types the function is
used at are still its type parameters. For `getD` that is `(Vec #0, Nat, #0) → #0`. A declaration
that leaves parameters to the function has the types of those too, after the types of its own. The
generator maps the declaration's types and follows the stated ones beside them (`Context::stated` in
`boundary.rs`). A type that is written out there gets inlean's Rust type and codec, whatever the
crate named for the Lean type; at a type parameter the type is mapped as anywhere else, so an
element has the crate's type, at any depth. This holds in the type of a function that an operation
takes as well: a test over a `Vec Nat` is given the crate's number and returns a `bool`. A trusted
function of the crate has no stated signature, and has the crate's types throughout.

**Elements.** The models say that what is read out of a collection is what was put in:
`(v.push x).back? = some x`. The collection holds the Rust value of `x`, made by `from_lean`, and
the read gives Lean the `to_lean` of it. So the equation is true of the program exactly if Lean →
Rust → Lean is the identity on the element type. A theorem about an argument of an export needs less
than that: the argument comes in once.

- The Rust types that inlean chose have it, at any depth, but for `Std.HashMap` and `Std.HashSet`.
  Those cross as entries and are rebuilt through Lean's `ofArray`, in the order Rust's map lists
  them. The order in which entries are put in is visible in Lean: in `toList`, where two keys share
  a bucket. So the map that comes back has the same entries and may be another value. `rebuilt` in
  `boundary.rs` finds one that a type is or holds, through type arguments, the block's own types at
  their arguments and the elements of other collections, and `held_problem` rejects the collection.
  Sorting the entries would not help: the map that went out was not built in sorted order.
- An opaque or a foreign value is not converted, and the search stops at it: what its model holds
  is not in the object.
- A type the crate names under `types` has it if the crate keeps the contract of `Primitive`: the
  conversions undo each other, a clone is the same value, and a value does not change through a
  shared reference. The last two are needed because the collection clones the Rust value and lends
  it. Such a type is accepted and trusted, as a trusted function is: the crate wrote the line in
  `Cargo.toml`. A type with a proof may not hold one (see Structures that carry a proof).

`held_problem` runs for every signature, of an export and of a bound declaration, and each operation
of a collection is a bound declaration. So a collection that no export's signature mentions is
rejected at the export that reaches an operation over it.

**The generator.** `collection` in `boundary.rs` maps the four Lean type names to the Rust
paths and says how many of their arguments are element types; the rest are instances. With it:

- `map_default` gives the Rust type `::std::collections::HashMap<K, V>` from the result forms
  of the element types, and the codec `codec::Opaque<...>` over it; `surface_default` passes it
  as an object, by value or by reference (`impl Pass<T>`), and a reference is lent;
- `crossing` visits the element types, so a structure inside a collection gets its Rust
  definition, and stops at the collection;
- `held_problem` checks the key rule and the rule for elements above, and then the element types as
  any type at the boundary;
- `held_types` lists the whole Rust type of a collection, elements included, as a type the
  shim's result can hold, so `codec::returned_by_a_trusted_function::<HashMap<String, u64>>()`
  asserts that it is `Sync`. A collection that an operation returns can be in a constant every
  thread reads, as for a foreign type. Every element type the generator gives a Rust type is
  `Sync`, `inlean::Nat` and `inlean::Int` included; a type the crate names is checked by
  rustc;
- `emit` binds a declaration with a `model` to its paired function with `Trust::Library`: the
  shim's documentation says "an operation of inlean's library", and `trusted_reached` skips it,
  so an export's `Trusted, not checked:` lines never name it, even when the crate's `trusted`
  table lists it.

**Messages.** A collection used at types it has no instance for is Lean's error at the use,
"failed to synthesize instance of type class `Vec.Ops String`". `instantiation_hint` in
`lib.rs` recognises a missing instance of one of the four `Ops` classes and appends the line
to add: "a `Vec` is used at element types it has no operations for; add
`instantiate Vec String` to the block, once for each collection of each element type". The
types come from Lean's printing of the class, so they are written as Lean prints them. A
command that writes many declarations gets the same error from Lean for each: a key type
without `LawfulBEq` fails every declaration of its `instantiate`. `expand` drops an error with
the same position and text as one it has kept, so it is reported once per place.

**Holding a collection in an `Arc`.** `instantiate HashMap String UInt64 as Arc` has the Rust
value that stands for `HashMap String UInt64` in the block be an `Arc<HashMap<String, u64>>`,
wherever the type occurs: in a signature, in a field of a structure of the block, and as an
element of another collection. Nothing in Lean changes: the type, its model, its operations
and every theorem are the ones without `as Arc`. What the `Arc` buys is sharing by pointer: an
element read out of a collection, a value Lean returns unchanged, and a value both the caller
and Lean keep are one allocation.

- **The mark.** `Inlean.lean` has `Inlean.Holder`, with one constructor, `arc`, and
  `Inlean.HeldIn C`, a structure with a `holder`. With `as Arc` the command writes, beside the
  operations, `def Inlean.Instances.«HashMap String UInt64».held :
  Inlean.HeldIn (Inlean.HashMap String UInt64) := ⟨.arc⟩`. A holder other than `Arc` is the
  macro's error "a collection is held `as Arc` or as itself, not as `Rc`". The mark is in the
  block, not in `Cargo.toml`, because the instantiation is where a block already says which
  Rust type stands for the Lean type at those element types; the holder is a second word about
  the same thing. It is per collection type per block, and changes no proof, so it needs no
  trust.
- **The driver.** `heldIn` finds the block's declarations whose type is `Inlean.HeldIn C` and
  whose value is `HeldIn.mk` of a constant, and reports them as `held`, each with the type `C`
  and the holder's name. The generator reads the list into `Module.held_in`. `map_default`,
  where the Rust type of a collection is decided, wraps a type found there:
  `::std::sync::Arc<...>`, with the codec `codec::Opaque<::std::sync::Arc<...>>`. Since every
  place that names the type goes through `map_default`, a parameter, a result, a field and an
  element all agree. A type instantiated twice, once with `as Arc`, is held in an `Arc`.
- **The runtime.** Every function of `collections.rs` is generic over `Slot<T>`, what holds a
  collection of type `T` in a Lean object, implemented for `T` itself and for `Arc<T>`: `of`
  makes one, `inner` reads, `inner_mut` gives the collection for a change (for `Arc`,
  `Arc::make_mut`: in place when the `Arc` is unique, a copy otherwise), and `into_inner` gives
  it up (`Arc::unwrap_or_clone`). The same generic function runs for both holders, and rustc
  picks the `Slot` from the type the codec gives. The methods are not named like a
  collection's: the impl for `T` is a blanket impl, so its methods apply to every value and
  every reference, and a method named `get` was picked in place of `Vec::get`.
- **What copies.** A change that cannot change anything does not call `inner_mut`, so it never
  copies a shared collection: a `set` or a `truncate` past the end, an `append` of an empty
  `Vec`, a pop from an empty `Vec` or `VecDeque`. A map or a set always does on `insert` and `erase`:
  its model gives a new shape after every change, and the runtime does not decide which
  changes leave the table's order as it was. A copy that `make_mut` makes is a clone of the
  map, which lists its entries in the order of the original, so the soundness argument of the
  hash map model above covers it.
- **`Sync`.** `held_types` names the whole Rust type, so the shim of an operation that returns
  the collection asserts `returned_by_a_trusted_function::<Arc<Vec<u64>>>()`. That is why only
  `Arc` is offered: an `Rc` is not `Sync`, and a collection an operation returns can be in a
  constant that every thread reads.

**Stored results.** What the driver says of a block is stored under a format version (`FORMAT` in
`src/lean.rs`), which is 7. The name of a committed result has that version in it, so a new one
renames every committed result. It does not have the library's text or the driver's. A change to a
model, or to the name of a model function, changes what a committed result was checked against, so
it needs a new version. So does a change to what the driver reports, where the generator would
make other code of an older result or miss an error. Format 7 has two such changes from format 6,
that of 0.2.0 to 0.2.3: the `stated` signature of an operation, and the violation for an
`@[export]` that Lean compiles no code for. An older result lacks both, and would bring back
rustc's error for the first and drop the export without a word for the second.

Another way to compute what the same model says needs no new version. `Vec.foldl` became a loop in
Lean within format 7. A result from before that calls the operation `foldl`, which computes the
same model and is still there, so the result is used and works. Lean now says something else of
the block, and `INLEAN_VENDOR=check`, which compares the two texts, fails until the result is
written again.

### Maps

`Std.HashMap` is Lean's own verified implementation, translated like any other code. It cannot
be swapped for Rust's map from outside: Lean's compiler inlines and specializes it into its
callers, so the IR has no `insert` or `get` left to redirect. At the boundary it is a
`HashMap<K, V>`, and `Std.HashSet` a `HashSet<K>`; both cross through the two functions the
driver adds for each map or set type in a signature (see the boundary above). One that goes to Rust
and back may be another Lean value, so none is accepted where that would happen within a computation
(see Collections, and Trusted functions and foreign types). Rust's map in
Lean is `Inlean.HashMap` (see Collections).

`Std.HashMap` at the boundary is still the right choice where Lean code does most of the work
on a map within one call: its operations are Lean's own code with no call into Rust, an entry
is read without a conversion, every function of Lean's library over it is available, those
that take a function included, and its values may be `Nat` and `Int`. Its cost is the rebuild
at each crossing, entry by entry, through Lean's `ofArray` and `toArray`.

`Inlean.Map`, a map kept in a Rust `HashMap` and defined in Lean by a list model, was removed
on 2026-12-04 for the same reason as `Inlean.UInt`; the last commit that has it is 6ef957a. Its
model kept insertion order; `Inlean.HashMap` keeps Rust's order and leaves it out of the model.
inlean's own Lean library is compiled once per toolchain into the cache and put on Lean's search
path.

### Structures and inductive types

A structure or inductive type that is declared in the block and used in an exported signature
gets a Rust definition next to the functions: a `struct` for a `structure`, with public fields
unless it carries a proof (see Structures that carry a proof), an `enum` with named fields
otherwise. Field names become `snake_case`, constructor names `UpperCamelCase`. The definitions
derive `Clone`, `Debug` and `PartialEq`, and `Eq` and `Hash` when no field holds a float, a
map, a collection of `import Inlean` or a type the crate names in `Cargo.toml`. A field whose
type can contain the type again is a `Box`, unless a `Vec` already puts it on the heap.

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

Not supported: types with indices or with parameters that are not types (`Vec3 (n : Nat)`), types
that do not use a parameter in any field, a class instance, a function or a map over a type
parameter in a field, and a proof in a constructor of a type that becomes an enum.

Planned: unboxed arrays of the other scalar types, and an optional feature for `serde`. The
types of `num-bigint` are in `inlean-numeric` instead (see Big-integer libraries).

Lean's objects are counted without synchronization, so the generated code and the objects it
handles stay on the thread that called the export. What reaches Rust code is a Rust value:
`inlean::Nat` and `inlean::Int` are `Send` and `Sync` because each holds a number no one else
counts (see the boundary), and the rest are converted.

## Committed results

What Lean says about a block depends only on the block's text, the Lean release and, with `import
Inlean`, inlean's own Lean library. A crate can keep those results in `.inlean/` next to its
`Cargo.toml` and commit them:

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
crate still finds its results when built with a later patch release of inlean. A result of
another format has another name and is not found: the block is one without a committed result.
Stale files are not removed: delete the directory and run with `INLEAN_VENDOR=1` to start clean.

This makes a release rule. A change of the pinned Lean release (`LEAN_VERSION` in
`src/toolchain.rs`) or of the result format (`FORMAT` in `src/lean.rs`) renames every
committed result, so the `.inlean/` of every crate downstream stops matching and its users
need Lean again. Such a change ships only in a semver-breaking release (0.x to 0.(x+1)), never
in a patch release. A change to the driver or the Lean library that leaves the format alone
does not invalidate committed results: builds go on using them. `INLEAN_VENDOR=check` can fail
after one, where Lean's result for a block is another, and passes again once
`INLEAN_VENDOR=1 cargo build` has written it. Which changes need a new format version is under
Collections, *Stored results*.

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

An `@[export]` on a declaration that Lean compiles no code for, such as a function that returns a
type, a theorem or a `noncomputable` definition, is reported with these: no Rust function would come
of it.

Opaque types add nothing to what is trusted. A Rust value of an opaque type stands for a type
the block declares `opaque`, which Lean code has no way to look inside or to make, so a theorem
about a function over it holds whatever the Rust value is. What the runtime does with such a
value, holding it, sharing it and dropping it, is part of the runtime that is trusted already
(see Opaque types).

A structure that carries a proof adds nothing: a value of its Rust type is one Lean made, and it
comes back as the same Lean value of the same Lean type (see Structures that carry a proof, and what
is not checked under Known gaps).

A type parameter of an exported function adds nothing either. The theorems about the function are
about every type, and Lean's code cannot look inside a value of one it does not know (see Generic
exports).

The collections of `import Inlean` are part of inlean's own trusted part, like the runtime
([principle 3](docs/principles/3-what-you-proved-is-what-runs.md)). The claim is one sentence
per operation, the same for every crate: the function of `inlean-runtime`'s `collections`
module that `library_function` pairs with a model function computes that model function, for
every argument. For `Vec` and `VecDeque` that is an exact statement about the array of the
elements. For `HashMap` and `HashSet` it is a statement about the entries, and about the order
of a listing only that it is some order, the one the map's shape gives; it rests on a clone of
a map listing in the order of the original (see Collections). Everything around the claim is
checked: a declaration is taken for an operation only if it is exactly the model function
(`modelOf?`), compiled code cannot call a model function or look inside a model, and key and
element types that would make the Rust collection disagree with the model are rejected. Each
pair is tested against the model and against Lean's own `Array` and `Std.HashMap`. An element of a
type of the crate's own is the one case where the claim needs the crate's word as well: that it keeps
the contract of its `Primitive`.

The runtime's `unsafe` code includes `unsafe impl Send` and `unsafe impl Sync` for
`inlean::Nat` and `inlean::Int`. They rest on the rule above: what a `Nat` or an `Int` holds is
never an object that something else counts (`nat::unshared` and `nat::owned` keep it), nothing
writes through a `&Nat`, and the allocator accepts a block freed on another thread. A
`#[doc(hidden)]` `Nat::from_raw` that breaks the rule, or a lent `Nat` that is dropped, would
break them; the generated code makes a `Nat` only through `Nat::owning` and lends one only
through `ManuallyDrop`.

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
3. Toolchain download and pruning, done by the macro and only for a block that needs Lean, and
   the `trust-compiler` opt-in. **Done**; CI runs the download on all four build hosts. Open:
   warnings through rustc instead of stderr.
4. Committed results: read from `<crate>/.inlean/`, write with `INLEAN_VENDOR=1`, verify in CI. **Done.**
5. Object runtime. **Done**: objects, structures, closures, constants, `Nat`, `Int`, strings,
   arrays. Remaining primitives are added as blocks need them.
6. The boundary. **Done**: `Nat`, strings, arrays, `Option`, pairs, generated structs and
   enums, generic types and functions, `Int`, `List`, byte and float arrays, maps and sets,
   `BitVec`, primitive types the crate chooses, opaque types, trusted functions with foreign
   types, structures that carry a proof, and the collections of `import Inlean`.
7. A native driver (compiled once per toolchain) to cut the 1.2 s per uncached block to about
   0.3 s.

## Known gaps in what is built

- Non-tail recursion, mutual recursion included, stays recursion: a deep call chain overflows
  the Rust stack. Lean's native code has the same limit but detects it.
- Warnings from Lean are printed to stderr and are not attached to a span.
- A panic in a trusted function leaks the Lean objects held by the generated code it unwinds
  through. So does a panic of a crate's `from_lean` in an operation of a collection.
- A trusted function over a foreign type cannot be compared with its model by exporting the
  model, since no compiled code may use the model; it is tested in Rust alone.
- Four errors about what a crate names or binds are rustc's and point at the block, not at the
  Lean declaration: a declaration of a collection's operation written by hand that lends other
  parameters (see below), a Rust type that is not `Clone`, a trusted function whose Rust type does
  not match its declaration, and a Rust type that a trusted function returns or gives to a Lean
  function and that is not `Sync`. Pointing at the declaration needs generated code that carries
  its position, which the token form of a block has and, on stable Rust, the string and file forms
  do not.
- A foreign type cannot take parameters, so a container of the crate's own, such as a map
  with a Lean model, is not possible yet.
- A `Nat` or an `Int` too large for the pointer bits is copied where Lean would share it: passed
  to an exported function by reference, cloned in Rust, read out of a collection, and returned
  while Lean still holds it. Sharing it across threads would need a count that is atomic.
- A `&str` or a slice passed for a converted type is copied in: a `&str` becomes a new Lean
  string and a `&[T]` a new array. A Lean string or array owns its buffer, so a borrowed one
  cannot stand in for it the way a lent object stands for a held value.
- Collections are held as themselves or in an `Arc`. Other holders, such as an `Rc` for a
  block whose values never reach a constant, or a mutex, are not offered.
- Only a collection can be held in an `Arc`. An element of another type, such as a `String`,
  is copied on each read; a holder for such elements would need a Lean type to mark.
- Reading an element of a collection converts it: free for a number, a copy of the bytes for a
  `String`, since the collection holds Rust values and cannot hand out a share of a Lean
  object. `toArray`, `keys`, `values` and `for` convert every element, and `toArray` and `for`
  take the collection, so over a collection that is used afterwards they copy it first.
- A declaration of a collection's fold written by hand has to be generic in what it
  accumulates, as the one `instantiate` writes is; one at a fixed type is rejected. The shim
  gives a function's argument by value only for a type the declaration is generic in, and the
  Rust fold passes its accumulator by value.
- A Lean function given to Rust gets each element as a Lean value of its own, so a fold by
  callback converts what a listing converts, and costs about as much per element. A map's
  `map` and `find?`, and a `map` that changes the element type, are not built.
- An exported function cannot take a function from Rust. A generic one cannot take a class
  instance, a map or a collection of `import Inlean` over its type parameter. An
  instance is a Lean object made of functions on the type, which a Rust caller does not have, and
  a map is converted by Lean functions that the driver adds at concrete types only.
- In a generic export, a value inside an argument given by reference is cloned, as in a
  `&Vec<(T0, u32)>`. Nothing over a type parameter is lent.
- No `BTreeMap` or `BTreeSet`. Their order is defined, so the model is simple, but the order of
  keys in Rust has to be the order in Lean, which needs its own rule for keys.
- A declaration of a collection's operation written by hand has to lend, with `@&`, the parameters
  that the one `instantiate` writes lends, such as the collection and the index of `get?`. The
  function before an operation passes a parameter by value or by reference as the declaration says,
  and the runtime's function takes a collection or an index in one of the two ways only. With
  another choice the error is rustc's, "mismatched types" at the macro.
- The hasher is the standard one: `HashMap<K, V, S>` with another `S` is another type.
- `instantiate` is written by hand, once per collection and element types. The driver could
  say which lines are missing where a type appears in an exported signature; a macro cannot
  see the block.
- A bound declaration cannot be an effect: one that returns `IO` is not supported, as no
  `IO` is.
- A structure with a proof as a field cannot have type parameters. The Rust type would have to say
  at which Lean type the proof was made, and it does not: several Lean types have one Rust type, a
  type parameter of a trusted function is an `inlean::Generic` that a generic export takes like any
  other type, and the driver reports an instance argument of a type without saying which it is.
- The hidden functions of a block emitted as safe Rust can be called by their hidden names. One
  whose Lean argument is a proof, or a value that Lean proved something of, then runs with an
  argument the proof does not cover. This is so of any such block, with or without a structure that
  carries a proof: `safeDiv (a b : UInt32) (h : b ≠ 0)` that an export calls is a safe `fn` of two
  numbers. It cannot cause undefined behaviour, since the code is safe Rust. A block in which a
  sealed type crosses is not emitted so.
- No checked constructor is generated for a structure that carries a proof. A proof in a constructor
  of an inductive type is not supported, and neither are `Subtype` and `Fin n` in a signature.
- In a block inside a function body, `super` in a module the macro writes is the module around the
  function, not the function. So a declaration bound to a Rust function does not compile there,
  nor does a collection of `import Inlean`, whose operations are such declarations, nor a
  structure that carries a proof with a field of a generated type that carries none: rustc reports
  an unresolved name at the macro. A structure whose fields are of other types works, and so do
  plain structures and maps.
- Greek identifiers in the token form trigger rustc's `mixed_script_confusables` lint.
- The rust-analyzer path (cache only) has been run over LSP, not in an editor's UI, with
  rust-analyzer 1.97.1 and the 0.3.3113 and 0.3.3130 standalone builds, all of which expand
  through the toolchain's `rust-analyzer-proc-macro-srv` (1.97.1);
  `tests/e2e/scripts/rust_analyzer_probe.py` repeats the check. Lean never started, and with
  a filled cache all three forms expanded and their functions had types. rust-analyzer does
  not expand a block again when the cache fills, or when the file of a `lean_file!` changes,
  until the Rust file that holds the block is edited: until then the editor shows the old
  expansion. Other toolchains, and the span protocol that gives macros their source text, have
  not been tried.

## Open decisions

1. Big-number arithmetic: keep the in-tree schoolbook code, or depend on `num-bigint`. Decided
   2026-12-05: keep the in-tree code. At the sizes inlean is tuned for, `num-bigint` uses the
   same schoolbook multiplication (up to 32 limbs, 2048 bits) and the same Knuth algorithm D,
   so it would not be faster. A `BigUint` owns a `Vec`, so each large intermediate would cost a
   second allocation or a copy in and out, where now a result of up to 512 bits is built on the
   stack and allocated once with its limbs in the object. It would not make crossings free
   unless the internal type were the user's own `BigUint`, which would pin a public dependency
   to one major version. And it would be the core's first external dependency. To revisit if
   numbers of thousands of bits are computed inside Lean: `nat.rs` and `int.rs` reach the
   arithmetic only through the functions of `bignum.rs` over limb slices, so a faster path
   above a size threshold can go behind them later.
2. Visibility of exports. Now: `pub` in the enclosing module, so a private module keeps them
   private. Alternative: a visibility prefix in the macro input.
3. Lean's `panic!` and out-of-bounds `arr[i]!`: Lean prints a message and continues with a
   default value. The runtime panics instead, so a violated assumption cannot pass unnoticed.
   This is the one place where it deliberately differs from Lean.
4. `Send`/`Sync` of object wrappers (a Rust type that a bound declaration returns must already
   be `Sync`, because constants are shared): Lean's scheme (non-atomic counts, objects marked shared when
   they cross threads) or atomic counts throughout. For `Nat` and `Int`, decided 2026-12-05:
   each owns its number, and a large one is copied instead of shared.

## Checked facts

- Lean 4.36.0, released 2026-11-16. Archives 608 to 648 MB compressed, 3.2 GB unpacked;
  macOS ARM64 archive SHA-256
  `49acada8749ad1343eff1224a3d2510ac61ed53363d37b5e738e8c587e7deabd`.
- Warm `lean` on the example: 0.2 s. The driver, interpreted with `import Lean`: 1.1 to 1.4 s,
  of which 0.3 s is the block. Precompiling the driver to `.olean` saves about 0.2 s; a native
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
  Its `TokenStream::to_string` spaces the same tokens differently from rustc's
  (`@ [export f]def f (x : T): T` against `@[export f] def f(x : T) : T`), and rustc's breaks
  long streams into lines. Each token printed on its own, and `Punct::spacing()`, agree.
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
- Lean passes `Unit` as `tagged`, a number in the pointer bits, and so whatever it represents
  as one stored `Unit`: a structure or a one-constructor inductive type with that field, with a
  proof beside it or without, a structure whose one field is such a structure, and `structure
  Bx (α : Type) where val : α` at `Unit`. A structure of two `Unit`s is not represented as a
  field. `Unit` is an abbreviation, and the driver reports it as `PUnit`.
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
- Lean's compiled code passes an element of a polymorphic function as a boxed object with
  nothing that says its type. With one declaration per element type, `(v.push x).push (x + 1)`
  over a `Vec UInt64` compiles to two calls of the `push` for `UInt64` with `x` as a `u64`; a
  function generic over `Vec.Ops α` is specialised at a known type and calls the same
  declarations; `(Vec.empty.push 1 : Vec UInt64).size = 1` is proved by `rfl` and by `simp`;
  the declarations are named after the types as written, `Inlean.Instances.«Vec String».push`
  (checked on a prototype of the library).
- Rust's `HashMap`: two maps built apart with the same 64 entries list them in different
  orders, and the order after an insertion depends on the capacity and on earlier removals. A
  clone lists its entries in the same order as the original, now and after the same further
  changes: checked over 2,000 random maps and 300,000 further steps. `keys()`, `values()` and
  `into_iter()` list in one order. Two maps made by separate `HashMap::new()` calls and
  filled with the same keys `0..8` listed them differently in each of six runs. Made from one
  `RandomState`, as `hash_keys` makes every empty map, two `empty` declarations at
  `HashMap UInt64 UInt64` filled with the same 0, 2, 8, 64 and 1000 keys listed them in the
  same order in each of six runs.
- A block's own `empty` of a collection is computed once and kept: it shows in
  `live_objects()` as one object for each instantiation whose `empty` was used.
- Lean reports a missing `LawfulBEq` once for each declaration an `instantiate` writes, all at
  the `instantiate` line.
- Lean 4.36.0's `lean.h` gives tag 253 to reference cells (`LeanRef`, behind `IO.Ref` and
  `ST.Ref`) and 254 to external objects. The runtime implements no primitive that makes a
  reference cell, so 253 is free for its lent objects.
- With `as Arc`, the same generic function of `collections.rs` is picked for both holders by
  the type the codec gives: the shim's call is `collections::vec::push(a0, ...)` either way,
  with no type named, and rustc takes `Arc<Vec<u64>>` or `Vec<u64>` for the `Slot` from the
  codec that converted `a0`. A `Vec (Vec UInt64)` with the inner type held in an `Arc`
  returns, from `getD`, an `Arc` that is `Arc::ptr_eq` to the element the caller passed in.
- A `Vec Nat` with numbers up to 2^120 that a block returns is read on another thread, and an
  export over a `HashMap Nat Int` passed by reference runs on a scoped thread; both give
  Lean's results.
- The driver reports an export's parameter whose type is a sort as `{"kind":"sort"}`, the same for
  `{α : Type}`, `(α : Type)`, `{α : Type u}` and `{α : Sort u}`. Another parameter's type and the
  result type name it as `{"kind":"param","index":i}`, `i` its place among the parameters of that
  kind.
- In the IR a type parameter is a parameter of type `erased`, and a value of it is a `tobj`: `def
  pick {α : Type} (a b : α) (first : Bool) : α` takes `erased, tobj, tobj, u8` and returns `tobj`.
  `def nothing {α : Type} : Option α` has the one parameter `erased`, so it is a function and not a
  constant.
- `structure Wrap (α : Type) where val : α`, used at a type parameter, is passed as its field, a
  `tobj`.
- The driver adds no conversion functions for a `Std.HashMap` or a `Std.HashSet` whose type
  mentions a type parameter.
- An instance argument is reported like any other parameter, as `inst` of type `BEq α`. Nothing
  says that it is an instance.
- A parameter of a type that is itself a parameter of the function, such as `h` in `{p : Prop} (h
  : p)`, is reported as that parameter and not as a proof. Its IR type, `erased`, tells it apart.
- With `fn pick<T: Clone>(a: impl Pass<T>, b: impl Pass<T>, ..)`, rustc rejects `pick(&x, &y,
  true)`: E0283, several impls satisfy `&Url: Pass<_>`. With the type parameter nested, it infers
  it: `impl Pass<Vec<(T, u32)>>` from a `Vec`, a `&Vec`, a slice and an array, and
  `impl Pass<Option<T>>` and `impl Pass<Pair<A, B>>` by value and by reference.
- `impl<T: Clone> External<T> { const CLASS: &'static Class = &Class { free: free_external::<T> };
  }` compiles without `T: 'static`, and nothing in the runtime uses `TypeId` or `Any`.
- The driver reports a field that is a proof with the layout `erased` and the type `proof`, and with
  its proposition as Lean prints it: `List.Pairwise (fun x1 x2 => x1 ≤ x2) items.toList`.
- A proof has no slot in the object. `structure Range where lo : UInt32; le : lo ≤ 100; hi : UInt32;
  ok : lo ≤ hi` has 8 bytes of scalars, `lo` at offset 0 and `hi` at offset 4.
- A structure with one stored field and proofs is represented as that field: one of an `Array` is
  passed as `obj`, one of a `Nat` as `tobj`. The index `trivial` that the driver gives counts the
  proofs: it is 1 for `structure P where h : 1 = 1; n : Nat`.
- `structure Wider extends Pos where label : String; short : label.length < 10` has the fields
  `toPos : Pos`, `label` and the proof.
- A structure with only proofs is a proposition unless its type is written: `structure Witness :
  Type where h : 1 + 1 = 2` is passed as `tagged`, with one erased field and nothing stored.
- A proof about a type parameter does not stay with the type it was made at, which is why a sealed
  type has none. With `structure Is (α : Type) where a : α; h : α = Array Nat`, an `Is<Vec<Nat>>`
  made at `Array Nat` could be passed to an export over `Is (List Nat)` or `Is α`, where Lean's code
  `cast` a list or a carried Rust value to an array: a panic in a debug build, a size of 0 or
  4311915824 in a release build. An `Is<Generic<'_, 0>>` that a trusted function received could be
  passed to the export over `Is α` with the same effect. An export over the structure at
  `Inlean.HashMap` with one `Hashable` instance took a value made at another. A codec written in the
  crate, or `Via` with a `Primitive` that counts, in the place of a field's codec made a `Same { a:
  1, b: 2 }` of a value with `h : a = b`.
- With `structure Same where a : Tok; b : Tok; h : a = b` over an opaque `Tok` whose Rust type holds
  an `AtomicU32`, `s.a().0.store(5, ..)` in Rust after `dup` returned `s` made a function return
  `true` that is proved to return `false`, with a trusted function that does no more than read the
  counter. This is why a sealed type holds no opaque or foreign value.
- In a block over numbers emitted as safe Rust, the hidden function of an export over `structure
  Even where n : UInt32; h : n % 2 = 0` took 3, and the function before a trusted one gave it an
  `Even { n: 3 }`, which is why a block with a sealed type is not emitted so.
- For `structure P32 where h : 1 = 1; n : UInt32; k : n < 10`, `<__P32Codec as
  Codec>::from_lean(Value::from_scalar(99))` made a `P32 { n: 99 }`, which is why `ANY_SCALAR`
  exists.
- `inductive Shape where | circle (r : Nat) (h : 0 < r) | dot` is reported with `"structure": false`
  and the proof as a field of `circle`.
- `if h : P then some ⟨x, h⟩ else none` compiles for a decidable `P`, a conjunction included, whose
  parts are `h.1` and `h.2`.
- `Std.HashMap.ofList [(0, "a"), (8, "b"), (16, "c")]` lists its keys as `[16, 0, 8]`, and the same
  entries in reverse order as `[0, 16, 8]`.
- A `Std.HashMap Nat String` with the keys 0, 8 and 16, which share a bucket of Lean's table while it
  is small, pushed onto an `Inlean.Vec` and read back listed its keys in another order than before in
  114 of 200 calls, each with a Rust map made anew: a function that Lean proved to return `true`
  returned `false`. With the keys 1, 2 and 3 it did in none of 200. This is why an element may not
  hold one.
- The same map given to a trusted function that returns its argument, as its model does, came back in
  another order in 126 of 200 calls, against a theorem again. This is why a bound declaration may not
  return one.
- With `BitVec 128` as a `u64` whose `from_lean` saturates, `2 ^ 100 + 1` pushed onto an
  `Inlean.Vec` and read back was another number, and a function proved to return `true` returned
  `false`. A Rust value that goes to Lean and comes back is the same value under these conversions,
  which is why the contract of `Primitive` has the other direction too. With a `from_lean` that
  panics the call returns nothing, and one Lean object is leaked.
- With such a `BitVec 128` whose conversions are exact and whose `clone` gives another number, a
  function proved to return `true` returned `false`: it compares the first element of a `Vec` before
  and after a `push` onto a copy.
- A trusted function that returned `(0..8).map(|k| (k, k)).collect()` for a model that inserts the
  same entries into `{}` listed its keys in another order in each of two calls, against a theorem
  that they are the same: `false` in 200 of 200 calls. So did a function that gave such maps to a Lean
  function that lists the keys.
- Rust's `HashMap` over 1,000 maps with keys removed, 40 entries put in by a loop of `insert`, against
  the same done to a clone in another way (`rustc` 1.100 nightly): the same loop listed the keys in
  the same order in all of them. With `extend` the order differed in 164, with `reserve` first in all,
  with `shrink_to_fit` first in 511, with `entry(k).or_insert(0)` or with `get_mut` where the key was
  there in 2, and with `collect` in all.
- The model function's type tells an operation's own types from those of its elements. For the
  `getD` that `instantiate Vec Nat` writes, the declaration's type is `(Vec Nat, Nat, Nat) → Nat`, and
  that of `Vec.Model.getD` gives its parameters `(Vec #0, Nat, #0) → #0`; for the fold of a `HashMap
  Nat Nat` it gives the function `#2 → #0 → #1 → #2`, `#2` being what is accumulated. What the driver
  prints for the blocks of `tests/*/lean` that use no collection is byte for byte what it printed
  before the key `stated`, and for the others it differs in that key alone.
- Before it, with a type of the crate's named for `Nat`, `Bool`, `Option String`, `Array String` or
  `String × String`, the operations whose signature has that type of their own failed in rustc, over
  elements of any type for the first two. `Int`, `BitVec 64`, `BitVec 256` and `String` broke none, as
  no operation has one of its own.
- A struct in a private module with private fields, exported again with `pub use`, cannot be built,
  changed or copied with struct-update syntax by the module around it: E0451 and E0616. `use
  super::*;` inside gives the other generated types, the private imports of the module around it,
  and the names exported again from the module itself, without a conflict.
- In a module declared inside a function, `use super::*;` takes names from the module around the
  function. If that has a type of the same name, it is taken without an error, so the module of the
  sealed types also names the block's own hidden module when it needs types from outside.
- Unstable in proc macros as of rustc 1.100: `Span::join`, `Literal::subspan`, `Diagnostic`,
  tracked paths. Hence token-range spans via a spanned `compile_error!`, and `include_bytes!` to
  track `lean_file!` inputs.

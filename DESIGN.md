# inlean: inline Lean 4 in Rust, compiled to Rust

Working name `inlean` (free on crates.io as of 2026-12-03). This document is the original brief
reshaped by a research spike and a working prototype. Everything stated as fact here was checked
against Lean 4.36.0 and rustc 1.88 / 1.100 on macOS ARM64; the section "Checked facts" lists the
measurements.

```rust
inlean::lean! {
    @[export saturating_double]
    def saturatingDouble (x : UInt32) : UInt32 :=
      if x <= 2147483647 then 2 * x else 4294967295
}

assert_eq!(saturating_double(21), 42);
```

## Status

Works today, end to end:

- Functions over `UInt8..UInt64`, `USize`, `Int8..Int64`, `ISize`, `Bool`, `Char`, `Float`,
  `Float32`, including recursion, tail-call loops, `match`/`if` chains, helper functions, `where`
  clauses and constants. The expansion is safe Rust.
- Three input forms: `lean! { ... }`, `lean!(r#"..."#)`, `lean_file!("path.lean")`.
- Lean errors reported at the right Rust line and column; theorems checked on every uncached
  build; `sorry`, extra axioms, `native_decide`, `bv_decide`, `unsafe`, `@[implemented_by]` and
  `@[extern]` fail the build.
- On-disk cache keyed by snippet text, Lean version and driver; a cached rebuild adds no
  measurable time.

- The toolchain is found (`INLEAN_LEAN_TOOLCHAIN`, elan) or downloaded, checksum-verified and
  pruned by the build script. A fresh project with only this crate as a dependency and no Lean
  installed builds and runs the example on macOS ARM64 in 66 s. Linux and x86-64 use the same
  code but have not been run.

Not built yet: heap objects (`Nat`, `String`, `Array`, structures, closures), float literals
(they go through `Nat`), the committed cache.

## What changed from the brief, and why

1. **The "final IR" is still the right input, but it is no longer what the C backend reads.**
   Since Lean 4.30 the C emitter consumes impure LCNF, and the RC, boxing and reset/reuse passes
   moved there. `Lean.IR.Decl` is now a one-to-one lowering of that final LCNF, kept for the
   interpreter. It is the only form whose bodies are persisted for imported modules (in `.ir`
   files), and a non-`module` file loads all of it, so `Lean.IR.findEnvDecl` returns the body of
   any standard library function. The driver reads that.

2. **The build script can hand the toolchain path to the code that runs Lean.** The brief
   assumed it could not and proposed a shared directory convention. A build script can set
   `cargo:rustc-env` for its own crate, so the crate that spawns `lean` has the script and gets
   the path compiled in. One mechanism, nothing to keep in agreement.

3. **A missing toolchain must not fail the build script.** Lean is needed only for a snippet
   that is not cached. The error is raised then, at the snippet. This is what makes item 4
   possible.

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

10. **Prior art exists and changes the plan for the object runtime.** See below.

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
line. That front end is the part worth building regardless. The object runtime and the
translation of object code (milestones 5 and 6 below) are the part they already have. Before
writing a runtime, evaluate `lungo-runtime` as a dependency: it is the larger and better tested
of the two. The decision is open; it is the next thing to settle after the front end is done.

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
  are dropped, as in C. An extern the runtime lacks is a compile error naming it.
- **Constants** (declarations without parameters) are functions for scalars. For objects they
  will be `OnceLock` cells; Lean's own C backend now initializes closed terms lazily too
  (`lean_obj_once`), so lazy initialization is equivalent.
- **`IntN.ofNat <literal>`** is folded, because Lean leaves it as a run-time `Nat` conversion.
- **Float literals** are not translated yet. `0.5` compiles to `Float.ofScientific 5 true 1`,
  Lean code over `Nat`, lifted into a constant of its own. The plan is to have the driver
  evaluate such scalar constants with Lean's interpreter and print their bits: exact by
  construction, and it needs no `Nat` in the runtime.
- **Unsupported code** is reported once per exported function, at its name, with the first
  reason found on the way from it. A signature that cannot cross into Rust is reported instead
  of anything in the body.

For objects the plan is a direct port of what Lean's C emitter does: `unsafe` calls into a
runtime that mirrors `lean.h`, with the IR's own `inc`/`dec`. The stored IR has reset/reuse
already expanded into `isShared`, `set` and `del`, which has no safe RAII equivalent, so a safe
expansion would mean recompiling the standard library from an earlier phase. `#![forbid(unsafe_code)]`
in a user crate does not reject `unsafe` in a proc macro's expansion (checked).

## Trust

A proof in a block is a theorem about a Lean definition. What runs is Rust produced from that
definition by Lean's compiler, this translator, and this runtime. None of the three is verified.
This is the same shape as Lean's own native code (compiler, C emitter, C runtime), with new code
in two of the three places, so the differential tests against real Lean are part of the trust
argument, not a nicety.

The policy applies to every declaration of a block that has a source range:

| Rejected | Why |
| --- | --- |
| `sorry` | not a proof |
| any axiom except `propext`, `Classical.choice`, `Quot.sound` | not a proof |
| `native_decide`, `bv_decide` | trust the compiler; opt-in planned |
| `unsafe`, `@[implemented_by]` | what runs is not what the proofs are about |
| `@[extern]`, `@[init]` | nothing to translate |

`partial def` is accepted: it runs as written and nothing can be proved about it. A block can
run arbitrary code at build time (`#eval`), as any proc macro can. Lean's bundled `leanchecker`
could replay a block through the kernel as a paranoid mode; not planned yet.

## Toolchain

Pinned to one release. The build script of `inlean-codegen` resolves, in order:
`INLEAN_LEAN_TOOLCHAIN`, the elan toolchain directory of the pinned release, the download cache.
The download is the official archive from Lean's GitHub release, checked against the SHA-256
that GitHub publishes for the asset (a table in the build script). It uses the system's `curl`
and `tar` to keep build dependencies at zero: the `.tar.zst` when `zstd` is installed, otherwise
the `.zip` with `unzip`. The archive is unpacked into a scratch directory and renamed into place,
under a lock directory so that concurrent builds download once. `INLEAN_OFFLINE`, cargo's offline
mode and docs.rs forbid the download. Static libraries, the bundled LLVM and `.ilean` files are
not unpacked: 2.3 GB on disk instead of 3.2 GB.

## Milestones

0. Spike. **Done.**
1. Scalar functions end to end, error mapping, cache. **Done.**
2. Theorems checked, trust policy. **Done.**
3. Toolchain download and pruning. **Done on macOS ARM64**; to run on Linux and x86-64. Then the
   `trust-compiler` opt-in, and warnings through rustc instead of stderr.
4. Committed cache: read from `<crate>/.inlean/`, write with `INLEAN_VENDOR=1`, verify in CI.
5. Decision: adopt `lungo-runtime`, or write the runtime. Then objects: `Nat`, structures,
   inductive types, closures, arrays, strings, and the standard library functions a block reaches.
6. `String`, array and structure arguments and results on exports.
7. A native driver (compiled once per toolchain) to cut the 1.2 s per uncached block to about
   0.3 s.

## Known gaps in what is built

- Non-tail recursion, mutual recursion included, stays recursion: a deep call chain overflows
  the Rust stack. Lean's native code has the same limit but detects it.
- Warnings from Lean are printed to stderr and are not attached to a span.
- Greek identifiers in the token form trigger rustc's `mixed_script_confusables` lint.
- The rust-analyzer path (cache only) is written from rust-analyzer's source and documentation;
  it has not been run inside an editor.

## Open decisions

1. The name: `inlean`, or another.
2. Runtime: build or adopt (milestone 5).
3. Visibility of exports. Now: `pub` in the enclosing module, so a private module keeps them
   private. Alternative: a visibility prefix in the macro input.
4. Lean's `panic!`: Lean prints a message and continues with a default value. For the intended
   uses a Rust panic is the safer behaviour; it differs from the oracle only on stderr.
5. `Send`/`Sync` of object wrappers: Lean's scheme (non-atomic counts, objects marked shared when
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
- Unstable in proc macros as of rustc 1.100: `Span::join`, `Literal::subspan`, `Diagnostic`,
  tracked paths. Hence token-range spans via a spanned `compile_error!`, and `include_bytes!` to
  track `lean_file!` inputs.

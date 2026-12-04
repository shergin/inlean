# inlean

Write Lean 4 inside a Rust source file and call the result as an ordinary Rust function.

```rust
inlean::lean! {
    @[export saturating_double]
    def saturatingDouble (x : UInt32) : UInt32 :=
      if x <= 2147483647 then 2 * x else 4294967295

    theorem saturatingDouble_max : saturatingDouble 4294967295 = 4294967295 := by decide
}

fn main() {
    println!("{}", saturating_double(21));            // 42
    println!("{}", saturating_double(3_000_000_000)); // 4294967295
}
```

`lean!` is a proc macro. At compile time it runs the real `lean` binary on the block. Lean
checks the block, proofs included. The macro then translates Lean's compiler output for the
exported functions into Rust. `@[export saturating_double]` is Lean's attribute for giving a
function a stable external name; here that name becomes the Rust function. Nothing of Lean is
linked into your program: the result is plain Rust that calls a small runtime crate.

The goal is seamless use of Lean from a Rust program: Lean code is built by cargo with the rest
of the application, and its values appear as Rust types. Running existing Lean programs is not
the goal. This is an early prototype, and the name is provisional. The design, status and
limits are described in detail in [DESIGN.md](DESIGN.md).

## Using it

The crate is not published. Depend on it by path, for example
`inlean = { path = "../inlean/crates/inlean" }`. It needs Rust 1.88 or later and a macOS or
Linux build host, x86-64 or ARM64. Only macOS ARM64 has been run so far.

## What happens when you build

The macro needs Lean 4.36.0, exactly that release. The first build looks for it in the
directory named by `INLEAN_LEAN_TOOLCHAIN`, then in elan (Lean's toolchain manager), then in
inlean's own cache directory, where it downloads the official release archive from GitHub.

The download is 638 MB and takes 2.3 GB on disk; on a fast connection it takes about a minute
(measured on macOS ARM64). The archive is checked against its published SHA-256 before it is
unpacked. It happens once per machine, not per project. To avoid it, install the toolchain with
`elan toolchain install leanprover/lean4:v4.36.0` or point `INLEAN_LEAN_TOOLCHAIN` at one you
have. To forbid it, set `INLEAN_OFFLINE=1`; cargo's offline mode forbids it too.

After that, each block that Lean has not seen costs about 1.2 s of build time. Results are
cached by the block's text, so an unchanged block costs nothing on rebuild. Under
rust-analyzer the macro never runs Lean. It answers from the cache, so a new block resolves in
the editor after the first `cargo check`.

## What works today

Inside a block, Lean code may use `Nat` and `Int` (arbitrary precision), strings, arrays,
lists, structures, `Option`, closures, `for` loops, float literals and the usual math
functions, along with recursion, `match`, `where` clauses and helper functions. A block over
fixed-width scalars only expands to safe Rust. Any other block expands to `unsafe` functions
over inlean's own object runtime, behind safe wrappers.

Exported functions are `pub` in the Rust module where the macro is used. Each block is its own
Lean file: blocks do not see each other's definitions. These types can cross the boundary:

| Lean | Rust parameter | Rust result |
| --- | --- | --- |
| `UIntN`, `IntN`, `USize`, `ISize` | `uN`, `iN`, `usize`, `isize` | same |
| `Bool`, `Char`, `Float`, `Float32` | `bool`, `char`, `f64`, `f32` | same |
| `Nat` | `impl Into<Nat>` (an unsigned integer, `Nat` or `&Nat`) | `inlean::Nat` |
| `String` | `&str` | `String` |
| `Array α` | `&[T]` | `Vec<T>` |
| `Option α` | `Option<T>` | `Option<T>` |
| `α × β` | `(A, B)` | `(A, B)` |

Nested types use the result form, so `Array String` is `&[String]`. Values are copied in and
out. `inlean::Nat` converts to integer types with `TryFrom`, prints, parses, compares and
hashes. It is not `Send`.

```rust
inlean::lean!(r#"
@[export repeat_word]
def repeatWord (word : String) (n : Nat) : String :=
  " ".intercalate (List.replicate n word)

@[export lengths]
def lengths (words : Array String) : Array Nat :=
  words.map String.length

@[export longest]
def longest (words : Array String) : Option (Nat × String) :=
  words.foldl (init := none) fun best w =>
    match best with
    | some (n, _) => if w.length > n then some (w.length, w) else best
    | none => some (w.length, w)
"#);

fn main() {
    let words = vec!["ab".to_string(), "λean".to_string(), "c".to_string()];
    println!("{}", repeat_word("ho", 3u32));    // ho ho ho
    println!("{:?}", lengths(&words));          // [2, 4, 1]
    if let Some((n, w)) = longest(&words) {
        println!("{w} has {n} characters");     // λean has 4 characters
    }
}
```

Differences from Lean: `panic!` and an out-of-bounds `arr[i]!` panic in Rust, where Lean prints
a message and continues. Lean rejects `@&` (borrowed) parameters on exports.

Not yet at the boundary: your own structures and inductive types, `Int`, `List`, `ByteArray`.
Not yet inside a block: `Std.HashMap`, `ByteArray`, thunks, `Float.toString`, IO. A block that
reaches a missing runtime primitive fails to compile and names it. An unsupported type at the
boundary fails like this:

```
error: `negate` takes `x : Int`, a type that cannot cross into Rust yet (supported: the fixed-width integers, Bool, Char, Float, Float32, Nat, String, and Array, Option and pairs of these)
 --> src/main.rs:3:9
  |
3 |     def negate (x : Int) : Int := -x
  |         ^^^^^^
```

## Three ways to write a block

| Form | Use it for |
| --- | --- |
| `lean! { ... }` | short definitions in plain ASCII |
| `lean!(r#" ... "#)` | anything with Unicode (`∀`, `≤`, `⟨⟩`) or primes (`x'`) |
| `lean_file!("src/x.lean")` | real proofs |

The token form must lex as Rust. Unicode operators, primes in names, `//`, backslash and
backtick do not, and `·` for proof bullets must be written `.`. The raw string form, used in
the example above, has none of these limits.

For anything longer, keep the Lean in its own file. A `.lean` file gets Lean's own editor
support (goals, hovers, errors as you type) if a `lean-toolchain` file containing
`leanprover/lean4:v4.36.0` sits in or above its directory. The path is relative to the crate's
`Cargo.toml`, and the crate is rebuilt when the file changes. For example,
`inlean::lean_file!("src/popcount.lean")` with this file proves a bit trick on all 256 inputs:

```lean
@[export popcount8]
def popcount8 (x : UInt8) : UInt8 :=
  let a := x - (x >>> 1 &&& (0x55 : UInt8))
  let b := (a &&& (0x33 : UInt8)) + (a >>> 2 &&& (0x33 : UInt8))
  b + (b >>> 4) &&& (0x0F : UInt8)

def bit (x i : UInt8) : UInt8 := x >>> i &&& 1
def popcountSlow (x : UInt8) : UInt8 :=
  bit x 0 + bit x 1 + bit x 2 + bit x 3 + bit x 4 + bit x 5 + bit x 6 + bit x 7

theorem popcount8_correct : ∀ x : UInt8, popcount8 x = popcountSlow x := by decide +kernel
```

## What fails the build

- any error Lean reports, including a proof that does not go through;
- `sorry` (Lean's placeholder for a missing proof);
- any axiom other than Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`);
- `native_decide` and `bv_decide`, which trust compiled code instead of the kernel;
- `unsafe`, `@[implemented_by]` and `@[extern]`.

Errors point at the Lean code in your Rust file. A `sorry` left in the first example prints:

```
error: `saturatingDouble_max` depends on `sorry`
 --> src/main.rs:6:13
  |
6 |     theorem saturatingDouble_max : saturatingDouble 4294967295 = 4294967295 := sorry
  |             ^^^^^^^^^^^^^^^^^^^^
```

## What "proved" means here

A theorem in a block is a theorem about the Lean definition. The Rust that runs is produced from
that definition by Lean's compiler, by this crate's translator, and by its runtime. None of the
three is verified. Differential tests cover that step: the suite compares the generated code
with real Lean on roughly 35,000 results, including big-number arithmetic and string positions,
and checks that calls leave no live objects behind. This is the same shape of trust as Lean's
own native code, which goes through Lean's compiler, a C emitter and a C runtime. Details are
in [DESIGN.md](DESIGN.md#trust).

## Environment variables

| Variable | Effect |
| --- | --- |
| `INLEAN_LEAN_TOOLCHAIN` | Use the Lean 4.36.0 toolchain in this directory. |
| `INLEAN_OFFLINE` | Never download Lean. |
| `INLEAN_CACHE_DIR` | Where results and the downloaded toolchain are kept. Default: `~/Library/Caches/inlean` on macOS, `$XDG_CACHE_HOME/inlean` or `~/.cache/inlean` elsewhere. |
| `INLEAN_TIMEOUT` | Seconds Lean may take on one block before the build fails. Default: 300. |

## License

MIT OR Apache-2.0.

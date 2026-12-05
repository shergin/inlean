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
the goal. This is an early prototype. The five
[principles](https://github.com/shergin/inlean/blob/main/docs/principles/README.md) say what a
user gets and decide trade-offs; the design, status and limits are described in detail in
[DESIGN.md](https://github.com/shergin/inlean/blob/main/DESIGN.md).

## Using it and building

Add it from crates.io with `cargo add inlean`, or with `inlean = "0.1"` under `[dependencies]`
in `Cargo.toml`. It needs Rust 1.88 or later and a macOS or Linux build host, x86-64 or ARM64.
CI tests it on macOS ARM64 and Linux x86-64; macOS x86-64 and Linux ARM64 have not been run.

Lean is needed by the author of a block, not by everyone who builds it: a crate that commits
its results (see [Committed results](#committed-results)) builds with no Lean at all. The
macro looks for Lean only when a block has to run it: when the block has no committed result
and no result in the local cache. It needs Lean 4.36.0, exactly that release, and looks in the
directory named by `INLEAN_LEAN_TOOLCHAIN`, then in elan (Lean's toolchain manager), then in
inlean's own cache directory. If none has it, the macro downloads the official release archive
from GitHub into the cache directory, and says so on stderr first. The download is 638 MB and
takes 2.3 GB on disk; on a fast connection it takes about a minute (measured on macOS ARM64).
The archive is checked against its published SHA-256 before it is unpacked. It happens once
per machine. To avoid it, install the toolchain with
`elan toolchain install leanprover/lean4:v4.36.0` or point `INLEAN_LEAN_TOOLCHAIN` at one. To
forbid it, set `INLEAN_OFFLINE=1` or `CARGO_NET_OFFLINE=true`; cargo's `--offline` flag alone
does not reach the macro. A block that needs Lean then fails with an error that says how to
install it.

After that, each block that Lean has not seen costs about 1.2 s of build time. Results are
cached by the block's text, so an unchanged block costs nothing on rebuild. Under
rust-analyzer the macro never runs Lean. It answers from the cache, so a new block resolves in
the editor after the first `cargo check`.

## What works today

Inside a block, Lean code may use `Nat` and `Int` (arbitrary precision), strings, arrays,
lists, byte arrays, `Std.HashMap` and `Std.HashSet` (Lean's own implementation), structures,
`Option`, closures, `for` loops, float literals and the usual math functions, along with
recursion, `match`, `where` clauses and helper functions. A block over
fixed-width scalars only expands to safe Rust. Any other block expands to `unsafe` functions
over inlean's own object runtime, behind safe wrappers.

Exported functions are `pub` in the Rust module where the macro is used. Each block is its own
Lean file: blocks do not see each other's definitions. Values cross the boundary as the types
Rust programs already use:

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
| a primitive type the crate names in `Cargo.toml` (see [Your own types](#your-own-types)) | `impl Pass<T>` | `T` |
| an opaque type of the block that the crate names in `Cargo.toml` (see [Opaque types](#opaque-types)) | `impl Pass<T>`, `T` the named Rust type | `T` |

Nested types use the result form, so `Array (Option String)` is `Vec<Option<String>>`. Lean
names the error type of `Except` first, Rust last: `Except String Unit` is `Result<(), String>`.

`impl Pass<T>` takes the value or a reference to it. A value of type `T` moves into Lean; a
`&T` is copied, and the caller keeps its value. It also takes a `Box<T>`, a `&Box<T>`, a
`&Rc<T>`, a `&Arc<T>` or a `Cow<T>`. For `String` it takes a `&str` or a `Cow<str>`, and for
`Vec<E>` a `&[E]`, a `&[E; N]`, an `[E; N]` or a `Cow<[E]>`. So `f("text")`, `f(&words)`,
`f(&[a, b])` and `f(&job)` all work. These forms apply to the argument as a whole, not to what
it contains: an array of `&str` is not a `Vec<String>`, and is passed as
`["a", "b"].map(String::from)`.

A `String`, `Vec<u8>` or `Vec<f64>` given by value becomes Lean's string or array without a
copy, also inside a `Vec`, an `Option`, a tuple, a `Result` or a generated type. A result is
taken apart the way Lean's own compiled code does it: what nothing else in Lean refers to is
moved out, and the rest is copied. A string passed by value that Lean returns unchanged comes
back in the same buffer. An array or list itself is rebuilt element by element in both
directions, and a map or set is rebuilt through Lean's own constructors on each crossing. A
`Vec` of 16 strings of 32 bytes goes into Lean and back in about 400 ns by value and 625 ns as
a slice, on an Apple M1 Pro;
[DESIGN.md](https://github.com/shergin/inlean/blob/main/DESIGN.md#cost-of-a-crossing) has the
measurements.

`inlean::Nat` and `inlean::Int` accept any unsigned or signed integer, convert back with
`TryFrom`, and print, parse, compare and hash. They are not `Send`. A `Nat` also converts from
and to 64-bit limbs, least significant first: `Nat::from_limbs(&[u64])`, `nat.to_limbs()`,
`Nat::from([u64; N])`, and `<[u64; N]>::try_from(&nat)`, which fails with `TooLarge` when the
number needs more limbs.

`BitVec` widths other than these are rejected at compile time: a Rust integer or limb array
of another width would have bit patterns that no such bit vector has. `BitVec 256` is
`[u64; 4]`, and it crosses by value in both directions, also inside an `Option`, an array, a
pair, a generated type or a map.

```rust
inlean::lean!(r#"
import Std.Data.HashMap

@[export word_counts]
def wordCounts (words : List String) : Std.HashMap String Nat :=
  words.foldl (fun m w => m.insert w (m.getD w 0 + 1)) {}

@[export xor_bytes]
def xorBytes (data : ByteArray) (key : UInt8) : ByteArray := Id.run do
  let mut out := data
  for i in [0:data.size] do
    out := out.set! i (data.get! i ^^^ key)
  return out
"#);

fn main() {
    let words = ["to", "be", "or", "not", "to", "be"].map(String::from);
    let counts = word_counts(words);                    // the strings are moved in
    println!("{}", counts["to"]);                       // 2
    let secret = xor_bytes(b"hello".to_vec(), 0x2a);    // the Vec is moved in
    println!("{:?}", xor_bytes(secret, 0x2a));          // [104, 101, 108, 108, 111]
}
```

A `structure` declared in the block becomes a `pub struct` with public fields; any other
inductive type (a type defined by its constructors) becomes a `pub enum` with named-field
variants. Fields and parameter names are `snake_case`, variants `UpperCamelCase`. The types
derive `Clone`, `Debug` and `PartialEq`, and also `Eq` and `Hash` when they hold no float and
no map, so they can be map keys. They keep Lean's doc comments and use `Box` where a type
contains itself. Type parameters make them generic: `structure Pair (α β : Type)` is
`Pair<T0, T1>`, and `Pair Nat String` in a signature is `Pair<Nat, String>`. A type that Lean
passes as a plain number crosses as that number, with no allocation: an enumeration (an
inductive type whose constructors have no fields, such as `Priority` below) and a structure
that Lean represents as its one field, such as a structure of one `UInt64`.

```rust
inlean::lean!(r#"
inductive Priority where
  | low | high

/-- A job in a queue. -/
structure Job where
  title : String
  priority : Priority
  minutes : UInt32

inductive Tree (α : Type) where
  | leaf
  | node (left : Tree α) (value : α) (right : Tree α)

def Tree.insert (t : Tree UInt32) (x : UInt32) : Tree UInt32 :=
  match t with
  | .leaf => .node .leaf x .leaf
  | .node l v r => if x < v then .node (l.insert x) v r else .node l v (r.insert x)

@[export by_minutes]
def byMinutes (js : Array Job) : Tree UInt32 :=
  js.foldl (fun t j => t.insert j.minutes) .leaf

inductive ParseError where
  | empty
  | badChar (pos : Nat) (c : Char)

@[export parse_nat]
def parseNat (s : String) : Except ParseError Nat := do
  if s.isEmpty then throw .empty
  let mut n := 0
  for c in s.toList, i in [0:s.length] do
    if !c.isDigit then throw (.badChar i c)
    n := n * 10 + (c.toNat - '0'.toNat)
  return n
"#);

fn main() {
    let job = Job { title: "backup".into(), priority: Priority::High, minutes: 90 };
    match by_minutes([job.clone(), Job { minutes: 30, ..job }]) {
        Tree::Node { left, value, .. } => println!("root {value}, left {left:?}"),
        Tree::Leaf => println!("empty"),
    }
    if let Err(ParseError::BadChar { pos, c }) = parse_nat("12x") {
        println!("{c:?} at {pos}"); // 'x' at 2
    }
}
```

### Your own types

A crate can have a type of its own choosing stand for a Lean type everywhere: in signatures
and in the fields of generated types. The type may come from another crate. Fixed-width
integer libraries such as `ruint`, `primitive-types` or `ethnum` keep their words as `u64` or
`u128` limbs, so a 256-bit integer of one of them can be `BitVec 256` with a copy of four
limbs each way. Implement `inlean::Primitive` on a marker type of the crate, which keeps the
orphan rule out of the way. `Lean` is the type inlean uses by default, `Rust` the one wanted:

```rust
pub struct U256Primitive;

impl inlean::Primitive for U256Primitive {
    type Lean = [u64; 4];
    type Rust = ruint::aliases::U256;
    fn to_lean(value: &Self::Rust) -> [u64; 4] { *value.as_limbs() }
    fn from_lean(limbs: [u64; 4]) -> Self::Rust { ruint::aliases::U256::from_limbs(limbs) }
}

inlean::lean! {
    @[export amount_out]
    def amountOut (amountIn reserveIn reserveOut : BitVec 256) : Option (BitVec 256) :=
      let a := amountIn.toNat * 997
      let n := a * reserveOut.toNat
      let d := reserveIn.toNat * 1000 + a
      if d == 0 || n >= 2 ^ 256 || d >= 2 ^ 256 then none else some (BitVec.ofNat 256 (n / d))
}

// amount_out(U256::from(1000u64), &reserve_in, reserve_out) is an Option<U256>
```

Then name the marker in `Cargo.toml`:

```toml
[package.metadata.inlean.types]
"BitVec 256" = "crate::U256Primitive"
```

The key is the Lean type as written once abbreviations are unfolded, so `abbrev U256 :=
BitVec 256` is matched by `"BitVec 256"`. The path starts with `crate::` or `::`. A parameter
of a primitive type is `impl Pass<T>` like any other, so it takes the value or a reference to
it; a result or a field is the type itself. A generated type with a field of such a type
derives only `Clone`, `Debug` and `PartialEq`, since nothing more is known about the foreign
type. The same works for other Lean types: a primitive with `type Lean = inlean::Nat` can make
`Nat` a 512-bit integer through `Nat::from_limbs` and `<[u64; 8]>::try_from`.

`to_lean` converts a value the caller keeps. A value that is given up goes through
`into_lean(value: Self::Rust) -> Self::Lean`, which by default calls `to_lean`. Implement it
when the value owns something that can move, such as a buffer: a primitive for `String` whose
`Rust` type wraps a `String` can hand that `String` over. Either way the `Lean` value then
moves into Lean without a second copy. The functions must be total, and a value that goes to
Lean and comes back must be the same value: a proof about the Lean function covers every value
of its Lean types, and it says something about the Rust type only if every Rust value is one
of them.

A primitive for a type that Lean passes as a plain number, such as `UInt64` or a structure of
one `UInt64`, crosses as that number and costs what the number costs.

Crossing costs one copy of the limbs, and no allocation for a value below 2^63. Inside Lean a
`BitVec` is a natural number, so an operation on a value of 2^63 or more makes a heap object:
the function above takes about 235 ns per call, against 31 ns for the same formula written
with checked `ruint` operations. The function is written over `Nat` because that is the
plain way to say it with `BitVec`.

### Opaque types

A Rust value that Lean only carries, such as a handle, a parsed URL or an `Arc` of the
program's state, crosses as an opaque type. Declare the type in the block with Lean's
`opaque`, and name its Rust type in `Cargo.toml`. No trait is implemented and no conversion is
written.

```rust
#[derive(Clone, Debug, PartialEq)]
pub struct Url(String);

inlean::lean!(r#"
opaque Url : Type

structure Route where
  url : Url
  weight : UInt32

@[export pick]
def pick (a b : Url) (first : Bool) : Url := if first then a else b

@[export heaviest]
def heaviest (routes : Array Route) : Option Url :=
  (routes.foldl (fun (best : Option Route) r =>
    match best with
    | none => some r
    | some b => if r.weight > b.weight then some r else some b) none).map (fun r => r.url)
"#);

fn main() {
    let a = Url("https://a.example".into());
    let a = pick(a, Url("https://b.example".into()), true); // the same value, not a clone
    let routes = vec![
        Route { url: a, weight: 1 },
        Route { url: Url("https://c.example".into()), weight: 9 },
    ];
    println!("{:?}", heaviest(&routes)); // Some(Url("https://c.example"))
}
```

```toml
[package.metadata.inlean.opaque]
"Url" = "crate::Url"
```

The key is the name of the Lean type, the value the path of the Rust type, starting with
`crate::` or `::`. A generic type is named through a type alias of the crate: with
`pub type SharedConfig = Arc<Config>;`, write `"Config" = "crate::SharedConfig"`. A parameter
of an opaque type is `impl Pass<T>` like any other; a result, an element or a field is `T`
itself. A structure of the block may have a field of an opaque type, and its Rust struct gets
a field of the Rust type.

Nothing is converted: the Rust value itself sits in a Lean object. A value given by value moves
in, and comes back out as the same value, with no clone; a value given by reference is cloned.
The cost is one small object each way. The object holds the value itself, so a large value is
copied into the object and back; it belongs in a `Box`, an `Rc` or an `Arc`. A value that Lean
holds in two places comes out as one moved value and one clone. When Lean gives up the last
reference to a value it does not return, the Rust value is dropped there.

The Rust type must be `Clone` and `'static`. Lean may hold one value in several places, and
each becomes a Rust value of its own; a type that cannot or should not be cloned goes in an
`Rc` or an `Arc`. As a field of a generated struct or enum it must also be `Debug` and
`PartialEq`, which the generated type derives; such a type does not derive `Eq` or `Hash`, and
an opaque type cannot be a map key.

This adds nothing to what is trusted. Lean has no way to look inside a value of a type
declared `opaque Name : Type`, and no way to make one, so compiled code only passes the value
on, shares it and gives it up. A theorem about a function over `Url` therefore holds for every
Rust `Url`. The build fails, and says what to change, when an opaque type in an exported
signature or a field of a generated type has no Rust type in `Cargo.toml`, and when
`Cargo.toml` names a Rust type for a type there that is not opaque. A Rust type that is not
`Clone` is reported by rustc at the macro.

Limits: the type must be declared in the block, without parameters (`opaque Handle (α : Type)
: Type` cannot cross). Since nothing can make a value in Lean, the type has no `Inhabited`
instance: `xs[i]!` and `get!` over such values are Lean errors, and `xs[i]?` or a `match` is
used instead. Lean cannot compare, hash or print an opaque value.

Differences from Lean: `panic!` and an out-of-bounds `arr[i]!` panic in Rust, where Lean prints
a message and continues. Lean rejects `@&` (borrowed) parameters on exports. Not yet at the
boundary: types with parameters that are not types (`Vec3 (n : Nat)`), indexed types, types
with a parameter no field uses, types with a proof as a field (the build fails and names
the field), and opaque types with parameters. Not yet inside a block: thunks, `Float.toString`,
IO. A block that reaches a missing runtime primitive fails to compile and names it. An
unsupported boundary type fails like this:

```
error: `force` takes `t : Thunk UInt32`, a type that cannot cross into Rust yet (supported: the fixed-width integers, Bool, Char, Float, Float32, Nat, Int, String, BitVec of 8, 16, 32 or a multiple of 64 bits, structures and inductive types of the block, ByteArray, FloatArray, Std.HashMap, Std.HashSet, opaque types that Cargo.toml gives a Rust type, and Array, List, Option, Except and pairs of these)
 --> src/main.rs:3:9
  |
3 |     def force (t : Thunk UInt32) : UInt32 := t.get
  |         ^^^^^
```

## Three ways to write a block

| Form | Use it for |
| --- | --- |
| `lean! { ... }` | short definitions in plain ASCII |
| `lean!(r#" ... "#)` | anything with Unicode (`∀`, `≤`, `⟨⟩`) or primes (`x'`) |
| `lean_file!("src/x.lean")` | real proofs |

The token form must lex as Rust. Unicode operators, primes in names, `//`, backslash and
backtick do not, and `·` for proof bullets must be written `.`. The raw string form, used in
the example above, has none of these limits. For anything longer, keep the Lean in its own
file. A `.lean` file gets Lean's own editor support (goals, hovers, errors as you type) if a
`lean-toolchain` file containing `leanprover/lean4:v4.36.0` sits in or above its directory.
The path is relative to the crate's `Cargo.toml`, and the crate is rebuilt when the file
changes: `inlean::lean_file!("src/proofs.lean")`.

## What fails the build

Any error Lean reports, including a proof that does not go through; `sorry` (Lean's placeholder
for a missing proof); any axiom other than Lean's standard three (`propext`, `Classical.choice`,
`Quot.sound`); `native_decide` and `bv_decide`, which trust compiled code instead of the kernel;
`unsafe`, `@[implemented_by]` and `@[extern]`.

`native_decide` and `bv_decide` prove a claim by running compiled code, so a proof that uses
them trusts Lean's compiler, not only its kernel. That is why accepting them is an opt-in, made
per crate and visible in review: `trust-compiler = true` under `[package.metadata.inlean]` in
the crate's `Cargo.toml`.

Errors point at the Lean code in your Rust file. A `sorry` left in the first example prints:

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
translator and runtime, and the conversions at the boundary
([principle 3](https://github.com/shergin/inlean/blob/main/docs/principles/3-what-you-proved-is-what-runs.md)).
Differential tests cover that step: the suite compares the generated code with real Lean on
roughly 35,000 results, including big-number arithmetic and string positions, and checks that
calls leave no live objects behind. This is the same shape of trust as Lean's own native code,
which goes through Lean's compiler, a C emitter and a C runtime.

## Committed results

What Lean says about a block depends only on the block's text and the Lean release. A crate can
keep those results in `.inlean/`, next to its `Cargo.toml`, and commit them:

```
INLEAN_VENDOR=1 cargo build       # write every block's result to .inlean/
INLEAN_VENDOR=check cargo build   # fail if a result is missing or differs from Lean's (for CI)
```

By default a committed result is used when there is one; otherwise the local cache, otherwise
Lean. With `.inlean/` committed, building the crate, or anything that depends on it, needs no
Lean and downloads nothing: not for downstream users, not on docs.rs, not offline. The author
runs `INLEAN_VENDOR=1` before committing and CI runs `INLEAN_VENDOR=check`, so a committed result
is never older than its block
([principle 5](https://github.com/shergin/inlean/blob/main/docs/principles/5-lean-stays-out.md)).
Stale files are not removed; to start clean, delete the directory and write it again.

A crate published to crates.io has to carry `.inlean/` in its package. Cargo leaves the
directory out when the crate is not in a git repository, since it then skips directories whose
names start with a dot, and when the crate has an `include` list that does not name it.
Packaging does not notice: the verification build of `cargo package` and `cargo publish` finds
the missing results in the author's local cache. Check that `cargo package --list` lists the
files in `.inlean/`, or run `INLEAN_VENDOR=check cargo package`, which fails if a block's
result is missing from the package.

## Environment variables

| Variable | Effect |
| --- | --- |
| `INLEAN_LEAN_TOOLCHAIN` | Use the Lean 4.36.0 toolchain in this directory. |
| `INLEAN_OFFLINE` | Never download Lean. |
| `INLEAN_CACHE_DIR` | Where results and the downloaded toolchain are kept. Default: `~/Library/Caches/inlean` on macOS, `$XDG_CACHE_HOME/inlean` or `~/.cache/inlean` elsewhere. |
| `INLEAN_VENDOR` | `1`: write results to `.inlean/`; `check`: fail if a committed result is missing or stale. |
| `INLEAN_TIMEOUT` | Seconds Lean may take on one block before the build fails. Default: 300. |

## License

MIT OR Apache-2.0. `inlean-runtime` contains functions ported from the runtime of Lean 4
(`lean.h`), which is under the Apache License 2.0; see its
[NOTICE](https://github.com/shergin/inlean/blob/main/crates/inlean-runtime/NOTICE).

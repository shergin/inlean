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
| `BitVec w`, `Inlean.UInt w`, w = 8, 16, 32, 64, 128 | `u8`, `u16`, `u32`, `u64`, `u128` | same |
| `BitVec w`, `Inlean.UInt w`, w any other multiple of 64 | `[u64; w/64]`, least significant limb first | same |
| `String` | `impl Into<String>`: a `&str`, or a `String` that is moved in | `String` |
| `ByteArray`, `FloatArray` | `impl Into<Vec<u8>>`, `impl Into<Vec<f64>>`: a slice, or a `Vec` that is moved in | `Vec<u8>`, `Vec<f64>` |
| `Array α`, `List α` | `&[T]` | `Vec<T>` |
| `Option α` | `Option<T>` | `Option<T>` |
| `α × β` | `(A, B)` | `(A, B)` |
| `Except ε α` | `Result<T, E>` | `Result<T, E>` |
| `Std.HashMap κ α`, `Inlean.Map κ α`, `Std.HashSet κ` | `&HashMap<K, V>`, `&HashSet<K>` | `HashMap<K, V>`, `HashSet<K>` |
| a structure or inductive type of the block | `&` a generated Rust struct or enum | the generated type |
| a primitive type the crate names in `Cargo.toml` (see [Your own types](#your-own-types)) | `impl Borrow<T>`: the value or a reference | `T` |

Nested types use the result form, so `Array String` is `&[String]`. Lean names the error type
of `Except` first, Rust last: `Except String Unit` is `Result<(), String>`. A `String` or `Vec`
passed by value is moved in without a copy, and a result is moved out when nothing in Lean
still refers to it. Arrays and lists are converted element by element; a map or set is rebuilt
through Lean's own constructors on each crossing. `inlean::Nat` and `inlean::Int` accept any
unsigned or signed integer, convert back with `TryFrom`, and print, parse, compare and hash.
They are not `Send`. A `Nat` also converts from and to 64-bit limbs, least significant first:
`Nat::from_limbs(&[u64])`, `nat.to_limbs()`, `Nat::from([u64; N])`, and
`<[u64; N]>::try_from(&nat)`, which fails with `TooLarge` when the number needs more limbs.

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
    let counts = word_counts(&words);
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
`Pair<T0, T1>`, and `Pair Nat String` in a signature is `Pair<Nat, String>`.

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
    match by_minutes(&[job.clone(), Job { minutes: 30, ..job }]) {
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
BitVec 256` is matched by `"BitVec 256"`, and an `Inlean.UInt 256` needs its own entry
(see the next section). The path starts with `crate::` or `::`. A parameter
of a primitive type takes the value or a reference to it; a result or a field is the type
itself. A generated type with a field of such a type derives only `Clone`, `Debug` and `PartialEq`,
since nothing more is known about the foreign type. The same works for other Lean types: a
primitive with `type Lean = inlean::Nat` can make `Nat` a 512-bit integer through
`Nat::from_limbs` and `<[u64; 8]>::try_from`.

Crossing costs one copy of the limbs, and no allocation for a value below 2^63. Inside Lean a
`BitVec` is a natural number, so an operation on a value of 2^63 or more makes a heap object:
the function above takes about 235 ns per call, against 31 ns for the same formula written
with checked `ruint` operations. The function is written over `Nat` because that is the
plain way to say it with `BitVec`; the next section has the type to compute with.

### Integers of any width

`Inlean.UInt w`, from `import Inlean`, is an unsigned integer of `w` bits, with `UInt128`,
`UInt256` and `UInt512` as abbreviations. It is a structure over `BitVec w`, and every
operation is defined by the `BitVec` operation of the same meaning, so
`(a + b).toBitVec = a.toBitVec + b.toBitVec` holds by `rfl`, and `BitVec` lemmas and tactics
apply after rewriting with the `toBitVec_*` simp lemmas. Compiled code does not run those
definitions: every operation is `@[extern]` and runs inlean's own code on the limbs.

It has `ofNat` and `toNat`; `+ - * / %` modulo 2^w, where division by zero is zero and the
remainder by zero is the dividend, as for `BitVec`; `&&& ||| ^^^ ~~~` and unary minus; `<<<`
and `>>>` by a `Nat`; `resize` to another width; `addOverflow` and `mulOverflow`;
`checkedAdd`, `checkedSub`, `checkedMul` and `checkedDiv`, which return an `Option`; and
`mulDiv a b c`, which is `a * b / c` with the product computed in full, and `none` when `c` is
zero or the quotient does not fit. Comparisons, `DecidableEq` and `Hashable` are those of the
number. Lemmas: `ext`, `eq_of_toNat_eq`, `toNat_lt`, `toNat_ofNat`, `toNat_add`, `toNat_mul`,
`toNat_div`, `toNat_mod`, and `toNat_of_checkedAdd`, `toNat_of_checkedSub`,
`toNat_of_checkedMul` and `toNat_of_mulDiv`, which say that a checked result that exists is
the exact natural-number result.

```rust
inlean::lean!(r#"
    import Inlean
    open Inlean

    @[export amount_out]
    def amountOut (amountIn reserveIn reserveOut : UInt256) : Option UInt256 := do
      let a ← amountIn.checkedMul 997
      let n ← a.checkedMul reserveOut
      let d ← (← reserveIn.checkedMul 1000).checkedAdd a
      n.checkedDiv d

    theorem amountOut_exact {i x y o : UInt256} (h : amountOut i x y = some o) :
        o.toNat = i.toNat * 997 * y.toNat / (x.toNat * 1000 + i.toNat * 997) := by
      simp only [amountOut, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, n, hn, m, hm, d, hd, h⟩ := h
      have ha := UInt.toNat_of_checkedMul ha
      have hn := UInt.toNat_of_checkedMul hn
      have hm := UInt.toNat_of_checkedMul hm
      have hd := UInt.toNat_of_checkedAdd hd
      simp only [UInt.checkedDiv] at h
      split at h
      · contradiction
      · cases h
        rw [UInt.toNat_div, hn, hd, hm, ha]
        rfl
"#);

// with ruint's U256 as the primitive for "Inlean.UInt 256", amount_out(U256::from(1000u64),
// &reserve_in, reserve_out) is an Option<U256>
```

The function is the Solidity original step by step, with checked arithmetic. The theorem says
that whenever it returns a value, that value is the quotient computed on unbounded natural
numbers: no step wrapped.

At the boundary `Inlean.UInt w` is the same Rust type as `BitVec w`. A primitive is declared for
it separately, keyed by the type as written with abbreviations unfolded, so `UInt256` is
matched by `"Inlean.UInt 256" = "crate::U256Primitive"`. Like `Inlean.Map` it is trusted, not
verified: that the native code computes what the definitions say is tested, not proved.
Unlike the map, the definitions are ordinary executable Lean, not a separate model. `#eval`
cannot run it.

It is cheaper than `BitVec` per operation, not close to a native library on a chain of them.
A 256-bit wrapping add through the boundary takes about 46 ns, against 74 ns for `BitVec`.
The function above takes about 252 ns per call, against 235 ns for the `BitVec` version and
31 ns for checked `ruint`: in Lean's compiled code every value wider than 64 bits is a heap
object, so each intermediate result is an allocation, and each checked operation allocates its
`Option` as well. `mulDiv` does a whole `a * b / c` in one native call. The measurements are in
[DESIGN.md](https://github.com/shergin/inlean/blob/main/DESIGN.md).

### Two maps

`Std.HashMap` is Lean's own verified implementation, translated like any other code.
`Inlean.Map`, from `import Inlean`, keeps its entries in a Rust `HashMap`, in insertion order.
It has `insert`, `insertMany`, `get?`, `getD`, `contains`, `erase`, `filter`, `mapValues`,
`modify`, `alter`, `size`, `isEmpty`, `toList`, `toArray`, `keys`, `values`, `fold`, `ofList`,
`ofArray`; `{}` is the empty map. Proofs use lookup lemmas (`get?_insert_self`, `get?_erase_of_ne`,
...) or its model, a list of entries (`toList_*`). It is trusted, not verified: its Rust code is
tested against that model. `#eval` cannot run it. Pick `Std.HashMap` when the map's own code
must be verified, `Inlean.Map` for Rust's map or insertion order. Both cross as `HashMap`.

```rust
inlean::lean!(r#"
import Inlean
open Inlean

@[export first_seen]
def firstSeen (words : Array String) : Array String :=
  (words.foldl (fun (m : Map String Unit) w => m.insert w ()) {}).keys.toArray

theorem first_seen_abc : firstSeen #["b", "a", "b"] = #["b", "a"] := by decide
"#);

// first_seen(&["to", "be", "or", "not", "to", "be"].map(String::from)) is ["to", "be", "or", "not"]
```

Differences from Lean: `panic!` and an out-of-bounds `arr[i]!` panic in Rust, where Lean prints
a message and continues. Lean rejects `@&` (borrowed) parameters on exports. Not yet at the
boundary: types with parameters that are not types (`Vec3 (n : Nat)`), indexed types, types
with a parameter no field uses, and types with a proof as a field (the build fails and names
the field). Not yet inside a block: thunks, `Float.toString`, IO. A block that reaches a
missing runtime primitive fails to compile and names it. An unsupported boundary type fails
like this:

```
error: `force` takes `t : Thunk UInt32`, a type that cannot cross into Rust yet (supported: the fixed-width integers, Bool, Char, Float, Float32, Nat, Int, String, BitVec and Inlean.UInt of 8, 16, 32 or a multiple of 64 bits, structures and inductive types of the block, ByteArray, FloatArray, Std.HashMap, Std.HashSet, Inlean.Map, and Array, List, Option, Except and pairs of these)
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
translator and runtime, and `Inlean.Map` and `Inlean.UInt`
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

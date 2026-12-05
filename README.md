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
recursion, `match`, `where` clauses and helper functions. With `import Inlean` it may also use
Rust's own `Vec`, `VecDeque`, `HashMap` and `HashSet` (see [Collections](#collections)). A
declaration of the block can also be a Rust function of the crate, which the crate trusts to
compute what the declaration says (see [Rust functions in a block](#rust-functions-in-a-block)).
A block over fixed-width scalars only expands to safe Rust. Any other block expands to
`unsafe` functions over inlean's own object runtime, behind safe wrappers.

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
| a structure or inductive type of the block that the crate names in `Cargo.toml` (see [Foreign types](#foreign-types)) | `impl Pass<T>`, `T` the named Rust type | `T` |
| `Inlean.Vec α`, `Inlean.VecDeque α`, `Inlean.HashMap κ α`, `Inlean.HashSet κ` (see [Collections](#collections)) | `impl Pass<Vec<T>>`, `impl Pass<VecDeque<T>>`, `impl Pass<HashMap<K, V>>`, `impl Pass<HashSet<K>>` | `Vec<T>`, `VecDeque<T>`, `HashMap<K, V>`, `HashSet<K>` |
| the same, instantiated `as Arc` | `impl Pass<Arc<Vec<T>>>` and so on | `Arc<Vec<T>>` and so on |

Nested types use the result form, so `Array (Option String)` is `Vec<Option<String>>`. Lean
names the error type of `Except` first, Rust last: `Except String Unit` is `Result<(), String>`.

`impl Pass<T>` takes the value or a reference to it. A value of type `T` moves into Lean. A
`&T` of a converted type is copied; a value that Lean holds unconverted, of an opaque or a
foreign type or a collection of `import Inlean`, is lent for the call instead (see
[Opaque types](#opaque-types)). Either way the caller keeps its value. It also takes a
`Box<T>`, a `&Box<T>`, a `&Rc<T>`, a `&Arc<T>` or a `Cow<T>`. For `String` it takes a `&str`
or a `Cow<str>`, and for `Vec<E>` a `&[E]`, a `&[E; N]`, an `[E; N]` or a `Cow<[E]>`. So
`f("text")`, `f(&words)`, `f(&[a, b])` and `f(&job)` all work. These forms apply to the
argument as a whole, not to what it contains: an array of `&str` is not a `Vec<String>`, and is
passed as `["a", "b"].map(String::from)`.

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
in, and comes back out as the same value, with no clone. A value given by reference, as a `&T`,
a `&Box<T>`, a `&Rc<T>` or a `&Arc<T>`, is lent: for the length of the call Lean has an object
that stands for the caller's value, and nothing is cloned when the call starts. Code that only
reads the value, a trusted function that takes it with `@&` included, reads the caller's own. A
clone is made where Lean needs a value of its own: when the value is passed to a function that
takes it, such as a trusted function without `@&` or an operation that changes a collection,
and when the lent value comes back out of the call, alone or inside the result. Lean never
changes the caller's value or moves out of it. Types that are converted, such as `String`, an
array or a generated struct, are copied from a reference. The cost is one small object each
way. The object holds the value itself, so a large value is copied into the object and back; it
belongs in a `Box`, an `Rc` or an `Arc`. A value that Lean holds in two places comes out as one
moved value and one clone. When Lean gives up the last reference to a value it does not return,
the Rust value is dropped there.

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
`Cargo.toml` names a Rust type under `opaque` for a type that the block does not declare
`opaque`; a structure or inductive type of the block belongs under `foreign` (see
[Foreign types](#foreign-types)). A Rust type that is not `Clone` is reported by rustc at the
macro.

Limits: the type must be declared in the block, without parameters (`opaque Handle (α : Type)
: Type` cannot cross). Since nothing can make a value in Lean, the type has no `Inhabited`
instance: `xs[i]!` and `get!` over such values are Lean errors, and `xs[i]?` or a `match` is
used instead. Lean cannot compare, hash or print an opaque value, unless a Rust function does
it for Lean (see [Rust functions in a block](#rust-functions-in-a-block)); a Rust function can
also make one (see [Foreign types](#foreign-types)).

### Rust functions in a block

A Lean declaration can be bound to a Rust function of the crate, which then runs wherever the
block's code calls the declaration. This is for Rust that the Lean code needs: a function from
a library, a type that is already written in Rust, an operation the machine does in one
instruction. Mark the declaration `@[extern]` and name the function in `Cargo.toml`:

```rust
/// `a * b / c` in 128 bits; `None` when `c` is zero or the quotient needs more than 64 bits.
pub fn mul_div(a: u64, b: u64, c: u64) -> Option<u64> {
    if c == 0 {
        return None;
    }
    u64::try_from(a as u128 * b as u128 / c as u128).ok()
}

pub fn shout(text: &str, times: u8) -> String {
    text.to_ascii_uppercase().repeat(times as usize)
}

inlean::lean!(r#"
def mulDivSpec (a b c : BitVec 64) : Option (BitVec 64) :=
  if c.toNat = 0 ∨ 2 ^ 64 ≤ a.toNat * b.toNat / c.toNat then none
  else some (BitVec.ofNat 64 (a.toNat * b.toNat / c.toNat))

@[extern "mul_div"]
def mulDiv (a b c : BitVec 64) : Option (BitVec 64) := mulDivSpec a b c

@[extern "shout"]
def shout (text : @& String) (times : UInt8) : String :=
  times.toNat.fold (fun _ _ acc => acc ++ text.toUpper) ""

@[export quote]
def quote (amount price scale : BitVec 64) : Option (BitVec 64) := mulDiv amount price scale

@[export loud]
def loud (s : String) : String := shout s 2 ++ "!"

theorem quote_zero (x y : BitVec 64) : quote x y 0 = none := by
  simp [quote, mulDiv, mulDivSpec]
"#);

fn main() {
    println!("{:?}", quote(1 << 40, 1 << 20, 1 << 10)); // Some(1125899906842624)
    println!("{}", loud("ab"));                         // ABAB!
}
```

```toml
[package.metadata.inlean.trusted]
"mulDiv" = "crate::mul_div"
"shout" = "crate::shout"
```

The key is the full name of the Lean declaration, the value the path of the Rust function,
starting with `crate::` or `::`; a method is named like any function, as
`"Counter.incr" = "crate::Counter::incr"`. The string inside `@[extern "..."]` is not used. An
entry for a declaration that no export of the block reaches is ignored, since one table serves
every block of the crate.

The Rust function takes and returns the Rust types of the table above, in their result form:

- A parameter that Lean gives up, the default, arrives as the Rust value: `String`,
  `inlean::Nat`, `Vec<T>`, `u64` for `BitVec 64`, a generated struct, the Rust type of an
  opaque type.
- A parameter that Lean only lends, written `(x : @& T)`, arrives as `&T`: `&String`, so a
  function that takes `&str` works, `&Nat`, `&Vec<u8>` for a `ByteArray`, `&u64` for a
  `BitVec 64`, `&Url` for an opaque type. For a string, a `Nat`, an `Int`, a byte or float
  array and an opaque or foreign type the reference points into the Lean object, and nothing
  is copied. For any other type the value is copied for the length of the call.
- A fixed-width integer, `Bool`, `Char` or float arrives by value, lent or not.
- A proof, such as `(h : k ≠ 0)`, is not passed, and the Rust function has no parameter for
  it. The Lean code that calls the declaration still has to prove it.

The result is the Rust type of the Lean result: `Option<u64>` for `Option (BitVec 64)`. A
declaration without parameters is bound to a function without parameters; when it returns an
object, the function is called once, on first use, and the value is kept for the rest of the
program, as Lean keeps a constant. A bound declaration
can be passed as a function, as in `words.map Token.parse`. A polymorphic declaration cannot be
bound. A Rust function whose signature does not match is a type error from rustc at the macro,
such as "expected `Url`, found `&Url`".

A declaration can be a `def`, as above, or an `opaque` without a body:

```lean
@[extern "url_host"] opaque Url.host (u : @& Url) : String
```

The body of a `def` is the declaration's model. Proofs are about the model, as
`quote_zero` is about `mulDivSpec`, and the Rust function runs. The function is trusted to
return what the model returns, for every argument. It may stop with a panic where the model
would not, since a panic returns nothing; returning a different value is never allowed. An
`opaque` declaration has no model, and a theorem can only use that it is some function, so the
Rust function is trusted to be a function: the same result for the same arguments, and no
effect a caller could observe.

Nothing checks any of this. The crate states it, one line of `Cargo.toml` per declaration, and
the documentation of every exported function says which trusted functions its code can reach,
one line each:

```text
Trusted, not checked: `crate::mul_div` runs for `mulDiv`.
```

Lean itself never runs a bound declaration: `#eval` or `native_decide` over one fails the build
with Lean's "Could not find native implementation of external declaration". The kernel, in
`rfl`, `decide` and `simp`, uses the model.

A trusted function is tested against its model like any other code: write the model as a
definition of its own, as `mulDivSpec` above, export it under another name, and compare the two
from a Rust test.

```lean
@[export mul_div_model]
def mulDivModel (a b c : BitVec 64) : Option (BitVec 64) := mulDivSpec a b c
```

```rust
#[test]
fn mul_div_matches_its_model() {
    for (a, b, c) in [(0, 0, 0), (7, 9, 4), (u64::MAX, 2, 1), (u64::MAX, u64::MAX, u64::MAX)] {
        assert_eq!(mul_div(a, b, c), mul_div_model(a, b, c));
    }
}
```

The model's export is compiled from Lean, so it computes what the proofs are about. This does
not work for a function over a foreign type, whose model no compiled code may use; such a
function is tested in Rust against what its model says.

A panic in a trusted function unwinds through the generated code like any Rust panic. The Lean
objects that the code it unwinds through was holding are leaked, not freed.

### Foreign types

A Rust value can also stand for a structure or inductive type of the block, named under
`[package.metadata.inlean.foreign]`. Lean carries it as it carries an opaque value, and the
type's Lean definition is its model: proofs use the model, and declarations bound to Rust
functions are its operations.

```rust
/// A counter that Lean holds as this Rust value.
#[derive(Clone, Debug, PartialEq)]
pub struct Counter(u64);

impl Counter {
    pub fn zero() -> Counter {
        Counter(0)
    }
    pub fn incr(self) -> Counter {
        Counter(self.0.checked_add(1).expect("counter overflow"))
    }
    pub fn value(&self) -> inlean::Nat {
        inlean::Nat::from(self.0)
    }
}

inlean::lean!(r#"
structure Counter where
  n : Nat

@[extern "counter_zero"] def Counter.zero : Counter := ⟨0⟩
@[extern "counter_incr"] def Counter.incr (c : Counter) : Counter := ⟨c.n + 1⟩
@[extern "counter_value"] def Counter.value (c : @& Counter) : Nat := c.n
instance : Inhabited Counter := ⟨Counter.zero⟩

@[export bump]
def bump (c : Counter) (times : Nat) : Counter := times.fold (fun _ _ acc => acc.incr) c

@[export total]
def total (cs : Array Counter) : Nat := cs.foldl (fun acc c => acc + c.value) 0

theorem incr_value (c : Counter) : c.incr.value = c.value + 1 := rfl
"#);

fn main() {
    println!("{:?}", bump(Counter(40), 2u8));             // Counter(42)
    println!("{}", total(vec![Counter(1), Counter(2)])); // 3
}
```

```toml
[package.metadata.inlean.foreign]
"Counter" = "crate::Counter"

[package.metadata.inlean.trusted]
"Counter.zero" = "crate::Counter::zero"
"Counter.incr" = "crate::Counter::incr"
"Counter.value" = "crate::Counter::value"
```

The key is the name of the Lean type, the value the path of the Rust type, starting with
`crate::` or `::`; a generic type is named through a type alias of the crate. At run time a
`Counter` is a Lean object that holds a `crate::Counter`, exactly as for an opaque type:
nothing is converted, a parameter is `impl Pass<Counter>`, which lends a `&Counter` for the
call, and a result is a `Counter`. `incr_value` is proved about the model, and holds for the
program if the three functions do what their models say. `Counter::incr` checks for overflow
because the model's `Nat` never wraps: it may stop where the model goes on, but it must not
return another number. An `Inhabited` instance made from a bound declaration, as above, lets
`cs[i]!` work.

Each of these rules is a build error when broken:

- No compiled code that an export reaches may build a value of the type or take one apart: a
  constructor, a field access, a `match`, `ctorIdx`, a derived instance that is used
  (`deriving BEq`), a library function specialised to the type (`cs.map (·.n)`). Only the
  bodies of bound declarations, which are never compiled, may. The object holds the Rust value,
  not the model's fields, so such code would read what is not there. The message names the
  export and the declaration:

  ```text
  error: `peeked` looks inside `Counter`, in `peek`; a Rust value stands for a `Counter`, so only a declaration bound to a Rust function (`@[extern]`, listed under `[package.metadata.inlean.trusted]` in Cargo.toml) may build one or take one apart
  ```

- The type takes no parameters, since one Rust type stands for it.
- Lean passes the type as an object. A structure of one scalar field (`structure Meter where
  v : Float`), an enumeration and a structure over `Unit` are passed as numbers, which are
  copied without a reference count: an object in their place would be freed while in use.
- The block defines the type, with `structure` or `inductive`. A name such as `Nat` under
  `foreign` is rejected where a signature uses it, since only a type of the block is one whose
  every use the build can see.
- Each type is in the table for its kind: a type declared `opaque` under `opaque`, a type
  with a definition under `foreign`. The message for a name in the wrong table says which
  table it belongs in.
- A Rust type that a bound declaration returns, alone or inside its result, must be `Sync`.
  Lean computes a closed term, such as `Counter.zero.incr`, once and keeps the value for every
  thread. rustc reports a type that is not, at the macro: "`Rc<()>` cannot be shared between
  threads safely", with the notes "required for `Handle` to implement
  `KeptByLeanForAllThreads`" and "required by a bound in `returned_by_a_trusted_function`".
  Such a type cannot hold an `inlean::Nat` or `inlean::Int`, which are not `Sync`. A type that
  only comes in through an export's arguments has no such rule.
- The Rust type is `Clone` and `'static`, as for an opaque type.

Naming a type under `foreign` adds nothing to what is trusted. Without a trusted function, no
compiled code can make a value of the type or read one, as for an opaque type. What is trusted
is the entries under `trusted`, and through them the claim that the Rust type behaves as its
model says under those functions.

No Rust definition is generated for a foreign type, since the crate's type is used, and none
for a type that only its model mentions. A structure of the block may have a field of a
foreign type, and its Rust struct gets a field of the Rust type.

An opaque type that a Rust function returns is declared with Lean's idiom for a type known to
have a value. `opaque Url : Type` has no known value, so Lean refuses an `opaque` declaration
that returns one. This form is accepted, and is an opaque type like `Url`:

```lean
opaque TokenPointed : NonemptyType
def Token : Type := TokenPointed.type
instance : Nonempty Token := TokenPointed.property

@[extern "token_parse"] opaque Token.parse (s : @& String) : Token
@[extern "token_text"] opaque Token.text (t : @& Token) : String
```

with `"Token" = "crate::Token"` under `[package.metadata.inlean.opaque]`. Lean code still
cannot look inside a `Token` or make one; only the trusted `Token.parse` makes one.

### Collections

`import Inlean` gives a block four collections of Rust's standard library. In a block each is
the Rust collection itself, held in a Lean object as an opaque value is: it crosses the
boundary without a conversion, and its operations run Rust's code. Proofs are about a model of
it written in Lean.

| Lean, in namespace `Inlean` | Rust |
| --- | --- |
| `Vec α` | `std::vec::Vec<T>` |
| `VecDeque α` | `std::collections::VecDeque<T>` |
| `HashMap κ α` | `std::collections::HashMap<K, V>` |
| `HashSet κ` | `std::collections::HashSet<K>` |

`T`, `K` and `V` are the Rust types of the element types, as in the table of types above:
`Vec (Option String)` is `Vec<Option<String>>`, and a `HashSet Point` of a structure of the
block holds the generated `Point`.

```rust
use std::collections::HashMap;

inlean::lean!(r#"
import Inlean
open Inlean

instantiate HashMap String UInt64
instantiate Vec String

@[export total]
def total (prices : HashMap String UInt64) (order : Vec String) : UInt64 :=
  order.toArray.foldl (fun sum item => sum + (prices.get? item).getD 0) 0

@[export restock]
def restock (prices : HashMap String UInt64) (item : String) (price : UInt64) : HashMap String UInt64 :=
  prices.insert item price

theorem restock_get (prices : HashMap String UInt64) (item : String) (price : UInt64) :
    (restock prices item price).get? item = some price := by simp [restock]
"#);

fn main() {
    let prices = HashMap::from([("tea".to_owned(), 400), ("milk".to_owned(), 120)]);
    let prices = restock(prices, "tea", 450);   // moves in, is changed in place, moves out
    let order = vec!["tea".to_owned(), "milk".to_owned(), "tea".to_owned()];
    println!("{}", total(&prices, &order));    // 1020
}
```

Nothing is written in `Cargo.toml`. A block declares each collection once for each element
types it uses it at, with `instantiate`: `instantiate HashMap String UInt64`,
`instantiate Vec String`. Lean's compiled code does not carry the type of an element and the
Rust collection needs it, so the line writes the operations of the collection at those types,
each bound to the Rust function that runs for it. A function of the block that works for any
element type takes the collection's class, as in `def lastTwo [Vec.Ops α] (v : Vec α) : Vec α`;
where it is used at a known type, it calls the operations for that type.

The operations:

- `Vec`: `empty` (also `{}`, `∅` and `default`), `push`, `pop`, `back?`, `size`, `isEmpty`,
  `get?`, `getD`, `v[i]`, `set`, `truncate`, `append` (`++`), `reverse`, `toArray`, `ofArray`,
  and `for x in v`. `v[i]` needs a proof of `i < v.size` in scope, as in
  `if h : i < v.size then v[i] else 0` or `for h : i in [0:v.size]`.
- `VecDeque`: `empty`, `pushBack`, `pushFront`, `popBack`, `popFront`, `front?`, `back?`,
  `size`, `isEmpty`, `get?`, `getD`, `toArray`, `ofArray`, and `for x in d`.
- `HashMap`: `empty`, `insert`, `erase`, `get?`, `m[k]?`, `getD`, `contains`, `size`,
  `isEmpty`, `toArray`, `keys`, `values`, `ofArray`, and `for (k, v) in m`.
- `HashSet`: `empty`, `insert`, `erase`, `contains`, `size`, `isEmpty`, `toArray`, `ofArray`,
  and `for k in s`.

`pop`, `popBack` and `popFront` return the collection without the element; `back?` and
`front?` read it. `getD` returns the element, or the fallback where there is none, with no
`Option` in between; the fallback is copied only when it is the answer. `set` and `truncate`
past the end leave the collection as it is. `ofArray` of a map or a set inserts the entries in
turn, so a later entry for a key replaces an earlier one.

On the Rust side a parameter is `impl Pass<HashMap<String, u64>>` and a result is a
`HashMap<String, u64>`, as for an opaque type. A collection given by value moves into the Lean
object and back out, so `restock` changes the caller's map in place and returns it, with
nothing copied. A collection given by reference, as in `total(&prices, &order)`, is lent, as an
opaque value is. `total` reads the map where it lies; `order.toArray` takes the `Vec`, so the
lent `Vec` is cloned there. An operation that takes a lent collection, such as `insert` or
`toArray`, and a lent collection that comes back out of the call, clone it at that point. The
other forms `impl Pass<Vec<T>>` takes apply too, so `f(&[1, 2, 3])` works for a `Vec UInt32`
parameter; a slice is copied into a new `Vec`, since there is no `Vec` to lend.

**Held in an `Arc`.** `instantiate HashMap String UInt64 as Arc` has that collection type held
in an `Arc` in the block: its Rust type is `Arc<HashMap<String, u64>>` wherever it occurs, in a
parameter (`impl Pass<Arc<HashMap<String, u64>>>`), a result, a field of a structure of the
block, and as an element of another collection, so with `instantiate Vec UInt64 as Arc` a
`Vec (Vec UInt64)` is a `Vec<Arc<Vec<u64>>>`. Nothing in Lean changes: the type, its model, its
operations and every theorem are the same.

```rust
use std::collections::HashMap;
use std::sync::Arc;

inlean::lean!(r#"
import Inlean
open Inlean

instantiate Vec UInt64 as Arc
instantiate Vec (Vec UInt64)
instantiate HashMap String UInt64 as Arc

@[export row]
def row (rows : Vec (Vec UInt64)) (i : Nat) : Vec UInt64 := rows.getD i {}

@[export with_default]
def withDefault (prices : HashMap String UInt64) (item : String) : HashMap String UInt64 :=
  if prices.contains item then prices else prices.insert item 0
"#);

fn main() {
    let rows = vec![Arc::new(vec![1, 2, 3]), Arc::new(vec![4])];
    let first = row(&rows, 0u8);                 // the same `Vec`, by pointer
    assert!(Arc::ptr_eq(&first, &rows[0]));

    let prices = Arc::new(HashMap::from([("tea".to_owned(), 400)]));
    let same = with_default(&prices, "tea");    // nothing changed: the same map
    assert!(Arc::ptr_eq(&same, &prices));
    let more = with_default(&prices, "milk");   // changed: a copy, `prices` is as it was
    assert_eq!((prices.len(), more.len()), (1, 2));
    let at = Arc::as_ptr(&more);
    let more = with_default(more, "salt");      // given up and unique: changed in place
    assert_eq!((Arc::as_ptr(&more), more.len()), (at, 3));
}
```

A read goes through the pointer, and an element held in an `Arc` is read out of a collection
as the pointer, not copied. A change goes through `Arc::make_mut`: it is made in place when
nothing else holds the `Arc`, and on a copy of the collection otherwise, so a caller that keeps
a clone of the `Arc` keeps the collection as it was. A change that cannot change anything (a
`set` or `truncate` past the end, an `append` of nothing, a pop from an empty `Vec` or `VecDeque`)
copies nothing; on a map or a set every `insert` and `erase` counts as a change. A caller
holds the collection in an `Arc` too: the parameter takes an `Arc`, a `&Arc`, or the other forms
of `impl Pass<Arc<...>>`, not a bare `HashMap`.

The choice is per collection type per block. `as Arc` on the line of `HashMap String UInt64`
holds every `HashMap String UInt64` of that block in an `Arc`, and nothing in another block. A
type instantiated twice, once with `as Arc` and once without, is held in an `Arc`. There is no
`as Rc`: a collection that an operation returns can end up in a constant that every thread
reads, so its Rust type must be `Sync`, which an `Rc` is not.

A function that only reads a collection needs neither a copy nor an `Arc`: given by reference,
the collection is lent. `as Arc` is for a collection that is stored, returned or shared: one
read out of another collection, one that Lean returns unchanged, and one that the caller and
Lean both keep, which then share one copy until one of them changes it.

**What can be proved.** `Vec α` and `VecDeque α` are modelled by the array of their elements,
front to back, in a field `items`. Simp lemmas rewrite each operation to it (`items_push`,
`items_pop`, `size_eq`, `get?_eq`, `getElem_eq`, `items_set`, `items_append` and the rest), and
Lean's lemmas about arrays finish:

```lean
@[export append_twice]
def appendTwice (v : Vec UInt64) (x : UInt64) : Vec UInt64 := (v.push x).push (x + 1)

theorem appendTwice_size (v : Vec UInt64) (x : UInt64) :
    (appendTwice v x).size = v.size + 2 := by
  simp [appendTwice]
```

`HashMap κ α` and `HashSet κ` are modelled by what they hold, in a field `content` that is
Lean's own `Std.HashMap` or `Std.HashSet`, and a `shape`. Simp lemmas rewrite lookups and
updates to `content` (`content_insert`, `content_erase`, `get?_eq`, `getElem?_eq`, `getD_eq`,
`contains_eq`, `size_eq`, `isEmpty_eq`), and Lean's lemmas about its own map finish, as
`restock_get` above shows. A listing, which is `toArray`, `keys`, `values` or a `for` loop, is
in the order the Rust map lists its entries, the order of `map.into_iter()`, and `keys` and
`values` are in the same order. That order depends on more than the entries: each map's hash
keys, its capacity, and what was removed from it. So the model does not say it, and what can
be proved of a listing is what holds for every order (`toArray_perm`, `size_toArray`,
`mem_toArray`, `keys_eq`, `values_eq`, `size_keys`, `size_values`):

```lean
@[export listing]
def listing (m : HashMap String UInt64) : Array (String × UInt64) := m.toArray

theorem listing_size (m : HashMap String UInt64) : (listing m).size = m.size := by
  simp [listing]

theorem listing_mem (m : HashMap String UInt64) (k : String) (v : UInt64) :
    (k, v) ∈ listing m ↔ m.get? k = some v := by
  simp [listing]
```

The `shape` stands for everything else the order depends on, and nothing is known about it.
Two maps are equal in Lean only if their contents and their shapes are, so no theorem can say
in what order a map lists its entries, or that two maps with the same entries list them alike.

**Keys.** A key of a `HashMap` and an element of a `HashSet` need `BEq`, `Hashable` and
`LawfulBEq`: Lean's `==` on the key must be equality, because the Rust map compares the Rust
values. Strings, fixed-width integers, `Bool` and `Char` have all three. A structure of the
block gets them with `deriving DecidableEq, Hashable`. `deriving BEq` gives an instance that
Lean does not know to be lawful.

```lean
structure Point where
  x : Int32
  y : Int32
  deriving DecidableEq, Hashable

instantiate HashSet Point
```

On the Rust side a key follows the rule for keys of `Std.HashMap`: its `Eq` and `Hash` must
be derived from its structure, so it holds no float, no map and no type the crate names in
`Cargo.toml`.

Each of these is a build error:

- A collection used at element types that the block does not instantiate. Lean reports the
  missing instance at the use, and the build adds the line to write:

  ```text
  failed to synthesize instance of type class
    Vec.Ops String

  Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

  a `Vec` is used at element types it has no operations for; add `instantiate Vec String` to the block, once for each collection of each element type
  ```

- `instantiate` with the wrong number of types, "`instantiate HashMap` takes two types, of a
  key and of a value", or for another type, "`instantiate` is for `Vec`, `VecDeque`, `HashMap`
  and `HashSet`, not `Deque`".
- A key type without `LawfulBEq`, such as a structure with `deriving BEq, Hashable`: Lean's
  "failed to synthesize instance of type class `LawfulBEq Point`", at the `instantiate` line
  and at each use.
- An element type that is or holds a `Nat` or an `Int`, directly, in an `Option` or in a
  structure of the block. A collection that Lean returns can end up in a constant that every
  thread reads, and a `Nat` is a Lean object whose count is not atomic:

  ```text
  error: `count` takes `v : Inlean.Vec Nat`, but a `Vec` cannot hold a `Nat` yet: the Rust collection can end up where every thread reads it, and a `Nat` is a Lean object that only one thread may count; use a fixed-width integer
  ```

- A key type whose Rust value may not compare as the Lean value does: "a key of a `HashMap`
  cannot have a type that is or holds a type the crate names in Cargo.toml, which may not be
  `Eq` and `Hash`", and the same for a float, a map or a collection of `import Inlean`. Lean
  rejects most such keys first, for want of `LawfulBEq` or `Hashable`; a type named in
  `Cargo.toml` reaches this check.
- Compiled code that looks inside a collection, as `v.items.size` or `⟨a⟩ : Vec String` in an
  exported function. The Lean object holds the Rust collection, not the model:

  ```text
  error: `peek` looks inside `Vec`; a Rust `Vec` stands for a `Vec`, so compiled code can use only the operations of the collection. What the model holds, such as `items` or `content`, is for proofs
  ```

- A declaration of the block marked `@[extern "Inlean.Vec.Model.size"]`, or with the name of
  another function of the library, whose body is not exactly that function applied to its
  own parameters in order: "`fakeSize` is bound to `Inlean.Vec.Model.size` of inlean's library,
  but it is not that function applied to its own parameters in order, so the Rust function
  would not compute what `fakeSize` says; `instantiate` writes the operations of a collection".
  Otherwise a block could have inlean's Rust function run under a model of its own choosing. A
  declaration written by hand that is exactly the model function is accepted.
- Compiled code that calls a model function, such as `Vec.Model.size`, directly: Lean's
  "failed to compile definition, consider marking it as 'noncomputable'".
- A holder other than `Arc`: "a collection is held `as Arc` or as itself, not as `Rc`".

Limits:

- No `Nat` or `Int` inside a collection yet; use a fixed-width integer.
- Reading an element converts it from the Rust value: nothing to do for a number, a copy of
  the bytes for a `String`, and a copy of a collection unless its type is held `as Arc`. Only
  a collection can be held in an `Arc`; a `String` element is copied on each read. `toArray`,
  `keys`, `values` and a `for` loop convert every element, each time. `toArray` and a `for`
  loop take the collection, so one over a collection that the code uses afterwards copies the
  collection first.
- No operation takes a function: there is no `map`, `filter` or `fold` on a collection. Use
  `toArray` and the operations of `Array`.
- A collection has no `==`: two collections cannot be compared in Lean, and a collection
  cannot be a key of a map or an element of a set.
- The hasher is the standard one. A `HashMap<K, V, S>` with another `S` is another type and
  does not cross.
- Each collection is instantiated by hand for each element types it is used at.

The operations are inlean's own trusted functions, as the runtime is: each Rust function is
trusted to compute what its model in Lean says, and is tested against the model and against
Lean's own collections (see [What "proved" means here](#what-proved-means-here)). A crate
lists nothing for them, and an export's documentation has no `Trusted, not checked:` line for
them.

### Choosing a level

A Rust type of the crate takes part in a block at one of three levels:

| Level | What Lean code does with the value | What is not checked | Section |
| --- | --- | --- | --- |
| primitive | computes with it as the Lean type it is converted to at each crossing | that the conversions are total and a round trip returns the same value | [Your own types](#your-own-types) |
| opaque | carries it, unconverted, and passes it to trusted functions if any | nothing about the type; that each trusted function is a function | [Opaque types](#opaque-types) |
| foreign | carries it, unconverted; trusted functions operate on it, and proofs use its model | nothing about the type itself; that each trusted function matches its model | [Foreign types](#foreign-types) |

Each level has its table in `Cargo.toml`: `types`, `opaque` and `foreign`, and `trusted` for
functions. Naming a type in `opaque` or `foreign` adds no trust by itself; only an entry under
`trusted` does.

Use a primitive type when the value means the same as a Lean type and Lean code should compute
with it. Use an opaque type when Lean code only stores, passes on and returns the value. Use a
foreign type when Lean code needs operations on the value that Rust implements, and proofs need
to know what those operations do.

A collection of elements has two forms with the same Rust type: a collection of
`import Inlean` (see [Collections](#collections)), and Lean's own `Array`, `List`,
`Std.HashMap` and `Std.HashSet`, which are converted at the boundary.

- A collection of `import Inlean` crosses as one small object each way, whatever its size. A
  function that takes one by value and returns it changes it in place, and one that is lent a
  collection and only reads it copies nothing. Held `as Arc`, a collection that is returned
  unchanged, kept by the caller, or read out of another collection is shared by its pointer.
  Inside Lean each operation is a call of Rust's code, reading an element converts it, and
  only the operations listed above exist. The Rust functions are inlean's trusted code, tested
  against their models.
- Lean's own collections are rebuilt at each crossing, element by element or entry by entry: a
  `Vec` of 16 strings takes about 400 ns into Lean and back by value, a `Std.HashMap` of 16
  entries about 2.8 µs. Inside Lean they are Lean's own verified code, with all of Lean's
  library over them, an element is read without a conversion, and they can hold `Nat` and
  `Int`.

Use a collection of `import Inlean` when the collection is large, crosses often, or is kept by
Rust code between calls. Use Lean's own when Lean code does most of the work on it within a
call, needs operations that take a function, or holds `Nat` or `Int`.

### Limits

Differences from Lean: `panic!` and an out-of-bounds `arr[i]!` panic in Rust, where Lean prints
a message and continues. Lean rejects `@&` (borrowed) parameters on exports. Not yet at the
boundary: types with parameters that are not types (`Vec3 (n : Nat)`), indexed types, types
with a parameter no field uses, types with a proof as a field (the build fails and names
the field), and opaque types with parameters. Not yet inside a block: thunks, `Float.toString`,
IO. A block that reaches a missing runtime primitive fails to compile and names it. An
unsupported boundary type fails like this:

```
error: `force` takes `t : Thunk UInt32`, a type that cannot cross into Rust yet (supported: the fixed-width integers, Bool, Char, Float, Float32, Nat, Int, String, BitVec of 8, 16, 32 or a multiple of 64 bits, structures and inductive types of the block, ByteArray, FloatArray, Std.HashMap, Std.HashSet, opaque and foreign types that Cargo.toml gives a Rust type, the collections of `import Inlean`, and Array, List, Option, Except and pairs of these)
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
`unsafe` and `@[implemented_by]`; and `@[extern]`, unless the crate names the Rust function
that runs for the declaration (see [Rust functions in a block](#rust-functions-in-a-block)).

A crate that binds declarations to Rust functions, or has Rust values stand for types of a
block, also fails the build on: a declaration listed under `[package.metadata.inlean.trusted]`
that an export reaches and that is not `@[extern]`; a path in that table that does not start
with `crate::` or `::`; a polymorphic bound declaration; compiled code that builds or takes
apart a foreign type; a type named in the wrong table, `opaque` or `foreign`; and a foreign
type that the block does not define, that takes parameters, or that Lean passes as a number
(see [Foreign types](#foreign-types)). A trusted function whose signature does not match its
declaration, and a returned type that is not `Sync`, are reported by rustc at the macro.
Whether a trusted function computes what its declaration says is not checked, and cannot be.

A block that uses the collections of `import Inlean` also fails the build on: a collection used
at element types it does not `instantiate`, an `instantiate` of the wrong form, a key type
without `LawfulBEq` or whose Rust value may not compare as the Lean value does, an element type
that is or holds a `Nat` or an `Int`, compiled code that looks inside a collection or calls a
model function, and a declaration bound to a function of inlean's library that is not exactly
that function (see [Collections](#collections)).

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
translator and runtime, the conversions at the boundary, and the collections of
`import Inlean`
([principle 3](https://github.com/shergin/inlean/blob/main/docs/principles/3-what-you-proved-is-what-runs.md)).
Differential tests cover that step: the suite compares the generated code with real Lean on
roughly 35,000 results, including big-number arithmetic and string positions, and checks that
calls leave no live objects behind. This is the same shape of trust as Lean's own native code,
which goes through Lean's compiler, a C emitter and a C runtime.

A collection of `import Inlean` is Rust's own, and a proof is about its model in Lean. Each
operation runs a function of inlean's runtime that is trusted to compute the operation's model
function, and that is tested against the model and against Lean's own `Array` and
`Std.HashMap`. inlean checks that a block cannot pair one of these functions with a model of
its own (see [Collections](#collections)). A model says no more than the Rust collection keeps
to, so a theorem about a hash map holds for whatever order the Rust map lists its entries in.

A crate can add to what is trusted, for itself only: each entry under
`[package.metadata.inlean.trusted]` has a Rust function run in place of a Lean declaration
(see [Rust functions in a block](#rust-functions-in-a-block)). A theorem in such a crate is
still a theorem about the Lean definitions, the models of bound declarations and foreign types
included. It holds for the program if every listed function returns what its model returns,
and is a function where there is no model. Nothing checks that, and the documentation of each
exported function names the trusted functions its code can reach. A crate with no such entry
trusts nothing more than the above.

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

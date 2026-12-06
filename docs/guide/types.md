# Types at the boundary

Values cross the boundary as the types Rust programs already use:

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
| a primitive type the crate names in `Cargo.toml` (see [Your own types](primitive-types.md) and [Big-integer libraries](numeric.md)) | `impl Pass<T>` | `T` |
| an opaque type of the block that the crate names in `Cargo.toml` (see [Opaque types](opaque-types.md)) | `impl Pass<T>`, `T` the named Rust type | `T` |
| a structure or inductive type of the block that the crate names in `Cargo.toml` (see [Foreign types](foreign-types.md)) | `impl Pass<T>`, `T` the named Rust type | `T` |
| `Inlean.Vec α`, `Inlean.VecDeque α`, `Inlean.HashMap κ α`, `Inlean.HashSet κ` (see [Collections](collections.md)) | `impl Pass<Vec<T>>`, `impl Pass<VecDeque<T>>`, `impl Pass<HashMap<K, V>>`, `impl Pass<HashSet<K>>` | `Vec<T>`, `VecDeque<T>`, `HashMap<K, V>`, `HashSet<K>` |
| the same, instantiated `as Arc` | `impl Pass<Arc<Vec<T>>>` and so on | `Arc<Vec<T>>` and so on |

Nested types use the result form, so `Array (Option String)` is `Vec<Option<String>>`. Lean
names the error type of `Except` first, Rust last: `Except String Unit` is `Result<(), String>`.

## Passing arguments

`impl Pass<T>` takes the value or a reference to it. A value of type `T` moves into Lean. A `&T`
of a converted type is copied; a value that Lean holds unconverted, of an opaque or a foreign
type or a collection of `import Inlean`, is lent for the call instead (see [Opaque
types](opaque-types.md)). Either way the caller keeps its value. It also takes a `Box<T>`, a
`&Box<T>`, a `&Rc<T>`, a `&Arc<T>` or a `Cow<T>`. For `String` it takes a `&str` or a
`Cow<str>`, and for `Vec<E>` a `&[E]`, a `&[E; N]`, an `[E; N]` or a `Cow<[E]>`. So `f("text")`,
`f(&words)`, `f(&[a, b])` and `f(&job)` all work. These forms apply to the argument as a whole,
not to what it contains: an array of `&str` is not a `Vec<String>`, and is passed as `["a",
"b"].map(String::from)`.

## Moves and copies

A `String`, `Vec<u8>` or `Vec<f64>` given by value becomes Lean's string or array without a
copy, also inside a `Vec`, an `Option`, a tuple, a `Result` or a generated type. A result is
taken apart the way Lean's own compiled code does it: what nothing else in Lean refers to is
moved out, and the rest is copied. A string passed by value that Lean returns unchanged comes
back in the same buffer. An array or list itself is rebuilt element by element in both
directions, and a map or set is rebuilt through Lean's own constructors on each crossing. A
`Vec` of 16 strings of 32 bytes goes into Lean and back in about 400 ns by value and 625 ns as a
slice, on an Apple M1 Pro; [DESIGN.md](../../DESIGN.md#cost-of-a-crossing) has the measurements.

## Nat and Int

`inlean::Nat` and `inlean::Int` accept any unsigned or signed integer, convert back with
`TryFrom`, and print, parse, compare and hash. They are `Send` and `Sync`, like a machine
integer: each holds a number of its own. A number that fits a machine word less one bit costs
nothing extra. A larger one is copied where it would otherwise be shared: by `clone()`, when it
is passed to an exported function by reference, and when it comes out of Lean while Lean still
holds it, as in a result `(n, n)`.

A `Nat` also converts from and to 64-bit limbs, least significant first:
`Nat::from_limbs(&[u64])`, `Nat::from_limbs_iter`, which takes them from an iterator,
`nat.to_limbs()`, `Nat::from([u64; N])`, and `<[u64; N]>::try_from(&nat)`, which fails with
`TooLarge` when the number needs more limbs. `nat.limbs()` lends them without a copy, as an
`inlean::Limbs`, which derefs to `[u64]`. An `Int` is a sign and a magnitude:
`Int::from_parts(negative, magnitude)` makes one from a `Nat`, and `int.is_negative()` and
`int.magnitude()`, which lends the limbs of the absolute value, take one apart. So a number of
any size converts to another library's type and back without going through decimal digits.
[Big-integer libraries](numeric.md) has the markers for `num-bigint` and `ruint`.

## BitVec

`BitVec` widths other than these are rejected at compile time: a Rust integer or limb array
of another width would have bit patterns that no such bit vector has. `BitVec 256` is
`[u64; 4]`, and it crosses by value in both directions, also inside an `Option`, an array, a
pair, a generated type or a map.

## An example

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

## Structures and inductive types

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

---

[Guide](README.md)

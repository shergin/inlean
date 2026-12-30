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
| a type parameter of the function, `{α : Type}` (see [Generic functions](#generic-functions)) | `T`, the value itself | `T` |

Nested types use the result form, so `Array (Option String)` is `Vec<Option<String>>`. Lean
names the error type of `Except` first, Rust last: `Except String Unit` is `Result<(), String>`.
`Unit` is `()` inside another type. By itself it cannot be a parameter or a result of an exported
function.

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
`Vec` of 16 strings of 32 bytes goes into Lean and back in about 400 ns by value and 650 ns as a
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

A `structure` declared in the block becomes a `pub struct` with public fields, or with private ones
if it [carries a proof](#structures-that-carry-a-proof); any other inductive type (a type defined
by its constructors) becomes a `pub enum` with named-field variants. Fields and parameter names are
`snake_case`, variants `UpperCamelCase`. The types derive `Clone`, `Debug` and `PartialEq`, and
also `Eq` and `Hash` when they hold no float, no map, no collection of `import Inlean` and no type
the crate names in `Cargo.toml`, so they can be map keys. They keep Lean's doc comments and use
`Box` where a type contains itself. Type parameters make them generic: `structure Pair (α β :
Type)` is `Pair<T0, T1>`, and `Pair Nat String` in a signature is `Pair<Nat, String>`. Over a
parameter, a field can hold the parameter itself, `Array`, `List`, `Option`, `Except`, pairs and
the block's own structures and inductive types, but no class instance, function, map or collection
of `import Inlean`. Some field must hold a value of each parameter, not only pass it on to the type
itself, and neither the type nor a type its fields mention may be named like one of its type
parameters (`T0`, `T1` and so on). Nor may the type itself be named `C0`, `C1` and so on, up to the
number of its parameters: the code generated for it uses those names, and the error says to rename
the type. A type that Lean passes as a plain number crosses as that number, with no allocation: an
enumeration (an inductive type whose constructors have no fields, such as `Priority` below) and a
structure that Lean represents as its one field, such as a structure of one `UInt64`. A structure
whose only stored field is a `Unit`, as in `structure Mark where u : Unit`, cannot be a parameter
or a result by itself: the error is the general one, that the type cannot cross. It can be inside
another type, as in `Option Mark`.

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

## Structures that carry a proof

A structure can have a proof as a field: a statement about its other fields that Lean checked when
the value was made. It becomes a Rust struct whose fields are private. Rust code can hold a value,
read it and pass it back. Only Lean code can make one, so every value in Rust satisfies what Lean
proved of it.

```rust
inlean::lean!(r#"
/-- A list in ascending order. -/
structure Sorted where
  items : Array UInt32
  sorted : items.toList.Pairwise (· ≤ ·)

@[export sorted]
def Sorted.of? (items : Array UInt32) : Option Sorted :=
  if h : items.toList.Pairwise (· ≤ ·) then some ⟨items, h⟩ else none

@[export single]
def Sorted.single (x : UInt32) : Sorted := ⟨#[x], by simp⟩

@[export least]
def Sorted.least (s : Sorted) : Option UInt32 := s.items[0]?

theorem Sorted.least_le (s : Sorted) (m : UInt32) (h : s.least = some m) :
    ∀ x ∈ s.items, m ≤ x := by
  obtain ⟨⟨items⟩, sorted⟩ := s
  cases items with
  | nil => simp [Sorted.least] at h
  | cons a rest =>
    simp [Sorted.least] at h
    subst h
    simpa using (List.pairwise_cons.mp sorted).1
"#);

fn main() {
    let s = sorted(vec![1, 2, 3]).unwrap();   // tested at run time, by code Lean compiled
    println!("{:?}", sorted(vec![3, 1]));     // None
    println!("{:?}", single(4));              // Sorted { items: [4] }
    println!("{:?}", least(&s));              // Some(1)
    println!("{}", s.items().len());          // 3
    let items: Vec<u32> = s.into_parts();
    println!("{items:?}");                    // [1, 2, 3]
}
```

A value is made by an exported function, and the block decides how. `Sorted.of?` tests its argument
at run time: `if h : P` gives a proof of `P` in the first branch. `Sorted.single` proves that what
it returns is in order, so nothing is tested. inlean generates no constructor of its own. A function
that takes a `Sorted` relies on the proof: `least_le` says that the first element is the least one.

The struct has the fields of the structure without the proofs, and the same derives as any other. A
method named after each field reads it, as `items(&self) -> &Vec<u32>` above. It returns a
fixed-width integer, a float, a `bool`, a `char` or a `BitVec` word by value, and a reference to
anything else. `into_parts(self)` gives up the value for its field, or for a tuple of the fields
when there are several. A structure with no field but proofs has neither. The documentation of the
type lists what Lean proved.

Everything else is as for other structures. Such a type can extend another structure, be a field of
a structure or inductive type without a proof, be inside an array, an option or a pair, and be a key
of a map. Nothing is tested when a value crosses, in either direction.

A proof is about one Lean value, which has to come back from Rust as it was and not change while
Rust holds it. So a structure that carries a proof may hold the fixed-width integers, `Bool`,
`Char`, `Float`, `Float32`, `Nat`, `Int`, `String`, `ByteArray`, `FloatArray`, `BitVec`, `Array`,
`List`, `Option`, `Except`, pairs, the block's own structures and inductive types over these, and
the collections of `import Inlean` over these. Three kinds of type fail the build, at any depth:

- a `Std.HashMap` or a `Std.HashSet`, which is rebuilt on each crossing and may list its entries in
  another order;
- a type whose Rust type the crate chose under `[package.metadata.inlean.types]` (see [Your own
  types](primitive-types.md)), since nothing checks its conversions, or that such a value stays as
  it was while Rust holds it;
- an opaque or a foreign type, since the Rust type the crate names may change through a shared
  reference, or have a clone that is another value.

These fail the build too:

- a type parameter of a structure with a proof, as in `structure NonEmpty (α : Type)`: several Lean
  types have one Rust type, as `Array` and `List` are both `Vec`, so the Rust type would not say at
  which type the proof was made. Write the structure at the type it is used at. Such a structure can
  itself be a type argument, as in `Pair Sorted Nat`;
- a proof in a constructor of an inductive type, since a Rust enum cannot keep its variants from
  being built: put the fields and the proof in a structure, and give the constructor a field of that
  type;
- a field named `clone`, `cloneFrom`, `eq`, `ne`, `fmt`, `hash` or `intoParts`, whose method would
  hide one the Rust type has: rename the field.

One limit is an error of rustc's: in a block inside a function body, a structure that carries a
proof and has a field of a type of the block without one does not compile (see
[Limits](blocks.md#limits)).

## Generic functions

An exported function with a type parameter becomes a generic Rust function, and the caller
chooses the type. Lean carries the values without converting them and cannot look inside.

```rust
inlean::lean!(r#"
@[export pick]
def pick {α : Type} (a b : α) (first : Bool) : α := if first then a else b

@[export heaviest]
def heaviest {α : Type} (routes : Array (α × UInt32)) : Option α :=
  (routes.foldl (fun (best : Option (α × UInt32)) r =>
    match best with
    | none => some r
    | some b => if r.2 > b.2 then some r else some b) none).map (·.1)

theorem pick_same {α : Type} (a : α) (first : Bool) : pick a a first = a := by simp [pick]
"#);

fn main() {
    let (a, b) = (String::from("a.example"), String::from("b.example"));
    println!("{}", pick(&a, &b, false)); // b.example
    println!("{}", pick(a, b, true));    // a.example
    let routes = vec![("c.example", 1), ("d.example", 9)];
    println!("{:?}", heaviest(&routes)); // Some("d.example")
}
```

The signatures are `pub fn pick<T0: Clone>(a: T0, b: T0, first: bool) -> T0` and `pub fn
heaviest<T0: Clone>(routes: impl Pass<Vec<(T0, u32)>>) -> Option<T0>`. The Lean type parameters
are `T0`, `T1` and so on, in order, and the documentation of the function says which is which.
A type parameter may be implicit or explicit, and in any universe.

A parameter whose type is the type parameter itself takes the value, not an `impl Pass<T0>`. To
keep the value, pass a reference: `T0` is then a reference type, as in the first call above, and
the result is one of the two references. Any other type over a type parameter follows the rules
of the table: `Array (α × UInt32)` takes a `Vec<(T0, u32)>`, a reference to one or a slice. From
a reference the array is converted, and each `T0` in it is cloned.

The type must be `Clone`, and nothing else. Lean may hold one value in several places, and each
becomes a Rust value of its own: for `(a, a)` Lean returns, one is the value that went in and the
other a clone. A value that Lean does not return is dropped before the call ends. The type may
hold a borrow, and may be neither `Send` nor `Sync`. The cost is one small object for each value,
which holds the value itself.

A theorem about such a function is about every type, so it holds for whatever Rust type the
caller chooses, and nothing is added to what is trusted.

What an exported function can have over a type parameter is the type itself, `Array`, `List`,
`Option`, `Except`, pairs, and the block's own structures and inductive types. A class instance
(`[BEq α]`), a function (`α → β`), a `Std.HashMap` or `Std.HashSet` and a collection of `import
Inlean` over a type parameter fail the build: export the function at concrete types for those,
with a definition per type that calls the generic one. A type parameter that no parameter and
not the result mentions fails the build too, since a caller could not choose it. So does a type
of the block in the signature that is named like one of the function's type parameters (`T0`,
`T1` and so on): rename the type.

---

[Guide](README.md)

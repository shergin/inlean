# Collections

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

`T`, `K` and `V` are the Rust types of the element types, as in the table of [types at the
boundary](types.md): `Vec (Option String)` is `Vec<Option<String>>`, a `HashMap String Nat` is a
`HashMap<String, inlean::Nat>`, and a `HashSet Point` of a structure of the block holds the
generated `Point`.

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

Nothing is written in `Cargo.toml`. A block declares each collection once for each set of
element types it uses it at, with `instantiate`: `instantiate HashMap String UInt64`,
`instantiate Vec String`. Lean's compiled code does not carry the type of an element and the
Rust collection needs it, so the line writes the operations of the collection at those types,
each bound to the Rust function that runs for it. A function of the block that works for any
element type takes the collection's class, as in `def lastTwo [Vec.Ops α] (v : Vec α) : Vec α`;
where it is used at a known type, it calls the operations for that type.

## Operations

The operations:

- `Vec`: `empty` (also `{}`, `∅` and `default`), `push`, `pop`, `back?`, `size`, `isEmpty`,
  `get?`, `getD`, `v[i]`, `set`, `truncate`, `append` (`++`), `reverse`, `toArray`, `ofArray`,
  `foldl`, `any`, `all`, `filter`, `map`, `find?`, and `for x in v`. `v[i]` needs a proof of
  `i < v.size` in scope, as in `if h : i < v.size then v[i] else 0` or
  `for h : i in [0:v.size]`.
- `VecDeque`: `empty`, `pushBack`, `pushFront`, `popBack`, `popFront`, `front?`, `back?`,
  `size`, `isEmpty`, `get?`, `getD`, `toArray`, `ofArray`, `foldl`, `any`, `all`, `filter`,
  `map`, `find?`, and `for x in d`.
- `HashMap`: `empty`, `insert`, `erase`, `get?`, `m[k]?`, `getD`, `contains`, `size`,
  `isEmpty`, `toArray`, `keys`, `values`, `ofArray`, `fold`, `any`, `all`, `filter`, and
  `for (k, v) in m`.
- `HashSet`: `empty`, `insert`, `erase`, `contains`, `size`, `isEmpty`, `toArray`, `ofArray`,
  `fold`, `any`, `all`, `filter`, and `for k in s`.

`pop`, `popBack` and `popFront` return the collection without the element; `back?` and
`front?` read it. `getD` returns the element, or the fallback where there is none, with no
`Option` in between; the fallback is copied only when it is the answer. `set` and `truncate`
past the end leave the collection as it is. `ofArray` of a map or a set inserts the entries in
turn, so a later entry for a key replaces an earlier one.

## Operations that take a function

`foldl`, `fold`, `any`, `all`, `filter`, `map` and `find?` take a Lean function. All but the
`foldl` of a `Vec`, which is a loop in Lean, run Rust's own loop over the collection, which calls
the function for each element:

```rust
use std::collections::HashMap;

inlean::lean!(r#"
import Inlean
open Inlean

instantiate HashMap String UInt64
instantiate Vec UInt64

@[export stock_value]
def stockValue (stock : HashMap String UInt64) (price : UInt64) : UInt64 :=
  stock.fold (fun sum _ count => sum + count * price) 0

@[export in_stock]
def inStock (stock : HashMap String UInt64) : HashMap String UInt64 :=
  stock.filter fun _ count => count > 0

@[export evens]
def evens (v : Vec UInt64) : Vec UInt64 := (v.filter (· % 2 == 0)).map (· / 2)

theorem evens_size (v : Vec UInt64) : (evens v).size ≤ v.size := by
  simp [evens, Array.size_filter_le]
"#);

fn main() {
    let stock = HashMap::from([("tea".to_owned(), 3), ("milk".to_owned(), 0)]);
    println!("{}", stock_value(&stock, 400));        // 1200
    println!("{:?}", in_stock(stock));               // {"tea": 3}
    println!("{:?}", evens(vec![1, 2, 3, 4]));       // [1, 2]
}
```

The function can capture values of the block, as `price` above. `foldl` and `fold` take any
accumulator, a number, a string, a structure or another collection; they visit a `Vec` and a
`VecDeque` front to back, and a map or a set in the order of `toArray`. A map's functions take
the key and the value as two arguments. `map` keeps the element type: `f : α → α`. `any` and
`all` stop at the first element that decides them, as Rust's do. `filter` and `map` take the
collection, so they change one given up by value and held nowhere else in place, and copy a
lent one first; `foldl`, `fold`, `any`, `all` and `find?` only read it.

Each call from Rust's loop converts the element it is given into a Lean value of its own, and
Lean's closures take every argument as an object. A number is boxed, a string is copied into a
Lean string, and an element that is a structure, an opaque value or a collection not held `as
Arc` is copied. Measured per element, median nanoseconds, over 4,096 elements:

| Work | By callback | Without |
| --- | --- | --- |
| a sum over a `HashMap String UInt64`: `fold`, against `toArray` and `Array.foldl` | 62 | 54 |
| the even values of a `Vec UInt64`: `filter`, against `toArray`, `filter`, `ofArray` | 17 | 11 |
| the even values of a `HashMap String UInt64`: `filter`, against `toArray`, `filter`, `ofArray` | 71 | 81 |

So a callback is not faster than reading or listing the elements, except in `filter` on a map,
which keeps the Rust map where the other way builds a new one. What it gives is the operation
itself: `filter` and `map` keep the collection and change it in place, and a fold or `any`
needs no `toArray` in the code. Lean's own `Std.HashMap.fold`, which converts nothing, costs
3.3 ns per entry.

`foldl` on a `Vec` makes no such call. Lean compiles its loop for the function it is given, and
the loop reads each element as `v[i]` does, so a number is not boxed. An element of another type is
copied when it is read, and one that the function ignores is not read. A sum over a `Vec UInt64`
of 4,096 numbers costs 1.6 ns per element, and the lengths of 32-byte strings in a `Vec String`
cost 45 ns each, about what a loop over `v[i]` costs.

## On the Rust side

On the Rust side a parameter is `impl Pass<HashMap<String, u64>>` and a result is a
`HashMap<String, u64>`, as for an opaque type. A collection given by value moves into the Lean
object and back out, so `restock` changes the caller's map in place and returns it, with
nothing copied. A collection given by reference, as in `total(&prices, &order)`, is lent, as an
opaque value is. `total` reads the map where it lies; `order.toArray` takes the `Vec`, so the
lent `Vec` is cloned there. An operation that takes a lent collection, such as `insert` or
`toArray`, and a lent collection that comes back out of the call, clone it at that point. The
other forms `impl Pass<Vec<T>>` takes apply too, so `f(&[1, 2, 3])` works for a `Vec UInt32`
parameter; a slice is copied into a new `Vec`, since there is no `Vec` to lend.

## Held in an Arc

`instantiate HashMap String UInt64 as Arc` has that collection type held in an `Arc` in the
block: its Rust type is `Arc<HashMap<String, u64>>` wherever it occurs, in a parameter (`impl
Pass<Arc<HashMap<String, u64>>>`), a result, a field of a structure of the block, and as an
element of another collection, so with `instantiate Vec UInt64 as Arc` a `Vec (Vec UInt64)` is a
`Vec<Arc<Vec<u64>>>`. Nothing in Lean changes: the type, its model, its operations and every
theorem are the same.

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

## What can be proved

`Vec α` and `VecDeque α` are modelled by the array of their elements, front to back, in a field
`items`. Simp lemmas rewrite each operation to it (`items_push`, `items_pop`, `size_eq`,
`get?_eq`, `getElem_eq`, `items_set`, `items_append` and the rest), and Lean's lemmas about
arrays finish:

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
The same holds between a set of pairs and a map: their shapes are never equal.

The operations that take a function have simp lemmas too. On a `Vec` and a `VecDeque` they
rewrite to Lean's own operations on `items`: `foldl_eq`, `any_eq`, `all_eq`, `items_filter`,
`items_map` and `find?_eq`. On a map or a set, `any_eq` and `all_eq` state `any` and `all` over
`content.toList`, and `content_filter` says that `filter` keeps what `Std.HashMap.filter` keeps.
A fold goes in the order of `toArray` (`fold_eq`, not a simp lemma), so what can be proved of
it is what holds for every order: a fold whose step does not care about the order has a value
fixed by what the map holds, and `toArray_perm` with Lean's `List.Perm.foldl_eq'` proves it.

```lean
theorem stock_sum (m : HashMap String UInt64) :
    m.fold (fun acc _ v => acc + v) 0 = m.content.toList.foldl (fun acc e => acc + e.2) 0 := by
  rw [HashMap.fold_eq, ← Array.foldl_toList]
  apply List.Perm.foldl_eq' (HashMap.toArray_perm m)
  intro x _ y _ z
  simp only [UInt64.add_assoc, UInt64.add_comm x.2]
```

A fold whose result depends on the order, such as one that lists the keys, has no theorem that
names its result.

## Keys

A key of a `HashMap` and an element of a `HashSet` need `BEq`, `Hashable` and `LawfulBEq`:
Lean's `==` on the key must be equality, because the Rust map compares the Rust values. Strings,
`Nat`, `Int`, fixed-width integers, `Bool` and `Char` have all three. A structure of the block
gets them with `deriving DecidableEq, Hashable`. `deriving BEq` gives an instance that Lean does
not know to be lawful.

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

## Elements

A collection holds Rust values. An element is converted when it is put in, and converted back each
time it is read, in the middle of Lean's computation. The model says that what is read is what was
put in, so an element has a type whose conversions give back the same Lean value.

- The types of the table of [types at the boundary](types.md) do, but for `Std.HashMap` and
  `Std.HashSet`. These cross as their entries and are rebuilt from them, in the order Rust's map
  lists them, and two Lean maps with the same entries put in in another order list them
  differently. So an element cannot be a `Std.HashMap` or a `Std.HashSet`, or hold one at any
  depth: in an `Array`, an `Option`, a pair, a structure of the block or another collection. Hold
  the entries as an array, `Vec (Array (Nat × String))`, or a map of `import Inlean`,
  `Vec (HashMap Nat String)`. Both come back as they were.
- An opaque or a foreign type is held as the Rust value it is, and nothing is converted.
- A type whose Rust type the crate chose under `[package.metadata.inlean.types]` is converted by
  the crate's own code. The model holds for such elements if that code keeps to [what the
  conversions must keep to](primitive-types.md#what-the-conversions-must-keep-to), which nothing
  checks. The markers of [`inlean-numeric`](numeric.md) do.

The crate's type stands for the elements. The types that an operation has of its own are
inlean's: the `Nat` of a size or an index, the `Bool` of a test, and the `Option`, the `Array`
or the pairs that hold what is read. So in a crate that names a type for `Nat`, `v.size` and
`v.get? i` work on every `Vec`, and a `Vec Nat` holds the crate's numbers.

A `Std.HashMap` can be a parameter or the result of an exported function whose block uses
collections: it crosses once there, and is not read back.

## Build errors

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
- A key type whose Rust value may not compare as the Lean value does: "a key of a `HashMap`
  cannot have a type that is or holds a type the crate names in Cargo.toml, which may not be
  `Eq` and `Hash`", and the same for a float, a map or a collection of `import Inlean`. Lean
  rejects most such keys first, for want of `LawfulBEq` or `Hashable`; a type named in
  `Cargo.toml` reaches this check.
- An element that is or holds a `Std.HashMap` or a `Std.HashSet`: "a `Vec` cannot hold a
  `Std.HashMap`, which is rebuilt from its entries each time it crosses and may come back as
  another Lean value: what is read out of it would not be what was put in". The error is at the
  export that has the collection in its signature, or that reaches an operation over it.
- Compiled code that looks inside a collection, as `v.items.size` or `⟨a⟩ : Vec String` in an
  exported function. The Lean object holds the Rust collection, not the model:

  ```text
  error: `peek` looks inside `Vec`; a Rust `Vec` stands for a `Vec`, so compiled code can use only the operations of the collection. What the model holds, such as `items` or `content`, is for proofs
  ```

- A declaration of the block marked `@[extern "Inlean.Vec.Model.size"]`, or with the name of
  another function of the library, whose body is not exactly that function applied to its
  own parameters in order: "`fakeSize` is bound to `Inlean.Vec.Model.size` of inlean's
  library, but it is not that function applied to its own parameters in order, so the Rust
  function would not compute what `fakeSize` says; `instantiate` writes the operations of a
  collection". Otherwise a block could have inlean's Rust function run under a model of its
  own choosing. A declaration written by hand that is exactly the model function is accepted
  if it also lends the parameters, with `@&`, that the one `instantiate` writes for the
  operation lends. For `get?` those are the collection and the index: `@[extern
  "Inlean.Vec.Model.get?"] def nth (v : @& Vec String) (i : @& Nat) : Option String :=
  Inlean.Vec.Model.get? v i`. With `(i : Nat)` rustc reports "mismatched types" at the
  macro.
- Such a declaration of a fold at a fixed type to accumulate, such as `Nat`: "`k` reaches
  `sumLen`, which is `Inlean.Vec.Model.foldl` of inlean's library with the type it accumulates
  fixed; the Rust function is generic in that type, so the declaration takes it as a parameter
  (`{β : Type}`), as the one that `instantiate` writes does".
- Compiled code that calls a model function, such as `Vec.Model.size`, directly: Lean's
  "failed to compile definition, consider marking it as 'noncomputable'".
- A holder other than `Arc`: "a collection is held `as Arc` or as itself, not as `Rc`".

## Limits

- Reading an element converts it from the Rust value: nothing to do for a fixed-width number
  or a `Nat` or `Int` that fits a machine word, a copy of the limbs for a larger one, a copy
  of the bytes for a `String`, and a copy of a collection unless its type is held `as Arc`.
  Only a collection can be held in an `Arc`; a `String` element is copied on each read.
  `toArray`, `keys`, `values` and a `for` loop convert every element, each time. `toArray` and
  a `for` loop take the collection, so one over a collection that the code uses afterwards
  copies the collection first.
- A function passed to an operation gets each element as a value of its own, so an element
  that is not a number is copied for each call (see [Operations that take a
  function](#operations-that-take-a-function)). `map` cannot change the element type, and a
  map or a set has no `map` or `find?`.
- A collection has no `==`: two collections cannot be compared in Lean, and a collection
  cannot be a key of a map or an element of a set.
- The hasher is the standard one. A `HashMap<K, V, S>` with another `S` is another type and
  does not cross.
- Each collection is instantiated by hand for each set of element types it is used at.

## What is trusted

The operations are inlean's own trusted functions, as the runtime is: each Rust function is
trusted to compute what its model in Lean says, and is tested against the model and against
Lean's own collections (see [What "proved" means here](trust.md#what-proved-means-here)). A
crate lists nothing for them, and an export's documentation has no `Trusted, not checked:` line
for them.

A crate's own [trusted function](rust-functions.md) can take and return a collection too. It is
then the crate that is trusted, and for a `HashMap` or a `HashSet` it is trusted for the order of a
listing as well: the function returns a map it was given, changed as its model says, and never one
made in Rust (see [A function that returns an
Inlean.HashMap](rust-functions.md#a-function-that-returns-an-inleanhashmap)).

The model also rests on each element coming back as it went in. For the types whose Rust type
inlean chose, that is part of inlean's trusted conversions. For a type of the crate's own it is the
crate's claim, made in its `types` table (see [Elements](#elements)).

---

[Guide](README.md)

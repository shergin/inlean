# Opaque types

A Rust value that Lean only carries, such as a handle, a parsed URL or an `Arc` of the
program's state, crosses as an opaque type. Declare the type in the block with Lean's
`opaque`, and name its Rust type in `Cargo.toml`. No trait is implemented and no conversion is
written. A function that needs nothing of the type, not even its name, can take a type parameter
instead, with no entry in `Cargo.toml` (see [Generic functions](types.md#generic-functions)).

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

This adds nothing to what is trusted. Lean has no way to look inside a value of a type declared
`opaque Name : Type`, and no way to make one, so compiled code only passes the value on, shares
it and gives it up. A theorem about a function over `Url` therefore holds for every Rust `Url`.
The build fails, and says what to change, when an opaque type in an exported signature or a
field of a generated type has no Rust type in `Cargo.toml`, and when `Cargo.toml` names a Rust
type under `opaque` for a type that the block does not declare `opaque`; a structure or
inductive type of the block belongs under `foreign` (see [Foreign types](foreign-types.md)). A
Rust type that is not `Clone` is reported by rustc at the macro.

Limits: the type must be declared in the block, without parameters (`opaque Handle (α : Type) :
Type` cannot cross). Since nothing can make a value in Lean, the type has no `Inhabited`
instance: `xs[i]!` and `get!` over such values are Lean errors, and `xs[i]?` or a `match` is
used instead. Lean cannot compare, hash or print an opaque value, unless a Rust function does it
for Lean (see [Rust functions in a block](rust-functions.md)); a Rust function can also make one
(see [Foreign types](foreign-types.md)).

## Several Rust types behind one Lean type

An opaque type names one Rust type, so when the values of a Lean type come in several Rust
kinds, such as an `Array Shape` of circles and squares, that Rust type is an enum over them.
Each trusted function over the enum is then the same `match`, which passes the call to the value
the variant holds. [`whichever`](https://crates.io/crates/whichever) writes that `match` from
the trait: with `#[whichever::dispatchable]` on the trait and `#[whichever::dispatch(Shape)]` on
the enum, the enum implements the trait, and `From<Circle>` and `From<Square>` come with it. A
hand-written `impl Shape for AnyShape` is the same code.

```rust
use std::rc::Rc;

#[whichever::dispatchable]
pub trait Shape {
    fn area(&self) -> u32;
}

#[derive(Clone)]
pub struct Circle { pub r: u32 }

#[derive(Clone)]
pub struct Square { pub side: u32 }

impl Shape for Circle {
    fn area(&self) -> u32 { 314 * self.r * self.r / 100 }
}

impl Shape for Square {
    fn area(&self) -> u32 { self.side * self.side }
}

#[whichever::dispatch(Shape)]
#[derive(Clone)]
pub enum AnyShape {
    Circle(Circle),
    Square(Square),
    #[dispatch(deref)]
    Other(Rc<dyn Shape>),
}

inlean::lean!(r#"
opaque Shape : Type

@[extern "shape_area"] opaque Shape.area (s : @& Shape) : UInt32

@[export total_area]
def totalArea (xs : Array Shape) : Nat := (xs.map (·.area.toNat)).sum

theorem totalArea_append (xs ys : Array Shape) :
    totalArea (xs ++ ys) = totalArea xs + totalArea ys := by
  simp [totalArea]
"#);

/// A kind that `AnyShape` does not list, as another crate could define it.
pub struct Triangle { pub base: u32, pub height: u32 }

impl Shape for Triangle {
    fn area(&self) -> u32 { self.base * self.height / 2 }
}

fn main() {
    let shapes = vec![
        AnyShape::from(Circle { r: 10 }),
        AnyShape::from(Square { side: 5 }),
        AnyShape::Other(Rc::new(Triangle { base: 4, height: 3 })),
    ];
    println!("{}", total_area(shapes)); // 345
}
```

```toml
[package.metadata.inlean.opaque]
"Shape" = "crate::AnyShape"

[package.metadata.inlean.trusted]
"Shape.area" = "crate::AnyShape::area"
```

The path is resolved where the block is, so `crate::AnyShape::area` is the trait's method when
the trait is in scope there, as it is here.

The variant `Other` keeps the set of kinds open. A circle or a square is held in the enum
itself, and its `area` is a direct call; any other implementor of `Shape`, such as the
`Triangle` that the enum does not list, is held behind an `Rc`, and its `area` is a call through
a vtable. `totalArea_append` uses nothing about `Shape.area` but that it is a function, and
compiled Lean code cannot look inside an opaque value, so the theorem holds for every
`AnyShape`, kinds that another crate defines later included. What is trusted grows with the
set: the `area` of every kind, listed or not, is trusted to be a function (see [Models and
trust](rust-functions.md#models-and-trust)).

The open variant holds an `Rc` and not a `Box` because the enum must be `Clone`. A trusted
function that returns a `Shape`, declared as in [Opaque types that a Rust function
returns](foreign-types.md#opaque-types-that-a-rust-function-returns), makes the enum part of
what Lean may keep for every thread, so the enum must also be `Sync`. The variant is then
`Other(Arc<dyn Shape + Send + Sync>)`; with the `Rc`, rustc reports "`Rc<(dyn Shape +
'static)>` cannot be shared between threads safely".

---

[Guide](README.md)

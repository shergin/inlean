# Opaque types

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

---

[Guide](README.md)

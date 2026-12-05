# Foreign types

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

## Rules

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
- A Rust type that a bound declaration returns, alone or inside its result, must be `Sync`,
  and so must one that its Rust function gives to a Lean function the declaration takes.
  Lean computes a closed term, such as `Counter.zero.incr`, once and keeps the value for every
  thread, and what a Lean function is given can become part of what it returns. rustc reports
  a type that is not `Sync`, at the macro: "`Rc<()>` cannot be shared between threads
  safely", with the notes "required for `Handle` to implement `KeptByLeanForAllThreads`" and
  "required by a bound in `returned_by_a_trusted_function`", or in
  `given_to_a_lean_function` for a value given to a Lean function. An `inlean::Nat` or
  `inlean::Int` inside it is fine: both are `Sync`. A type that only comes in through an
  export's arguments has no such rule.
- The Rust type is `Clone` and `'static`, as for an opaque type.

Naming a type under `foreign` adds nothing to what is trusted. Without a trusted function, no
compiled code can make a value of the type or read one, as for an opaque type. What is trusted
is the entries under `trusted`, and through them the claim that the Rust type behaves as its
model says under those functions.

No Rust definition is generated for a foreign type, since the crate's type is used, and none
for a type that only its model mentions. A structure of the block may have a field of a
foreign type, and its Rust struct gets a field of the Rust type.

## Opaque types that a Rust function returns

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

---

[Guide](README.md)

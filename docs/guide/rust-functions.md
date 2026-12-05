# Rust functions in a block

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

## What the Rust function receives

The Rust function takes and returns the Rust types of the table of [types at the
boundary](types.md), in their result form:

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

## Models and trust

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

## Testing against the model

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

---

[Guide](README.md)

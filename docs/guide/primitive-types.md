# Your own types

A crate can have a type of its own choosing stand for a Lean type everywhere: in signatures
and in the fields of generated types. The type may come from another crate. Fixed-width
integer libraries such as `ruint`, `primitive-types` or `ethnum` keep their words as `u64` or
`u128` limbs, so a 256-bit integer of one of them can be `BitVec 256` with a copy of four
limbs each way. Implement `inlean::Primitive` on a marker type of the crate, which keeps the
orphan rule out of the way. `Lean` is the type inlean uses by default, `Rust` the one wanted.
For `num-bigint` and `ruint` the markers exist already, in the crate `inlean-numeric` (see
[Big-integer libraries](numeric.md)); the example below is how such a marker is written:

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

The key is the Lean type as written once abbreviations are unfolded, so `abbrev U256 := BitVec
256` is matched by `"BitVec 256"`, and `Unit`, an abbreviation itself, by `"PUnit"`. The path
starts with `crate::` or `::`. A parameter of a primitive type is `impl Pass<T>` like any
other, so it takes the value or a reference to it; a result or a field is the type itself. A
generated type with a field of such a type derives only `Clone`, `Debug` and `PartialEq`,
since nothing more is known about the type. The same works for other Lean types: a primitive
with `type Lean = inlean::Nat` can make `Nat` a 512-bit integer through `Nat::from_limbs` and
`<[u64; 8]>::try_from`. The second fails for a number of more than 512 bits, and there
`from_lean` panics (see [What the conversions must keep
to](#what-the-conversions-must-keep-to)). A number of any size converts through `Nat::limbs`,
which lends the limbs without a copy, and `Nat::from_limbs_iter`; an `Int` through
`Int::is_negative`, `Int::magnitude` and `Int::from_parts`. These are what the markers of
`inlean-numeric` use.

`to_lean` converts a value the caller keeps. A value that is given up goes through
`into_lean(value: Self::Rust) -> Self::Lean`, which by default calls `to_lean`. Implement it
when the value owns something that can move, such as a buffer: a primitive for `String` whose
`Rust` type wraps a `String` can hand that `String` over. Either way the `Lean` value then
moves into Lean without a second copy.

A primitive for a type that Lean passes as a plain number, such as `UInt64` or a structure of
one `UInt64`, crosses as that number and costs what the number costs.

Crossing costs one copy of the limbs, and no allocation for a value below 2^63. Inside Lean a
`BitVec` is a natural number, so an operation on a value of 2^63 or more makes a heap object:
the function above takes about 235 ns per call, against 31 ns for the same formula written
with checked `ruint` operations. The function is written over `Nat` because that is the
plain way to say it with `BitVec`.

## What the conversions must keep to

The conversions undo each other, in both directions, and a value stays what it is while Rust holds
it. Nothing checks any of this: the crate states it by naming the marker in its `Cargo.toml`.

- **From Rust.** `to_lean` and `into_lean` return for every Rust value, and a Rust value that
  goes to Lean and comes back is the same value. A proof about a Lean function covers every value
  of its Lean types, and it says something about the Rust type only if every Rust value is one of
  them.
- **From Lean.** A Lean value that goes to Rust and comes back is the same value. Where the Rust
  type has no value for a Lean value, `from_lean` stops with a panic. It never returns another
  value in its place: it does not saturate, wrap or cut off.
- **In Rust.** A clone of a value of the Rust type is the same value, and a value does not change
  through a shared reference.

The last two matter where a value leaves Lean and comes back within one computation. An
element of a collection of `import Inlean` does: the collection holds the Rust value, and each
read converts it back. Lean proves `(v.push x).back? = some x` for every `x`, and that is true of
the program only if the value read is the value pushed. With a `from_lean` that saturates, a
large `x` would be read back as another number, and the theorem would be false of the program.
With one that panics, the program stops and no answer is wrong. The collection also clones the Rust
value, and Rust code can hold a reference to it: Lean's code takes the clone, and the value at a
later read, for the value that was put in.

---

[Guide](README.md)

# Big-integer libraries

By default a Lean `Nat` is an `inlean::Nat` in Rust, an `Int` an `inlean::Int`, and a
`BitVec 256` a `[u64; 4]`. A crate that computes with `num-bigint` or `ruint` can have that
library's types instead, in every signature and every generated type. The crate
`inlean-numeric` has the primitive types for them (see [Your own types](primitive-types.md)):
markers that implement `inlean::Primitive`, one module for each library. A crate turns on the
feature of its library and names the markers in its `Cargo.toml`:

```toml
[dependencies]
inlean = "0.2"
inlean-numeric = { version = "0.2", features = ["num-bigint-04", "ruint-1"] }

[package.metadata.inlean.types]
"Nat" = "::inlean_numeric::num_bigint_04::BigUint"
"Int" = "::inlean_numeric::num_bigint_04::BigInt"
"BitVec 256" = "::inlean_numeric::ruint_1::U256"
```

```rust
use inlean_numeric::num_bigint_04::num_bigint::{BigInt, BigUint};
use inlean_numeric::ruint_1::ruint::aliases::U256;

inlean::lean! {
    @[export factorial]
    def factorial (n : Nat) : Nat := (List.range n).foldl (fun acc i => acc * (i + 1)) 1

    @[export balance]
    def balance (entries : List Int) : Int := entries.foldl (fun sum x => sum + x) 0

    @[export wrapping_add]
    def wrappingAdd (a b : BitVec 256) : BitVec 256 := a + b
}

fn main() {
    let n = BigUint::from(40u32);
    println!("{}", factorial(&n));          // 815915283247897734345611269596115894272000000000
    let entries = vec![BigInt::from(-7), -(BigInt::from(1u8) << 100u32)];
    println!("{}", balance(&entries));      // -1267650600228229401496703205383
    let sum = wrapping_add(U256::MAX, U256::from(2));
    println!("{sum}");                      // 1
}
```

`factorial` takes a `BigUint` or a reference to one and returns a `BigUint`; `balance` takes a
`Vec<BigInt>`, by value or by reference, and returns a `BigInt`. Each module exports the library
it was built with, as `num_bigint_04::num_bigint` and `ruint_1::ruint`, so the example names the
library's types without a dependency of its own on the library, which might be another version.

## Features

| Feature | Module | Lean type | Marker | Rust type |
| --- | --- | --- | --- | --- |
| `num-bigint-04` | `num_bigint_04` | `Nat`, `Int` | `BigUint`, `BigInt` | `BigUint`, `BigInt` of `num-bigint` 0.4 |
| `num-bigint-05` | `num_bigint_05` | `Nat`, `Int` | `BigUint`, `BigInt` | `BigUint`, `BigInt` of `num-bigint` 0.5 |
| `ruint-1` | `ruint_1` | `BitVec w`, w a multiple of 64 | `Uint<w, w/64>`, and an alias for each of `ruint`'s: `U192`, `U256`, `U320`, `U384`, `U448`, `U512`, `U768`, `U1024`, `U2048`, `U4096` | `Uint<w, w/64>` of `ruint` 1 |
| `ruint-1` | `ruint_1` | `BitVec 64`, `BitVec 128` | `U64`, `U128` | `U64`, `U128` of `ruint` 1 |

A feature is named for a library and its major version, and adds one module. A marker has the
name of the Rust type it gives. `inlean-numeric` is released with `inlean`, at the same version,
so it does not change its major version when a library does: a new major version of a library
is a new feature beside the old one.

`Cargo.toml` takes a path without generic arguments, so a `BitVec` width without an alias of
`ruint_1` gets one of the crate's own, `pub type U704 = inlean_numeric::ruint_1::Uint<704, 11>;`,
named as `"BitVec 704" = "crate::U704"`. A `Uint` whose width is not 64 bits for each limb does not
compile once a crate names it for a `BitVec`. The check is a constant assertion evaluated when the
marker's conversions are instantiated, so a wrong width fails `cargo build` and `cargo test` but not
`cargo check` or rust-analyzer; it concerns only an alias of the crate's own, since the aliases of
`ruint_1` are all exact. `BitVec 64` and `BitVec 128` have markers of their own because inlean gives
them as `u64` and `u128`, not as limbs. `alloy-primitives` exports the types of `ruint`, so its
`U256` is the `U256` of `ruint_1` where it is built with `ruint` 1.

## What is converted, and what is trusted

A value is converted at each crossing, which copies its 64-bit limbs; a number of up to 512 bits
allocates nothing but the result, and a larger one also uses one temporary buffer. Inside Lean a
number is still inlean's own object, and Lean's arithmetic is still inlean's own code: a library
named here is never what Lean computes with.

The conversions of a primitive type must undo each other in both directions (see [What the
conversions must keep to](primitive-types.md#what-the-conversions-must-keep-to)). The markers
convert exactly both ways, with nothing that can fail: every `BigUint` is a `Nat` and every `Nat`
a `BigUint`, every `BigInt` is an `Int` and every `Int` a `BigInt`, and a `Uint` of w bits has
exactly the values of a `BitVec w`, which is checked when the crate is built (see above). So a
collection of `import Inlean` can hold these types, and what is read out of it is what was put
in. The crate has no `unsafe` code.

## In collections

With `"Nat"` named, some operations of the collections of `import Inlean` do not compile, whatever
the elements are: `size` and `isEmpty`, `get?` and `getD` of a `Vec` and a `VecDeque`, and `v[i]`,
`set` and `truncate` of a `Vec`. They take or return a `Nat` of their own, which inlean's functions
have as an `inlean::Nat` and the crate as a `BigUint`, and rustc reports "mismatched types" at the
macro. The other operations work, and `v.toArray.size` is the size. `"Int"` and a `BitVec` named
there break no operation.

A type that the crate names cannot be a key of a map or an element of a set of `import Inlean` (see
[Keys](collections.md#keys)). So with `"Nat"` named, a `HashMap Nat String` fails the build.

## Whole crates

The types are for whole crates. With `"Nat"` named, every `Nat` of every block of the crate is a
`BigUint`: in parameters, results, fields of generated types, and inside an `Option` or a `Vec`.
A parameter takes the library's type or a reference to it, not a machine integer: `factorial(5u32)`
does not compile, and `factorial(BigUint::from(5u32))` does. `inlean-numeric` is a crate apart
from `inlean`, so it cannot implement `From<BigUint>` for `inlean::Nat` (the orphan rule), and
the choice is made once in `Cargo.toml` instead of at each call.

`inlean-numeric` is a separate crate, not features of `inlean`, so that `inlean` keeps no
dependencies outside the project and a library's major version never becomes part of
`inlean`'s API.

`crypto-bigint` is not included: its guarantees of constant time and of zeroized memory would
end at the boundary. Other libraries, such as `malachite`, `rug` and `dashu`, can be added as
features when they are wanted.

---

[Guide](README.md)

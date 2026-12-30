# inlean-numeric

The types of big-integer libraries as the Rust types of Lean's `Nat`, `Int` and `BitVec` in
[inlean](https://github.com/shergin/inlean). By default a Lean `Nat` is an `inlean::Nat` in
Rust, an `Int` an `inlean::Int`, and a `BitVec 256` a `[u64; 4]`. A crate that computes with
`num-bigint` or `ruint` can have that library's types instead, in every signature and every
generated type. Each type of this crate is a marker that implements `inlean::Primitive`; a crate
turns on the feature of its library and names the markers in its `Cargo.toml`:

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

| Feature | Module | Lean type | Rust type |
| --- | --- | --- | --- |
| `num-bigint-04` | `num_bigint_04` | `Nat`, `Int` | `BigUint`, `BigInt` of `num-bigint` 0.4 |
| `num-bigint-05` | `num_bigint_05` | `Nat`, `Int` | `BigUint`, `BigInt` of `num-bigint` 0.5 |
| `ruint-1` | `ruint_1` | `BitVec w`, w a multiple of 64 | `Uint<w, w/64>` of `ruint` 1 |

A feature is named for a library and its major version, and adds one module, which exports the
library it was built with (`num_bigint_04::num_bigint`, `ruint_1::ruint`). A marker has the name
of the Rust type it gives. The markers of `ruint_1` are `Uint<BITS, LIMBS>`, the aliases
`U192` to `U4096` of `ruint`'s widths, and `U64` and `U128` for the two widths inlean gives as
`u64` and `u128`.

The version of this crate is that of `inlean`, and the two are used together at the same
version. A new major version of a library is a new feature beside the old one.

## What is converted, and what is trusted

A value is converted at each crossing, which copies its 64-bit limbs; a number of up to 512 bits
allocates nothing but the result, and a larger one also uses one temporary buffer. Inside Lean a
number is still inlean's own object, and Lean's arithmetic is inlean's own code: a library named
here is never what Lean computes with.

The conversions are exact in both directions, as `inlean::Primitive` asks: a value that goes to
Lean and comes back is the same value, and so is one that goes from Lean to Rust and back. So a
proof about a Lean function covers every value of the Rust type, and a collection of `import
Inlean` gives back the numbers that Lean put in. Every `BigUint` is a `Nat` and the reverse,
every `BigInt` an `Int` and the reverse, and a `Uint` of w bits has exactly the values of a
`BitVec w`. A `Uint` whose width is not 64 bits for each limb does not compile once a crate
names it for a `BitVec`. The check is a constant assertion evaluated when the marker's
conversions are instantiated, so a wrong width fails `cargo build` and `cargo test` but not
`cargo check` or rust-analyzer; it concerns only an alias of the crate's own, since the aliases
of `ruint_1` are all exact. The crate has no `unsafe` code.

The types are for whole crates: with `"Nat"` named, every `Nat` of the crate's blocks is the
library's type, and a parameter takes that type or a reference to it, not a machine integer.

See [Big-integer libraries](https://github.com/shergin/inlean/blob/main/docs/guide/numeric.md)
in the guide.

## License

MIT OR Apache-2.0.

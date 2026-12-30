//! Big-integer types of other crates as the Rust types of Lean's `Nat`, `Int` and `BitVec` in
//! [inlean](https://github.com/shergin/inlean).
//!
//! By default a Lean `Nat` is an [`inlean::Nat`] in Rust, an `Int` an [`inlean::Int`], and a
//! `BitVec 256` a `[u64; 4]`. A crate that computes with a big-integer library can have that
//! library's types instead, in every signature and every generated type. Each type here is a
//! marker that implements [`inlean::Primitive`]; a crate turns on the feature of its library
//! and names the markers in its `Cargo.toml`:
//!
//! ```toml
//! [dependencies]
//! inlean = "0.2"
//! inlean-numeric = { version = "0.2", features = ["num-bigint-04", "ruint-1"] }
//!
//! [package.metadata.inlean.types]
//! "Nat" = "::inlean_numeric::num_bigint_04::BigUint"
//! "Int" = "::inlean_numeric::num_bigint_04::BigInt"
//! "BitVec 256" = "::inlean_numeric::ruint_1::U256"
//! ```
//!
//! A function exported from Lean that takes a `Nat` then takes a `num_bigint::BigUint` or a
//! reference to one, and one that returns a `Nat` returns a `num_bigint::BigUint`.
//!
//! | Feature | Module | Lean type | Rust type |
//! | --- | --- | --- | --- |
//! | `num-bigint-04` | `num_bigint_04` | `Nat`, `Int` | `BigUint`, `BigInt` of `num-bigint` 0.4 |
//! | `num-bigint-05` | `num_bigint_05` | `Nat`, `Int` | `BigUint`, `BigInt` of `num-bigint` 0.5 |
//! | `ruint-1` | `ruint_1` | `BitVec w`, `w` a multiple of 64 | `Uint<w, w / 64>` of `ruint` 1 |
//!
//! A feature is named for a library and its major version, and adds one module. Each module
//! exports the library it was built with, so that a crate can name the library's types
//! without a dependency of its own that might be another version. A marker has the name of
//! the Rust type it gives; the type itself is the one in the exported library, such as
//! `num_bigint_04::num_bigint::BigUint`.
//!
//! The version of this crate is that of `inlean`, and the two are used together at the same
//! version.
//!
//! # What is converted, and what is trusted
//!
//! A value is converted at each crossing, with a copy of its 64-bit limbs. Inside Lean a
//! number stays what inlean makes of it, and Lean's arithmetic runs inlean's own code: a
//! library named here is never what Lean computes with.
//!
//! [`inlean::Primitive`] asks that the two conversions undo each other. A proof about a Lean
//! function covers every value of its Lean types, and says something about a Rust type only if
//! every Rust value is one of them; and a collection of `import Inlean` gives Lean back the
//! number it put in only if the way to Rust and back changes nothing. The markers of this crate
//! convert exactly in both directions: every `BigUint` is a `Nat` and the reverse, every `BigInt`
//! is an `Int` and the reverse, and a `Uint` of `w` bits has exactly the values of a `BitVec w`.
//! The crate has no `unsafe` code.
//!
//! The types are for whole crates: with `"Nat"` named, every `Nat` of the crate's blocks is
//! the library's type, and a parameter takes that type or a reference to it, not a machine
//! integer.

#![forbid(unsafe_code)]

/// `num-bigint` 0.4: `BigUint` for Lean's `Nat` and `BigInt` for Lean's `Int`.
#[cfg(feature = "num-bigint-04")]
pub mod num_bigint_04 {
    /// The `num-bigint` crate the markers of this module are for.
    pub use ::num_bigint_04 as num_bigint;

    include!("num_bigint.rs");
}

/// `num-bigint` 0.5: `BigUint` for Lean's `Nat` and `BigInt` for Lean's `Int`.
#[cfg(feature = "num-bigint-05")]
pub mod num_bigint_05 {
    /// The `num-bigint` crate the markers of this module are for.
    pub use ::num_bigint_05 as num_bigint;

    include!("num_bigint.rs");
}

#[cfg(feature = "ruint-1")]
pub mod ruint_1;

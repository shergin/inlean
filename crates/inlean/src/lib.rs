//! Inline Lean 4 in Rust.
//!
//! [`lean!`] takes Lean code written in a Rust source file, has Lean check it, proofs
//! included, and expands to Rust translated from what Lean's compiler produced for the
//! functions marked `@[export name]`. Nothing of Lean is linked into the program.
//!
//! ```ignore
//! inlean::lean! {
//!     @[export saturating_double]
//!     def saturatingDouble (x : UInt32) : UInt32 :=
//!       if x <= 2147483647 then 2 * x else 4294967295
//!
//!     theorem saturatingDouble_max : saturatingDouble 4294967295 = 4294967295 := by decide
//! }
//!
//! assert_eq!(saturating_double(21), 42);
//! ```
//!
//! A Rust type of the crate takes part at one of three levels, each named in a table of the
//! crate's `Cargo.toml`: converted to a Lean type at each crossing (a [`Primitive`], under
//! `[package.metadata.inlean.types]`), carried unconverted for a type the block declares
//! `opaque` (`[package.metadata.inlean.opaque]`), or carried for a structure or inductive type
//! of the block whose Lean definition is its model (`[package.metadata.inlean.foreign]`). An
//! `@[extern]` declaration of a block runs a Rust function that the crate names under
//! `[package.metadata.inlean.trusted]`, and is trusted, not checked, to compute what the
//! declaration says. The [README](https://github.com/shergin/inlean/blob/main/README.md)
//! describes each.
//!
//! A block that writes `import Inlean` can also use Rust's own `Vec`, `VecDeque`, `HashMap`
//! and `HashSet`: the collection crosses unconverted, its operations run the standard
//! library's code, and proofs use its model in Lean. Nothing is named in `Cargo.toml`; see
//! [Collections](https://github.com/shergin/inlean/blob/main/README.md#collections) in the
//! README.

pub use inlean_macros::{lean, lean_file};
pub use inlean_runtime::{Int, Nat, ParseIntError, ParseNatError, Pass, Primitive, TooLarge};

/// The runtime that generated code calls. Not a public API.
#[doc(hidden)]
pub use inlean_runtime as __rt;

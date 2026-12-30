//! Inline Lean 4 in Rust.
//!
//! [`lean!`] takes Lean code written in a Rust source file, has Lean check it, proofs
//! included, and expands to Rust translated from what Lean's compiler produced for the
//! functions marked `@[export name]`. Nothing of Lean is linked into the program.
//!
//! ```ignore
//! inlean::lean! {
//!     @[export midpoint]
//!     def midpoint (lo hi : UInt32) : UInt32 := lo + (hi - lo) / 2
//!
//!     theorem midpoint_ge (lo hi : UInt32) (h : lo <= hi) : lo <= midpoint lo hi := by
//!       grind [midpoint]
//!
//!     theorem midpoint_le (lo hi : UInt32) (h : lo <= hi) : midpoint lo hi <= hi := by
//!       grind [midpoint]
//! }
//!
//! assert_eq!(midpoint(4_000_000_000, 4_000_000_002), 4_000_000_001);
//! ```
//!
//! With `(lo + hi) / 2` in place of the body, the sum can wrap around, the first theorem is
//! false, and the crate does not compile.
//!
//! # What crosses
//!
//! An exported function takes and returns Rust types: `u32`, `String`, `Vec<T>`, `Option`,
//! `Result`, tuples, `HashMap`, [`Nat`] and [`Int`] for Lean's unbounded numbers, and a struct or an
//! enum for each structure and inductive type of the block. A parameter `impl Pass<T>` takes the
//! value or a reference to it (see [`Pass`]). The guide has the table of [types at the
//! boundary][types].
//!
//! A structure with a proof as a field becomes a struct with private fields that only Lean code
//! can make, so every value of it in Rust satisfies what Lean proved. See [structures that carry a
//! proof][proofs]. An exported function with a type parameter becomes a generic Rust function: the
//! caller chooses the type, which has to be `Clone`, and the function's theorems hold for it. See
//! [generic functions][generic].
//!
//! # Rust types and functions in a block
//!
//! A Rust type of the crate takes part at one of three levels, each named in a table of the
//! crate's `Cargo.toml`: converted to a Lean type at each crossing (a [`Primitive`], under
//! `[package.metadata.inlean.types]`), carried unconverted for a type the block declares
//! `opaque` (`[package.metadata.inlean.opaque]`), or carried for a structure or inductive type
//! of the block whose Lean definition is its model (`[package.metadata.inlean.foreign]`). An
//! `@[extern]` declaration of a block runs a Rust function that the crate names under
//! `[package.metadata.inlean.trusted]`, and is trusted, not checked, to compute what the
//! declaration says. The [guide] describes each, and [Choosing a level][levels] says which
//! to use.
//!
//! A block that writes `import Inlean` can also use Rust's own `Vec`, `VecDeque`, `HashMap`
//! and `HashSet`: the collection crosses unconverted, its operations run the standard
//! library's code, and proofs use its model in Lean. Nothing is named in `Cargo.toml`; see
//! [Collections][collections] in the guide.
//!
//! [guide]: https://github.com/shergin/inlean/blob/main/docs/guide/README.md
//! [types]: https://github.com/shergin/inlean/blob/main/docs/guide/types.md
//! [proofs]: https://github.com/shergin/inlean/blob/main/docs/guide/types.md#structures-that-carry-a-proof
//! [generic]: https://github.com/shergin/inlean/blob/main/docs/guide/types.md#generic-functions
//! [levels]: https://github.com/shergin/inlean/blob/main/docs/guide/choosing-a-level.md
//! [collections]: https://github.com/shergin/inlean/blob/main/docs/guide/collections.md

pub use inlean_macros::{lean, lean_file};
pub use inlean_runtime::{Generic, Int, Limbs, Nat, ParseIntError, ParseNatError, Pass, Primitive, TooLarge};

/// The runtime that generated code calls. Not a public API.
#[doc(hidden)]
pub use inlean_runtime as __rt;

/// The macros as the `lean` crate exports them: their expansions name the runtime through
/// that crate, so that a crate can depend on it alone. Not a public API.
#[doc(hidden)]
pub use inlean_macros::{__lean_crate_lean, __lean_crate_lean_file};

//! Inline Lean 4 in Rust: the [`inlean`] crate under another name.
//!
//! [`lean!`] takes Lean code written in a Rust source file, has Lean check it, proofs
//! included, and expands to Rust translated from what Lean's compiler produced for the
//! functions marked `@[export name]`. Nothing of Lean is linked into the program.
//!
//! ```ignore
//! lean::lean! {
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
//! # This crate and `inlean`
//!
//! The two are one library. Every item of this crate is `inlean`'s, exported again, and the
//! two have the same version. A crate depends on either, and writes that one's name before
//! `lean!`; a type such as [`Nat`] is the same type under both names. This crate is not on
//! crates.io, which reserves the name `lean`, so a crate depends on it through git.
//!
//! What is named for inlean keeps its name whichever crate is used: the tables of a crate's
//! `Cargo.toml` are `[package.metadata.inlean.*]`, the library of collections is
//! `import Inlean`, the environment variables begin with `INLEAN_`, and the results a crate
//! commits are in `.inlean/`. The [guide] writes `inlean::` throughout, and holds for this
//! crate with `lean::` in its place.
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
//! [`lean!`]: macro.lean.html
//! [guide]: https://github.com/shergin/inlean/blob/main/docs/guide/README.md
//! [types]: https://github.com/shergin/inlean/blob/main/docs/guide/types.md
//! [proofs]: https://github.com/shergin/inlean/blob/main/docs/guide/types.md#structures-that-carry-a-proof
//! [generic]: https://github.com/shergin/inlean/blob/main/docs/guide/types.md#generic-functions
//! [levels]: https://github.com/shergin/inlean/blob/main/docs/guide/choosing-a-level.md
//! [collections]: https://github.com/shergin/inlean/blob/main/docs/guide/collections.md

#[doc(inline)]
pub use inlean::{Generic, Int, Limbs, Nat, ParseIntError, ParseNatError, Pass, Primitive, TooLarge};

// The macros of `inlean` name the runtime as `::inlean::__rt` in what they generate, which a
// crate that depends on this one alone cannot resolve. These are the same macros with
// `::lean::__rt` in its place.
#[doc(inline)]
pub use inlean::{__lean_crate_lean as lean, __lean_crate_lean_file as lean_file};

/// The runtime that generated code calls. Not a public API.
#[doc(hidden)]
pub use inlean::__rt;

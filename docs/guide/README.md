# Guide

How to use inlean, one subject per page. The [README](../../README.md) is the overview.

- [Writing a block](blocks.md): the three forms of a block, what Lean code in a block may use,
  and what it cannot use yet.
- [Types at the boundary](types.md): which Rust type each Lean type of an exported function becomes,
  when a value is moved or copied, how a structure carries a proof into Rust, and how an exported
  function is generic.
- [Your own types](primitive-types.md): how a Rust type of the crate's choosing, such as a
  256-bit integer, stands for a Lean type.
- [Big-integer libraries](numeric.md): how `inlean-numeric` makes `Nat`, `Int` and `BitVec` the
  types of `num-bigint` or `ruint`, and what it converts.
- [Opaque types](opaque-types.md): how Lean code carries a Rust value that it never looks
  inside, such as a handle, an `Arc` or an enum over several kinds.
- [Rust functions in a block](rust-functions.md): how a Lean declaration runs as a Rust function
  of the crate, and what that adds to what is trusted.
- [Foreign types](foreign-types.md): how a Rust value stands for a structure or inductive type
  of the block, with Rust functions as its operations.
- [Collections](collections.md): how a block uses Rust's `Vec`, `VecDeque`, `HashMap` and
  `HashSet`, and what can be proved about them.
- [Choosing a level](choosing-a-level.md): which of a primitive, an opaque and a foreign type
  fits a Rust type, and which kind of collection to use.
- [What is proved, and what is trusted](trust.md): what fails the build, and what a theorem in a
  block is about and what it trusts.
- [Building](building.md): adding inlean to a crate, getting Lean, build time, committed results
  and environment variables.

What a user of inlean gets, and how trade-offs between those goals are decided, is in the
[principles](../principles/README.md). How the pieces work, the current status and the
measurements are in [DESIGN.md](../../DESIGN.md).

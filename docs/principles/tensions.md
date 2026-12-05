# Where the principles pull against each other

Each tension has a resolution so far. A new case is decided the same way unless this
section is changed.

**Rust's types against Lean's verified library (2 and 3).** Deeper interoperation asks for
Lean's data structures to *be* Rust's, and Rust's are not verified in Lean. Decided
2026-12-04: for standard containers this is fine. A map backed by Rust's `HashMap`, with a
Lean model it is tested against, is trusted in the same way Lean's own `Array` is. What a
user proves is still about their own definitions, stated in terms of the model. The line
is at building blocks with well-understood behaviour: maps, sets, arrays, strings,
numbers. The user's logic is never trusted, only proved. The first such type is
`Inlean.Map`. Its model keeps insertion order so that the model and the Rust map agree on
every operation, iteration included; a trusted type whose model the implementation cannot
match exactly is not acceptable. The second is `Inlean.UInt`, a fixed-width integer whose
operations are defined by `BitVec`'s and run as native code; there the definitions are
ordinary executable Lean, so the code is tested against them directly and needs no separate
model.

**Zero setup against a small footprint (1 and 5).** No manual step means that the first
block to need Lean on a machine without it downloads Lean, which is large. Results committed
with a crate keep that cost to the author: whoever builds the crate or depends on it needs no
Lean and downloads nothing.

**More types against no partial support (2 and 4).** Every type added to the boundary has
cases that are awkward. The rule: a type is supported in full or rejected by name. A type
that mostly works is not added.

**Rust idiom against Lean's behaviour (2 and 3).** Where Rust and Lean disagree about what
a failure is, Rust's convention is used at the boundary only if no result can differ:
`Except` is `Result`, and a Lean `panic!` is a Rust panic. Anything that would change a
computed value follows Lean.

---

[All principles](README.md).

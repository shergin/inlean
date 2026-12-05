# Where the principles pull against each other

Each tension has a resolution so far. A new case is decided the same way unless this
section is changed.

**Rust's types against Lean's verified library (2 and 3).** Deeper interoperation asks for
Lean's data structures to *be* Rust's, and Rust's are not verified in Lean. Decided
2026-12-04: for standard containers this is fine. A map backed by Rust's `HashMap`, with a
Lean model it is tested against, is trusted in the same way Lean's own `Array` is. What a
user proves is still about their own definitions, stated in terms of the model. The line
is at building blocks with well-understood behaviour: maps, sets, arrays, strings,
numbers. inlean never trusts the user's logic on its own; what a crate may choose to trust
is the next entry. Four such types ship since 2026-12-05: `Vec`, `VecDeque`, `HashMap` and
`HashSet` of Rust's standard library, in the `Inlean` module. A trusted type whose model the
implementation cannot match exactly is not acceptable, and there are two ways to meet that.
The first map of this kind, `Inlean.Map`, removed on 2026-12-04, kept insertion order so
that the model and the Rust map agreed on every operation, iteration included. `HashMap`
is Rust's map as it is, whose order depends on its hash keys and its history, so its model
leaves the order open: a listing is some order of what the map holds. The model is matched
exactly because it claims nothing the map does not keep to.

**Rust code that exists against proofs about all that runs (1 and 3).** A program has Rust
that its Lean code needs: a hash from a library, a type that is already written, an
operation the machine does in one instruction. Translating only Lean code keeps every proof
whole and leaves that Rust out of reach. Decided 2026-12-05: a crate may bind a Lean
declaration to a Rust function, and a type of a block to a Rust type, and what it binds is
trusted, not proved. Principle 3 does not lose, because nothing is trusted that the crate
did not name: each binding is a line in `Cargo.toml`, a block cannot add one, and each
exported function's documentation lists the bindings it reaches. Everything checkable
around a binding is still checked, and a mismatch fails the build. A crate with no binding
is where it was before.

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

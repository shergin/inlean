# Principles

inlean lets a Rust program contain Lean: definitions and their proofs, written where they
are used, checked by Lean, and compiled to Rust with the rest of the application.

These five principles say what a user of inlean gets. Each is an outcome, not a technique.
The techniques that deliver it are listed under it and may change; the outcome may not.
A change that bends a principle changes its file in the same commit.

1. [**It feels like Rust, not like a foreign tool.**](1-feels-like-rust.md)
2. [**Lean values are Rust values.**](2-lean-values-are-rust-values.md)
3. [**What you proved is what runs.**](3-what-you-proved-is-what-runs.md)
4. [**It works exactly, or it fails at compile time and says why.**](4-works-exactly-or-fails.md)
5. [**Lean stays out of your program.**](5-lean-stays-out.md)

Each principle has a file of its own with the same parts. *Why* is the failure it prevents.
*Consequences* are what follows for the design. *Not this* is what it rules out. *Held by*
names the tests that would fail if it stopped being true. *Spelled today* ties it to the
current code; that part may go stale, the rest must not.

The principles sometimes pull against each other. How each such case has been decided is in
[tensions.md](tensions.md), and a new case is decided the same way unless that file changes.

How the pieces work is in [DESIGN.md](../../DESIGN.md). How to use them is in the
[guide](../guide/README.md); the [README](../../README.md) is the overview.

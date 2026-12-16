# inlean-macros

The procedural macros of [inlean](https://github.com/shergin/inlean): `lean!` and
`lean_file!`. Each recovers the exact Lean text of its block, reads the crate's options from
its `Cargo.toml`, hands both to `inlean-codegen` and returns the Rust that comes back, with
Lean's errors placed at the offending line of the Rust file.

This crate is an implementation detail of inlean: depend on `inlean` or `lean`, not on it. The
expanded code names the runtime through the crate the macro was reached by (`inlean`, or `lean`
for the hidden pair of the same macros that the `lean` crate exports), so it compiles only in a
crate that depends on one of them. The [guide] describes what the macros accept and produce.

[guide]: https://github.com/shergin/inlean/blob/main/docs/guide/README.md

## License

MIT OR Apache-2.0.

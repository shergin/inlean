# inlean-macros

The procedural macros of [inlean](https://github.com/shergin/inlean): `lean!` and
`lean_file!`. Each recovers the exact Lean text of its block, reads the crate's options from
its `Cargo.toml`, hands both to `inlean-codegen` and returns the Rust that comes back, with
Lean's errors placed at the offending line of the Rust file.

This crate is an implementation detail of inlean. The expanded code refers to the runtime
through the `inlean` crate, so it compiles only there: depend on `inlean` instead. The
[guide](https://github.com/shergin/inlean/blob/main/docs/guide/README.md) describes what the
macros accept and produce.

## License

MIT OR Apache-2.0.

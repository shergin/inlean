# inlean-codegen

The engine behind the macros of [inlean](https://github.com/shergin/inlean). It runs Lean 4
on a snippet and translates the compiler IR of the snippet's exported functions to Rust that
calls `inlean-runtime`. It also finds or downloads the pinned Lean toolchain, reads a crate's
`[package.metadata.inlean]` options, rejects code that breaks the trust policy (`sorry`, extra
axioms, `unsafe`, an `@[extern]` declaration the crate does not name), checks the crate's
primitive, opaque and foreign types, its trusted functions and the use of the library's
collections, and keeps results in the local cache and in a crate's committed `.inlean/`
directory.

The Lean side is in `lean/`: `Driver.lean` elaborates a snippet and prints Lean's messages and
IR as JSON, and `Inlean.lean` is the library a block reaches with `import Inlean`: Rust's
`Vec`, `VecDeque`, `HashMap` and `HashSet` with their models.

This crate is an implementation detail of inlean, and its API may change in any release:
depend on `inlean` instead. See the
[guide](https://github.com/shergin/inlean/blob/main/docs/guide/README.md) for usage and
[DESIGN.md](https://github.com/shergin/inlean/blob/main/DESIGN.md#architecture) for how the
translation works.

## License

MIT OR Apache-2.0.

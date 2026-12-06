//! End-to-end tests of `inlean-numeric`: this crate's `Cargo.toml` names the types of
//! `num-bigint` 0.5 for `Nat` and `Int`, and those of `ruint` 1 for `BitVec` of 64, 128, 256
//! and 512 bits. The assertions are in `tests/`.

pub mod lean {
    inlean::lean_file!("lean/numeric.lean");
}

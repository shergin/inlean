//! End-to-end tests of `inlean-numeric`: this crate's `Cargo.toml` names the library types
//! for `Nat`, `Int` and `BitVec 256`. The assertions are in `tests/`.

inlean::lean! {
    @[export smoke_pow] def smokePow (b : Nat) (e : Nat) : Nat := b ^ e
    @[export smoke_neg] def smokeNeg (i : Int) : Int := -i * 3
    @[export smoke_add] def smokeAdd (a b : BitVec 256) : BitVec 256 := a + b
}

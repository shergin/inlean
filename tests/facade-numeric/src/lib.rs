//! A block written with `lean::` in a crate whose `Cargo.toml` makes `Nat` the `BigUint` of
//! `num-bigint` 0.4, through `inlean-numeric`. The assertions are in `tests/`.

lean::lean! {
    @[export factorial]
    def factorial (n : Nat) : Nat := (List.range n).foldl (fun acc i => acc * (i + 1)) 1

    @[export nat_digits]
    def natDigits (n : Nat) : String := toString n
}

// "Testing against the model" in `docs/guide/rust-functions.md`: the block of the first example
// of the page with the model's export added, and the test of the page, which `cargo test` runs.

/// `a * b / c` in 128 bits; `None` when `c` is zero or the quotient needs more than 64 bits.
pub fn mul_div(a: u64, b: u64, c: u64) -> Option<u64> {
    if c == 0 {
        return None;
    }
    u64::try_from(a as u128 * b as u128 / c as u128).ok()
}

inlean::lean!(r#"
def mulDivSpec (a b c : BitVec 64) : Option (BitVec 64) :=
  if c.toNat = 0 ∨ 2 ^ 64 ≤ a.toNat * b.toNat / c.toNat then none
  else some (BitVec.ofNat 64 (a.toNat * b.toNat / c.toNat))

@[extern "mul_div"]
def mulDiv (a b c : BitVec 64) : Option (BitVec 64) := mulDivSpec a b c

@[export quote]
def quote (amount price scale : BitVec 64) : Option (BitVec 64) := mulDiv amount price scale

@[export mul_div_model]
def mulDivModel (a b c : BitVec 64) : Option (BitVec 64) := mulDivSpec a b c
"#);

#[test]
fn mul_div_matches_its_model() {
    for (a, b, c) in [(0, 0, 0), (7, 9, 4), (u64::MAX, 2, 1), (u64::MAX, u64::MAX, u64::MAX)] {
        assert_eq!(mul_div(a, b, c), mul_div_model(a, b, c));
    }
}

fn main() {
    assert_eq!(quote(7, 9, 4), mul_div_model(7, 9, 4));
}

pub struct U256Primitive;

impl inlean::Primitive for U256Primitive {
    type Lean = [u64; 4];
    type Rust = ruint::aliases::U256;
    fn to_lean(value: &Self::Rust) -> [u64; 4] { *value.as_limbs() }
    fn from_lean(limbs: [u64; 4]) -> Self::Rust { ruint::aliases::U256::from_limbs(limbs) }
}

inlean::lean! {
    @[export amount_out]
    def amountOut (amountIn reserveIn reserveOut : BitVec 256) : Option (BitVec 256) :=
      let a := amountIn.toNat * 997
      let n := a * reserveOut.toNat
      let d := reserveIn.toNat * 1000 + a
      if d == 0 || n >= 2 ^ 256 || d >= 2 ^ 256 then none else some (BitVec.ofNat 256 (n / d))
}

// amount_out(U256::from(1000u64), &reserve_in, reserve_out) is an Option<U256>

// The example above, from `docs/guide/primitive-types.md`, has no `main`; this one makes the call
// its last line describes.
fn main() {
    use ruint::aliases::U256;
    let reserve_in = U256::from(1_000_000u64);
    let reserve_out = U256::from(2_000_000u64);
    let out: Option<U256> = amount_out(U256::from(1000u64), &reserve_in, reserve_out);
    assert_eq!(out, Some(U256::from(1992u64)));
    assert_eq!(amount_out(U256::ZERO, U256::ZERO, U256::MAX), None);
}

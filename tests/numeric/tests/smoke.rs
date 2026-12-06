use inlean_numeric::num_bigint_05::num_bigint::{BigInt, BigUint};
use inlean_numeric::ruint_1::ruint::aliases::U256;
use inlean_numeric_tests::*;

#[test]
fn smoke() {
    let two = BigUint::from(2u8);
    assert_eq!(smoke_pow(&two, BigUint::from(300u16)), BigUint::from(1u8) << 300u32);
    let big = BigInt::from(1u8) << 100u32;
    assert_eq!(smoke_neg(&big), -(&big * BigInt::from(3)));
    assert_eq!(smoke_neg(BigInt::from(-5)), BigInt::from(15));
    assert_eq!(smoke_add(U256::MAX, U256::from(2u8)), U256::from(1u8));
}

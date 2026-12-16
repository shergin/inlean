//! `Nat` crosses as `num-bigint`'s `BigUint` in a crate that uses `lean`.

use inlean_facade_numeric::{factorial, nat_digits};
use inlean_numeric::num_bigint_04::num_bigint::BigUint;

#[test]
fn nat_is_big_uint() {
    let f: BigUint = factorial(BigUint::from(30u8));
    assert_eq!(f.to_string(), "265252859812191058636308480000000");
    assert_eq!(nat_digits(f), "265252859812191058636308480000000");
}

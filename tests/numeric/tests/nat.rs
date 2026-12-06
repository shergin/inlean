//! Lean's `Nat` as `num_bigint::BigUint`: arguments by value and by reference, results, and
//! arithmetic on both sides of the scalar boundary (2^63) checked against `num-bigint`.

mod common;

use common::*;
use inlean_numeric_tests::lean::*;

fn gcd(mut a: BigUint, mut b: BigUint) -> BigUint {
    while b != BigUint::default() {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}

#[test]
fn values_and_references_are_both_accepted() {
    let a = pow2(100);
    let b = BigUint::from(5u8);
    let expected = &a + &b;
    let by_value: BigUint = num_nat_add(a.clone(), b.clone());
    assert_eq!(by_value, expected);
    assert_eq!(num_nat_add(&a, &b), expected);
    assert_eq!(num_nat_add(a.clone(), &b), expected);
    assert_eq!(num_nat_add(&a, b.clone()), expected);
    // The caller's values are untouched.
    assert_eq!(a, pow2(100));
    assert_eq!(b, BigUint::from(5u8));
}

#[test]
fn digits_agree_with_lean() {
    for n in naturals() {
        assert_eq!(num_nat_digits(&n), n.to_string());
        assert_eq!(num_nat_of_digits(n.to_string()), n);
        no_leaks("num_nat_digits", || num_nat_digits(&n));
    }
    for v in [0, 1, u32::MAX as u64, 1 << 63, u64::MAX] {
        assert_eq!(num_nat_of_u64(v), BigUint::from(v));
    }
}

#[test]
fn add_sub_mul() {
    let values = naturals();
    for a in &values {
        for b in &values {
            assert_eq!(num_nat_add(a, b), a + b, "{a} + {b}");
            let difference = if a >= b { a - b } else { BigUint::default() };
            assert_eq!(num_nat_sub(a, b), difference, "{a} - {b}");
            assert_eq!(num_nat_mul(a, b), a * b, "{a} * {b}");
        }
    }
    no_leaks("arithmetic", || {
        num_nat_add(&values[20], &values[30]);
        num_nat_sub(&values[30], &values[20]);
        num_nat_mul(&values[30], &values[30]);
    });
}

#[test]
fn across_the_scalar_boundary() {
    let below = BigUint::from(i64::MAX as u64); // 2^63 - 1, the largest scalar
    let one = BigUint::from(1u8);
    // Small plus small giving big, and big minus small giving small.
    assert_eq!(num_nat_add(&below, &one), pow2(63));
    assert_eq!(num_nat_sub(pow2(63), &one), below);
    // Big minus big giving small, and giving zero.
    assert_eq!(num_nat_sub(pow2(200) + 5u8, pow2(200)), BigUint::from(5u8));
    assert_eq!(num_nat_sub(pow2(64), pow2(64) - 1u8), one);
    assert_eq!(num_nat_sub(pow2(64), pow2(64)), BigUint::default());
    assert_eq!(num_nat_sub(pow2(64), pow2(65)), BigUint::default());
    // Small times small giving big, and big divided giving small.
    assert_eq!(num_nat_mul(BigUint::from(u32::MAX), BigUint::from(u32::MAX) + 2u8), pow2(64) - 1u8);
    assert_eq!(num_nat_mul(pow2(32), pow2(32)), pow2(64));
    assert_eq!(num_nat_div(pow2(300), pow2(299)), BigUint::from(2u8));
    assert_eq!(num_nat_mod(pow2(300) + 7u8, pow2(64)), BigUint::from(7u8));
}

#[test]
fn pow() {
    for b in [0u32, 1, 2, 3, 10, 255, 65_537, u32::MAX] {
        for e in (0u32..=70).chain([100, 127, 128, 129, 500]) {
            let base = BigUint::from(b);
            assert_eq!(num_nat_pow(&base, BigUint::from(e)), base.pow(e), "{b} ^ {e}");
        }
    }
    for b in naturals() {
        for e in 0u32..=4 {
            assert_eq!(num_nat_pow(&b, BigUint::from(e)), b.pow(e), "{b} ^ {e}");
        }
    }
    no_leaks("num_nat_pow", || num_nat_pow(BigUint::from(3u8), BigUint::from(1000u16)));
}

#[test]
fn div_mod_gcd() {
    let values = naturals();
    for a in &values {
        for b in &values {
            let (q, r) = if *b == BigUint::default() { (BigUint::default(), a.clone()) } else { (a / b, a % b) };
            assert_eq!(num_nat_div(a, b), q, "{a} / {b}");
            assert_eq!(num_nat_mod(a, b), r, "{a} % {b}");
            assert_eq!(num_nat_gcd(a, b), gcd(a.clone(), b.clone()), "gcd {a} {b}");
        }
    }
    // A gcd that is large, of numbers that share a large factor.
    let f = nat("340282366920938463463374607431768211507"); // 2^128 + 51, odd
    assert_eq!(num_nat_gcd(&f * 6u8, &f * 35u8), f);
    assert_eq!(num_nat_gcd(&f * &f, pow2(64) * &f), f);
    no_leaks("num_nat_gcd", || num_nat_gcd(&f * 6u8, &f * 35u8));
}

#[test]
fn random_operands() {
    let mut rng = Rng(7);
    for _ in 0..300 {
        let a = rng.nat(9);
        let b = rng.nat(9);
        assert_eq!(num_nat_add(&a, &b), &a + &b);
        assert_eq!(num_nat_mul(&a, &b), &a * &b);
        let difference = if a >= b { &a - &b } else { BigUint::default() };
        assert_eq!(num_nat_sub(&a, &b), difference);
        if b != BigUint::default() {
            assert_eq!(num_nat_div(&a, &b), &a / &b);
            assert_eq!(num_nat_mod(&a, &b), &a % &b);
        }
    }
}

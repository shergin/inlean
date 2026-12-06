//! Lean's `Int` as `num_bigint::BigInt`: arithmetic with every sign combination and on both
//! sides of the scalar boundary (the 32-bit range), and each of Lean's divisions, checked
//! against `num-bigint`, whose `/` and `%` truncate.

mod common;

use common::*;
use inlean_numeric_tests::lean::*;

fn zero() -> BigInt {
    BigInt::default()
}

/// Truncating division: Lean's `Int.tdiv` and `Int.tmod`. Division by zero gives zero and
/// leaves `a`.
fn tdiv(a: &BigInt, b: &BigInt) -> (BigInt, BigInt) {
    if *b == zero() {
        (zero(), a.clone())
    } else {
        (a / b, a % b)
    }
}

/// Floor division: the remainder has the sign of `b`.
fn fdiv(a: &BigInt, b: &BigInt) -> (BigInt, BigInt) {
    let (q, r) = tdiv(a, b);
    if *b != zero() && r != zero() && (r < zero()) != (*b < zero()) {
        (q - 1, r + b)
    } else {
        (q, r)
    }
}

/// Euclidean division (Lean's `/` and `%`): the remainder is never negative.
fn ediv(a: &BigInt, b: &BigInt) -> (BigInt, BigInt) {
    let (q, r) = tdiv(a, b);
    if *b != zero() && r < zero() {
        if *b > zero() {
            (q - 1, r + b)
        } else {
            (q + 1, r - b)
        }
    } else {
        (q, r)
    }
}

/// Balanced division by a natural number: the remainder is in `[-m/2, m/2)`, as Lean's
/// `Int.bdiv` and `Int.bmod` define it.
fn bdiv(a: &BigInt, m: &BigUint) -> (BigInt, BigInt) {
    let m = BigInt::from(m.clone());
    let (q, r) = ediv(a, &m);
    if m == zero() {
        return (zero(), r);
    }
    let half = (&m + 1) / 2;
    if r < half {
        (q, r)
    } else {
        (q + 1, r - m)
    }
}

#[test]
fn values_and_references_are_both_accepted() {
    let a = -(BigInt::from(1u8) << 100u32);
    let b = BigInt::from(-5);
    let expected = &a - &b;
    let by_value: BigInt = num_int_sub(a.clone(), b.clone());
    assert_eq!(by_value, expected);
    assert_eq!(num_int_sub(&a, &b), expected);
    assert_eq!(num_int_sub(a.clone(), &b), expected);
    assert_eq!(num_int_sub(&a, b.clone()), expected);
    assert_eq!(num_int_neg(&a), BigInt::from(1u8) << 100u32);
    assert_eq!(num_int_neg(a), BigInt::from(1u8) << 100u32);
}

#[test]
fn digits_agree_with_lean() {
    for i in integers() {
        assert_eq!(num_int_digits(&i), i.to_string());
        assert_eq!(num_int_of_digits(i.to_string()), i);
        assert_eq!(num_int_nat_abs(&i), i.magnitude().clone());
        let to_nat = if i < zero() { BigUint::default() } else { i.magnitude().clone() };
        assert_eq!(num_int_to_nat(&i), to_nat);
        no_leaks("num_int_digits", || num_int_digits(&i));
    }
    // Zero has no sign whichever way it is built.
    for z in [BigInt::from_biguint(Sign::Minus, BigUint::default()), BigInt::from_biguint(Sign::Plus, BigUint::default())] {
        assert_eq!(num_int_digits(&z), "0");
        assert_eq!(num_int_neg(&z).sign(), Sign::NoSign);
    }
}

#[test]
fn add_sub_mul_neg_with_every_sign() {
    let values = integers();
    for a in &values {
        assert_eq!(num_int_neg(a), -a, "-{a}");
        for b in &values {
            assert_eq!(num_int_add(a, b), a + b, "{a} + {b}");
            assert_eq!(num_int_sub(a, b), a - b, "{a} - {b}");
            assert_eq!(num_int_mul(a, b), a * b, "{a} * {b}");
        }
    }
    no_leaks("arithmetic", || {
        num_int_add(&values[20], &values[31]);
        num_int_sub(&values[31], &values[40]);
        num_int_mul(&values[40], &values[41]);
        num_int_neg(&values[41]);
    });
}

#[test]
fn across_the_scalar_boundary() {
    let max = BigInt::from(i32::MAX);
    let min = BigInt::from(i32::MIN);
    let one = BigInt::from(1);
    assert_eq!(num_int_add(&max, &one), BigInt::from(i32::MAX as i64 + 1));
    assert_eq!(num_int_sub(&min, &one), BigInt::from(i32::MIN as i64 - 1));
    assert_eq!(num_int_sub(BigInt::from(i32::MAX as i64 + 1), &one), max);
    assert_eq!(num_int_add(BigInt::from(i32::MIN as i64 - 1), &one), min);
    assert_eq!(num_int_neg(&min), BigInt::from(-(i32::MIN as i64)));
    assert_eq!(num_int_neg(BigInt::from(-(i32::MIN as i64))), min);
    assert_eq!(num_int_mul(BigInt::from(65_536), BigInt::from(-32_768)), min);
    assert_eq!(num_int_mul(BigInt::from(65_536), BigInt::from(32_768)), BigInt::from(1i64 << 31));
    // Big minus big giving small, of each sign.
    let big = BigInt::from(1u8) << 200u32;
    assert_eq!(num_int_sub(&big + 3, &big), BigInt::from(3));
    assert_eq!(num_int_sub(&big, &big + 3), BigInt::from(-3));
    assert_eq!(num_int_add(-&big, &big + 1), one);
    assert_eq!(num_int_add(-&big, &big), zero());
    // Differences of naturals that go below zero.
    assert_eq!(num_nat_diff(BigUint::from(3u8), pow2(70)), BigInt::from(3) - (BigInt::from(1u8) << 70u32));
    assert_eq!(num_nat_diff(pow2(70), pow2(70)), zero());
}

#[test]
fn pow() {
    for b in [-3i64, -2, -1, 0, 1, 2, 7, i32::MIN as i64, -(1 << 40)] {
        for e in 0u32..=40 {
            let base = BigInt::from(b);
            assert_eq!(num_int_pow(&base, BigUint::from(e)), base.pow(e), "{b} ^ {e}");
        }
    }
}

#[test]
fn every_division_with_every_sign() {
    let values = integers();
    for a in &values {
        for b in &values {
            let t = tdiv(a, b);
            let f = fdiv(a, b);
            let e = ediv(a, b);
            assert_eq!(num_int_tdiv(a, b), t, "tdiv {a} {b}");
            assert_eq!(num_int_fdiv(a, b), f, "fdiv {a} {b}");
            assert_eq!(num_int_ediv(a, b), e, "ediv {a} {b}");
            if *b != zero() {
                for (q, r) in [&t, &f, &e] {
                    assert_eq!(&(q * b) + r, *a, "{a} / {b}");
                    assert!(r.magnitude() < b.magnitude());
                }
                assert!(e.1 >= zero());
            }
        }
    }
    no_leaks("divisions", || {
        num_int_tdiv(&values[30], &values[11]);
        num_int_fdiv(&values[30], &values[11]);
        num_int_ediv(&values[30], &values[11]);
    });
}

#[test]
fn small_divisions_spelled_out() {
    let i = |v: i64| BigInt::from(v);
    // 7 and -7 by 2 and -2, which tell the three divisions apart.
    let cases = [
        (7, 2, (3, 1), (3, 1), (3, 1)),
        (-7, 2, (-3, -1), (-4, 1), (-4, 1)),
        (7, -2, (-3, 1), (-4, -1), (-3, 1)),
        (-7, -2, (3, -1), (3, -1), (4, 1)),
        (7, 0, (0, 7), (0, 7), (0, 7)),
        (-7, 0, (0, -7), (0, -7), (0, -7)),
    ];
    for (a, b, t, f, e) in cases {
        assert_eq!(num_int_tdiv(i(a), i(b)), (i(t.0), i(t.1)), "tdiv {a} {b}");
        assert_eq!(num_int_fdiv(i(a), i(b)), (i(f.0), i(f.1)), "fdiv {a} {b}");
        assert_eq!(num_int_ediv(i(a), i(b)), (i(e.0), i(e.1)), "ediv {a} {b}");
    }
    // i32::MIN / -1 leaves the scalars.
    assert_eq!(num_int_tdiv(i(i32::MIN as i64), i(-1)), (i(1 << 31), i(0)));
}

#[test]
fn balanced_division() {
    let moduli: Vec<BigUint> =
        [0u64, 1, 2, 3, 4, 7, 10, 1 << 31, 1 << 32, u64::MAX].into_iter().map(BigUint::from).chain([pow2(64), pow2(100) + 1u8]).collect();
    for a in integers() {
        for m in &moduli {
            let expected = bdiv(&a, m);
            assert_eq!(num_int_bdiv(&a, m), expected, "bdiv {a} {m}");
            if *m != BigUint::default() {
                let m = BigInt::from(m.clone());
                assert_eq!(&expected.0 * &m + &expected.1, a);
            }
        }
    }
    let i = |v: i64| BigInt::from(v);
    assert_eq!(num_int_bdiv(i(7), BigUint::from(4u8)), (i(2), i(-1)));
    assert_eq!(num_int_bdiv(i(5), BigUint::from(4u8)), (i(1), i(1)));
    assert_eq!(num_int_bdiv(i(6), BigUint::from(4u8)), (i(2), i(-2)));
    assert_eq!(num_int_bdiv(i(-6), BigUint::from(4u8)), (i(-1), i(-2)));
}

#[test]
fn random_operands() {
    let mut rng = Rng(11);
    for _ in 0..300 {
        let a = rng.int(7);
        let b = rng.int(7);
        assert_eq!(num_int_add(&a, &b), &a + &b);
        assert_eq!(num_int_sub(&a, &b), &a - &b);
        assert_eq!(num_int_mul(&a, &b), &a * &b);
        assert_eq!(num_int_tdiv(&a, &b), tdiv(&a, &b));
        assert_eq!(num_int_fdiv(&a, &b), fdiv(&a, &b));
        assert_eq!(num_int_ediv(&a, &b), ediv(&a, &b));
    }
}

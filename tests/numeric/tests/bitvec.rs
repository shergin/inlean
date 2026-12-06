//! Lean's `BitVec` of 64, 128, 256 and 512 bits as `ruint`'s `U64`, `U128`, `U256` and
//! `U512`: wrapping arithmetic checked against `ruint` and the machine integers, and the
//! conversions to and from `Nat` and `Int` checked against `num-bigint`.

mod common;

use common::*;
use inlean_numeric_tests::lean::*;

/// `x mod 2^bits` of an integer, as Lean's `BitVec.ofInt` takes it.
fn wrap(x: &BigInt, bits: u32) -> BigUint {
    let m = BigInt::from(pow2(bits));
    let r = ((x % &m) + &m) % &m;
    r.magnitude().clone()
}

#[test]
fn values_and_references_are_both_accepted() {
    let a = U256::MAX;
    let b = U256::from(2u64);
    let by_value: U256 = num_bv256_add(a, b);
    assert_eq!(by_value, U256::from(1u64));
    assert_eq!(num_bv256_add(&a, &b), by_value);
    assert_eq!(num_bv256_add(a, &b), by_value);
    assert_eq!(num_bv256_add(&a, b), by_value);
}

#[test]
fn u256_wrapping_arithmetic() {
    let values = words();
    for a in &values {
        assert_eq!(num_bv256_neg(a), a.wrapping_neg(), "-{a}");
        for b in &values {
            assert_eq!(num_bv256_add(a, b), a.wrapping_add(*b), "{a} + {b}");
            assert_eq!(num_bv256_mul(a, b), a.wrapping_mul(*b), "{a} * {b}");
            // And against num-bigint, which does not wrap by itself.
            let sum = (via::<BigUint>(a) + via::<BigUint>(b)) % pow2(256);
            assert_eq!(via::<BigUint>(num_bv256_add(a, b)), sum);
            let product = (via::<BigUint>(a) * via::<BigUint>(b)) % pow2(256);
            assert_eq!(via::<BigUint>(num_bv256_mul(a, b)), product);
        }
    }
    no_leaks("u256", || {
        num_bv256_add(U256::MAX, U256::MAX);
        num_bv256_mul(U256::MAX, U256::MAX);
    });
}

#[test]
fn u256_to_and_from_nat_and_int() {
    for x in words() {
        let n = via::<BigUint>(x);
        assert_eq!(num_bv256_to_nat(x), n);
        assert_eq!(num_bv256_of_nat(&n), x);
        let signed = if x.bit(255) { BigInt::from(n.clone()) - BigInt::from(pow2(256)) } else { BigInt::from(n.clone()) };
        assert_eq!(num_bv256_to_int(x), signed, "toInt {x}");
        assert_eq!(num_bv256_of_int(&signed), x);
    }
    // Reduced modulo 2^256 on the way in.
    for n in naturals().into_iter().chain([pow2(256) * 3u8 + 5u8, pow2(1000) - 1u8]) {
        assert_eq!(num_bv256_of_nat(&n), via::<U256>(&n % pow2(256)), "ofNat {n}");
    }
    for i in integers() {
        assert_eq!(num_bv256_of_int(&i), via::<U256>(wrap(&i, 256)), "ofInt {i}");
    }
    assert_eq!(num_bv256_of_int(BigInt::from(-1)), U256::MAX);
    no_leaks("u256 conversions", || {
        num_bv256_of_nat(pow2(300) + 1u8);
        num_bv256_to_int(U256::MAX);
    });
}

#[test]
fn u64_and_u128() {
    let mut rng = Rng(64);
    let mut small: Vec<u64> = vec![0, 1, 2, u32::MAX as u64, 1 << 32, 1 << 63, u64::MAX];
    small.extend((0..10).map(|_| rng.next()));
    for &a in &small {
        assert_eq!(num_bv64_to_nat(U64::from(a)), BigUint::from(a));
        for &b in &small {
            let sum: U64 = num_bv64_add(U64::from(a), U64::from(b));
            assert_eq!(sum, U64::from(a.wrapping_add(b)), "{a} + {b}");
            assert_eq!(num_bv64_mul(&U64::from(a), &U64::from(b)), U64::from(a.wrapping_mul(b)), "{a} * {b}");
        }
    }
    let mut wide: Vec<u128> = vec![0, 1, u64::MAX as u128, 1 << 64, (1 << 64) + 1, 1 << 127, u128::MAX];
    wide.extend((0..10).map(|_| (rng.next() as u128) << 64 | rng.next() as u128));
    for &a in &wide {
        assert_eq!(num_bv128_to_nat(U128::from(a)), BigUint::from(a));
        for &b in &wide {
            let sum: U128 = num_bv128_add(U128::from(a), U128::from(b));
            assert_eq!(sum, U128::from(a.wrapping_add(b)), "{a} + {b}");
            assert_eq!(num_bv128_mul(&U128::from(a), &U128::from(b)), U128::from(a.wrapping_mul(b)), "{a} * {b}");
        }
    }
    no_leaks("u64 and u128", || {
        num_bv64_mul(U64::MAX, U64::MAX);
        num_bv128_mul(U128::MAX, U128::MAX);
        num_bv128_to_nat(U128::MAX);
    });
}

#[test]
fn u512() {
    let values: Vec<U512> = words()
        .into_iter()
        .map(|w| via::<U512>(w))
        .chain([U512::MAX, U512::from_limbs([0, 0, 0, 0, 1, 0, 0, 0]), U512::from_limbs([0, 0, 0, 0, 0, 0, 0, 1 << 63])])
        .collect();
    for a in &values {
        for b in &values {
            assert_eq!(num_bv512_add(a, b), a.wrapping_add(*b));
            assert_eq!(num_bv512_mul(a, b), a.wrapping_mul(*b));
        }
    }
    let words = words();
    for hi in &words {
        for lo in &words {
            // `hi ++ lo` puts the limbs of `lo` first.
            let mut limbs = [0u64; 8];
            limbs[..4].copy_from_slice(hi.as_limbs());
            limbs.rotate_left(4);
            limbs[..4].copy_from_slice(lo.as_limbs());
            let joined: U512 = num_bv512_append(hi, lo);
            assert_eq!(joined, U512::from_limbs(limbs));
            assert_eq!(via::<BigUint>(joined), (via::<BigUint>(hi) << 256u32) + via::<BigUint>(lo));
            assert_eq!(num_bv512_halves(joined), (*hi, *lo));
            // The full product of two 256-bit values fits in 512 bits.
            assert_eq!(via::<BigUint>(num_bv512_wide_mul(hi, lo)), via::<BigUint>(hi) * via::<BigUint>(lo));
        }
    }
    no_leaks("u512", || {
        num_bv512_mul(U512::MAX, U512::MAX);
        num_bv512_halves(U512::MAX);
    });
}

#[test]
fn every_width_in_one_signature() {
    let a = U64::MAX;
    let b = U128::MAX;
    let c = U256::MAX;
    let expected = via::<BigUint>(a) + via::<BigUint>(b) + via::<BigUint>(c);
    let sum: U512 = num_bv_widths(a, &b, c);
    assert_eq!(via::<BigUint>(sum), expected);
    assert_eq!(num_bv_widths(&U64::from(1u64), U128::from(2u64), &U256::from(3u64)), U512::from(6u64));
    no_leaks("num_bv_widths", || num_bv_widths(a, b, c));
}

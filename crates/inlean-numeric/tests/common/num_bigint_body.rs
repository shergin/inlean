// The tests of one `num-bigint` release. `tests/num_bigint.rs` includes this file in a module
// that has imported the release as `num_bigint` and its markers as `NatMarker` and
// `IntMarker`.

use crate::common::{boundaries, le_bytes, Rng};
use inlean::Primitive;
use num_bigint::Sign;

/// The library's number with these limbs, built from bytes rather than through the adapter.
fn biguint(limbs: &[u64]) -> num_bigint::BigUint {
    num_bigint::BigUint::from_bytes_le(&le_bytes(limbs))
}

fn bigint(negative: bool, limbs: &[u64]) -> num_bigint::BigInt {
    let sign = if negative { Sign::Minus } else { Sign::Plus };
    num_bigint::BigInt::from_biguint(sign, biguint(limbs))
}

/// The limbs without leading zeros.
fn trimmed(limbs: &[u64]) -> Vec<u64> {
    let len = limbs.iter().rposition(|&l| l != 0).map_or(0, |i| i + 1);
    limbs[..len].to_vec()
}

/// Every check of one natural number, given as limbs that may have leading zeros.
fn check_nat(limbs: &[u64]) {
    let x = biguint(limbs);
    let digits = x.to_string();
    let context = format!("BigUint {digits}");

    // Rust to Lean: the limbs, the digits, and `into_lean` agreeing with `to_lean`.
    let nat: inlean::Nat = NatMarker::to_lean(&x);
    assert_eq!(*nat.limbs(), trimmed(limbs)[..], "{context}: limbs");
    assert_eq!(nat.to_string(), digits, "{context}: digits after to_lean");
    assert_eq!(NatMarker::into_lean(x.clone()), nat, "{context}: into_lean");

    // Lean to Rust, from the number as Lean parses it and as the limbs build it.
    let parsed: inlean::Nat = digits.parse().unwrap();
    assert_eq!(parsed, nat, "{context}: parsed");
    let back = NatMarker::from_lean(parsed);
    assert_eq!(back, x, "{context}: from_lean of the digits");
    assert_eq!(back.to_string(), digits, "{context}: digits after from_lean");
    assert_eq!(back.to_u64_digits(), trimmed(limbs), "{context}: from_lean is normalized");
    assert_eq!(back.bits(), x.bits(), "{context}: bits");
    let padded = NatMarker::from_lean(inlean::Nat::from_limbs(limbs));
    assert_eq!(padded, x, "{context}: from_lean of padded limbs");

    // Round trips both ways.
    assert_eq!(NatMarker::from_lean(NatMarker::to_lean(&x)), x, "{context}: Rust round trip");
    assert_eq!(NatMarker::to_lean(&NatMarker::from_lean(nat.clone())), nat, "{context}: Lean round trip");
}

/// Every check of one integer, given as a sign and the limbs of its magnitude.
fn check_int(negative: bool, limbs: &[u64]) {
    let x = bigint(negative, limbs);
    let digits = x.to_string();
    let context = format!("BigInt {digits}");
    let zero = trimmed(limbs).is_empty();

    let int: inlean::Int = IntMarker::to_lean(&x);
    assert_eq!(int.is_negative(), negative && !zero, "{context}: sign");
    assert_eq!(*int.magnitude(), trimmed(limbs)[..], "{context}: magnitude");
    assert_eq!(int.to_string(), digits, "{context}: digits after to_lean");
    assert_eq!(IntMarker::into_lean(x.clone()), int, "{context}: into_lean");

    let parsed: inlean::Int = digits.parse().unwrap();
    assert_eq!(parsed, int, "{context}: parsed");
    let back = IntMarker::from_lean(parsed);
    assert_eq!(back, x, "{context}: from_lean of the digits");
    assert_eq!(back.to_string(), digits, "{context}: digits after from_lean");
    let expected_sign = if zero { Sign::NoSign } else if negative { Sign::Minus } else { Sign::Plus };
    assert_eq!(back.sign(), expected_sign, "{context}: sign after from_lean");
    assert_eq!(back.magnitude().to_u64_digits(), trimmed(limbs), "{context}: magnitude after from_lean");
    let built = IntMarker::from_lean(inlean::Int::from_parts(negative, inlean::Nat::from_limbs(limbs)));
    assert_eq!(built, x, "{context}: from_lean of from_parts");

    assert_eq!(IntMarker::from_lean(IntMarker::to_lean(&x)), x, "{context}: Rust round trip");
    assert_eq!(IntMarker::to_lean(&IntMarker::from_lean(int.clone())), int, "{context}: Lean round trip");
}

#[test]
fn nat_boundaries() {
    for limbs in boundaries() {
        check_nat(&limbs);
    }
}

#[test]
fn int_boundaries_with_both_signs() {
    for limbs in boundaries() {
        check_int(false, &limbs);
        check_int(true, &limbs);
    }
}

#[test]
fn int_machine_minimums() {
    let cases: [(num_bigint::BigInt, inlean::Int); 6] = [
        (i32::MIN.into(), i32::MIN.into()),
        ((i32::MIN as i64 - 1).into(), (i32::MIN as i64 - 1).into()),
        ((i32::MAX as i64 + 1).into(), (i32::MAX as i64 + 1).into()),
        (i64::MIN.into(), i64::MIN.into()),
        ((i64::MIN as i128 - 1).into(), (i64::MIN as i128 - 1).into()),
        (i128::MIN.into(), i128::MIN.into()),
    ];
    for (big, int) in cases {
        assert_eq!(IntMarker::to_lean(&big), int, "to_lean {big}");
        assert_eq!(IntMarker::from_lean(int.clone()), big, "from_lean {int}");
        assert_eq!(int.to_string(), big.to_string());
        assert_eq!(i128::try_from(&int).unwrap().to_string(), big.to_string());
    }
    // i128::MIN - 1 needs three limbs of magnitude on neither side.
    let below = num_bigint::BigInt::from(i128::MIN) - num_bigint::BigInt::from(1u8);
    let int: inlean::Int = below.to_string().parse().unwrap();
    assert_eq!(*int.magnitude(), [1, 1 << 63]);
    assert_eq!(IntMarker::to_lean(&below), int);
    assert_eq!(IntMarker::from_lean(int), below);
}

#[test]
fn zero_with_each_sign() {
    let lean_zero = inlean::Int::from(0);
    let zeros = [
        num_bigint::BigInt::from_biguint(Sign::NoSign, num_bigint::BigUint::default()),
        num_bigint::BigInt::from_biguint(Sign::Plus, num_bigint::BigUint::default()),
        num_bigint::BigInt::from_biguint(Sign::Minus, num_bigint::BigUint::default()),
        num_bigint::BigInt::new(Sign::Minus, vec![]),
        num_bigint::BigInt::new(Sign::Plus, vec![0, 0]),
        num_bigint::BigInt::from_slice(Sign::NoSign, &[7]),
        num_bigint::BigInt::from(5) - num_bigint::BigInt::from(5),
        -num_bigint::BigInt::default(),
    ];
    for zero in zeros {
        let int = IntMarker::to_lean(&zero);
        assert_eq!(int, lean_zero, "{zero:?}");
        assert!(!int.is_negative());
        assert!(int.magnitude().is_empty());
        assert_eq!(IntMarker::into_lean(zero.clone()), lean_zero);
    }
    // A Lean zero built with a negative sign comes back without one.
    for negative in [false, true] {
        let back = IntMarker::from_lean(inlean::Int::from_parts(negative, inlean::Nat::from(0u8)));
        assert_eq!(back.sign(), Sign::NoSign);
        assert_eq!(back, num_bigint::BigInt::default());
    }
}

#[test]
fn powers_of_two_built_by_shifting() {
    // A second construction of the boundaries, by the library's shifts and the Lean parser.
    let one = num_bigint::BigUint::from(1u8);
    for k in 0u32..=600 {
        for x in [(&one << k) - 1u8, &one << k, (&one << k) + 1u8] {
            let nat: inlean::Nat = x.to_string().parse().unwrap();
            assert_eq!(NatMarker::to_lean(&x), nat, "2^{k}");
            assert_eq!(NatMarker::from_lean(nat.clone()), x, "2^{k}");
            let int = inlean::Int::from_parts(true, nat);
            let negative = -num_bigint::BigInt::from(x.clone());
            assert_eq!(IntMarker::to_lean(&negative), int, "-2^{k}");
            assert_eq!(IntMarker::from_lean(int), negative, "-2^{k}");
        }
    }
}

#[test]
fn random_values_of_every_size() {
    let mut rng = Rng(0x5eed_0000_0000_0001);
    for len in (0..=40).chain([63, 64, 65, 100, 257]) {
        for _ in 0..40 {
            let limbs = rng.limbs(len);
            check_nat(&limbs);
            check_int(rng.next() % 2 == 0, &limbs);
        }
    }
}

#[test]
fn a_value_of_thousands_of_bits() {
    let mut rng = Rng(42);
    let limbs: Vec<u64> = (0..200).map(|_| rng.next()).collect();
    check_nat(&limbs);
    check_int(true, &limbs);
    let x = biguint(&limbs);
    assert_eq!(NatMarker::to_lean(&x).limbs().len(), 200);
    assert!(x.bits() > 12_000);
}

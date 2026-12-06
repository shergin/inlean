//! The `ruint` 1 markers: every alias, `U64`, `U128` and an alias of a user's own, with zero,
//! one, the maximum, every single bit and random values. The limbs go to Lean least
//! significant first, which the decimal digits check independently of the limb order.

#![cfg(feature = "ruint-1")]

mod common;

use common::Rng;
use inlean::Primitive;
use inlean_numeric::ruint_1::{self, ruint, Uint};

/// A width that `inlean-numeric` has no alias for, as a user would name it.
type U704 = inlean_numeric::ruint_1::Uint<704, 11>;

/// Every check of one value of a `Uint` marker.
fn check<const BITS: usize, const LIMBS: usize>(x: ruint::Uint<BITS, LIMBS>) {
    let context = format!("Uint<{BITS}, {LIMBS}> {x}");
    let limbs: [u64; LIMBS] = Uint::<BITS, LIMBS>::to_lean(&x);
    // Least significant first: bit `i` of the value is bit `i % 64` of limb `i / 64`.
    for i in 0..BITS {
        assert_eq!(limbs[i / 64] >> (i % 64) & 1 == 1, x.bit(i), "{context}: bit {i}");
    }
    // The limbs as a Lean `Nat` print the value's digits.
    assert_eq!(inlean::Nat::from(limbs).to_string(), x.to_string(), "{context}: digits");
    assert_eq!(Uint::<BITS, LIMBS>::into_lean(x), limbs, "{context}: into_lean");
    assert_eq!(Uint::<BITS, LIMBS>::from_lean(limbs), x, "{context}: Rust round trip");
    assert_eq!(Uint::<BITS, LIMBS>::to_lean(&Uint::<BITS, LIMBS>::from_lean(limbs)), limbs, "{context}: Lean round trip");
    // From limbs Lean made, through its parser.
    let parsed: inlean::Nat = x.to_string().parse().unwrap();
    let from_lean: [u64; LIMBS] = (&parsed).try_into().unwrap();
    assert_eq!(Uint::<BITS, LIMBS>::from_lean(from_lean), x, "{context}: from_lean of parsed limbs");
}

/// Zero, one, the maximum, each single bit, and random values of one width.
fn check_width<const BITS: usize, const LIMBS: usize>(seed: u64) {
    type R<const B: usize, const L: usize> = ruint::Uint<B, L>;
    check(R::<BITS, LIMBS>::ZERO);
    check(R::<BITS, LIMBS>::ONE);
    check(R::<BITS, LIMBS>::MAX);
    assert_eq!(Uint::<BITS, LIMBS>::to_lean(&R::<BITS, LIMBS>::ZERO), [0; LIMBS]);
    assert_eq!(Uint::<BITS, LIMBS>::to_lean(&R::<BITS, LIMBS>::MAX), [u64::MAX; LIMBS]);
    let mut one = [0; LIMBS];
    one[0] = 1;
    assert_eq!(Uint::<BITS, LIMBS>::to_lean(&R::<BITS, LIMBS>::ONE), one);
    assert_eq!(Uint::<BITS, LIMBS>::from_lean(one), R::<BITS, LIMBS>::ONE);

    for i in 0..BITS {
        let mut x = R::<BITS, LIMBS>::ZERO;
        x.set_bit(i, true);
        let mut expected = [0; LIMBS];
        expected[i / 64] = 1 << (i % 64);
        assert_eq!(Uint::<BITS, LIMBS>::to_lean(&x), expected, "bit {i} of {BITS}");
        assert_eq!(Uint::<BITS, LIMBS>::from_lean(expected), x, "bit {i} of {BITS}");
        if i % 61 == 0 || i % 64 == 0 || i % 64 == 63 {
            check(x);
        }
    }

    let mut rng = Rng(seed);
    for _ in 0..50 {
        let limbs = rng.limbs(LIMBS);
        // Built from digits, not from the limbs, so the order is checked once more.
        let digits = inlean::Nat::from_limbs(&limbs).to_string();
        let x: R<BITS, LIMBS> = digits.parse().unwrap();
        assert_eq!(Uint::<BITS, LIMBS>::to_lean(&x)[..], limbs[..]);
        check(x);
    }
}

#[test]
fn every_alias() {
    check_width::<192, 3>(1);
    check_width::<256, 4>(2);
    check_width::<320, 5>(3);
    check_width::<384, 6>(4);
    check_width::<448, 7>(5);
    check_width::<512, 8>(6);
    check_width::<768, 12>(7);
    check_width::<1024, 16>(8);
    check_width::<2048, 32>(9);
    check_width::<4096, 64>(10);
}

#[test]
fn the_aliases_are_the_markers_of_their_widths() {
    fn same<A: Primitive, B: Primitive<Lean = A::Lean, Rust = A::Rust>>() {}
    same::<ruint_1::U192, Uint<192, 3>>();
    same::<ruint_1::U256, Uint<256, 4>>();
    same::<ruint_1::U320, Uint<320, 5>>();
    same::<ruint_1::U384, Uint<384, 6>>();
    same::<ruint_1::U448, Uint<448, 7>>();
    same::<ruint_1::U512, Uint<512, 8>>();
    same::<ruint_1::U768, Uint<768, 12>>();
    same::<ruint_1::U1024, Uint<1024, 16>>();
    same::<ruint_1::U2048, Uint<2048, 32>>();
    same::<ruint_1::U4096, Uint<4096, 64>>();
    // And they give the library's aliases.
    let x = ruint::aliases::U256::MAX;
    let limbs: [u64; 4] = ruint_1::U256::to_lean(&x);
    let back: ruint::aliases::U256 = ruint_1::U256::from_lean(limbs);
    assert_eq!(back, x);
    let y: ruint::aliases::U4096 = ruint_1::U4096::from_lean([7; 64]);
    assert_eq!(ruint_1::U4096::to_lean(&y), [7; 64]);
}

#[test]
fn a_users_own_alias() {
    check_width::<704, 11>(11);
    let mut x = ruint::Uint::<704, 11>::ZERO;
    x.set_bit(703, true);
    let limbs: [u64; 11] = U704::to_lean(&x);
    assert_eq!(limbs[10], 1 << 63);
    assert_eq!(U704::from_lean(limbs), x);
}

#[test]
fn u64() {
    use ruint::aliases::U64;
    let mut rng = Rng(64);
    let mut values = vec![0, 1, 2, u32::MAX as u64, 1 << 32, 1 << 63, u64::MAX - 1, u64::MAX];
    values.extend((0..200).map(|_| rng.next()));
    for v in values {
        let x: U64 = v.to_string().parse().unwrap();
        let lean: u64 = ruint_1::U64::to_lean(&x);
        assert_eq!(lean, v);
        assert_eq!(ruint_1::U64::into_lean(x), v);
        assert_eq!(ruint_1::U64::from_lean(v), x);
        assert_eq!(ruint_1::U64::from_lean(v).to_string(), v.to_string());
        assert_eq!(ruint_1::U64::to_lean(&ruint_1::U64::from_lean(v)), v);
    }
    assert_eq!(ruint_1::U64::to_lean(&U64::MAX), u64::MAX);
    assert_eq!(ruint_1::U64::to_lean(&U64::ZERO), 0);
    for i in 0..64 {
        let mut x = U64::ZERO;
        x.set_bit(i, true);
        assert_eq!(ruint_1::U64::to_lean(&x), 1 << i);
    }
}

#[test]
fn u128() {
    use ruint::aliases::U128;
    let mut rng = Rng(128);
    let mut values = vec![
        0,
        1,
        u64::MAX as u128,
        1 << 64,
        (1 << 64) + 1,
        1 << 127,
        u128::MAX,
        0xffff_ffff_0000_0000_0000_0000_ffff_ffff,
        0x0000_0000_ffff_ffff_ffff_ffff_0000_0000,
    ];
    values.extend((0..200).map(|_| (rng.next() as u128) << 64 | rng.next() as u128));
    values.extend((0..50).map(|_| rng.next() as u128));
    values.extend((0..50).map(|_| (rng.next() as u128) << 64));
    for v in values {
        let x: U128 = v.to_string().parse().unwrap();
        let lean: u128 = ruint_1::U128::to_lean(&x);
        assert_eq!(lean, v, "{v:#x}");
        assert_eq!(ruint_1::U128::into_lean(x), v);
        assert_eq!(ruint_1::U128::from_lean(v), x, "{v:#x}");
        assert_eq!(*ruint_1::U128::from_lean(v).as_limbs(), [v as u64, (v >> 64) as u64]);
        assert_eq!(ruint_1::U128::to_lean(&ruint_1::U128::from_lean(v)), v);
    }
    for i in 0..128 {
        let mut x = U128::ZERO;
        x.set_bit(i, true);
        assert_eq!(ruint_1::U128::to_lean(&x), 1 << i, "bit {i}");
        assert_eq!(ruint_1::U128::from_lean(1 << i), x, "bit {i}");
    }
}

//! The public `Nat` type: conversions, parsing and printing, ordering, hashing, and its
//! reference counting.

use inlean_runtime::{live_objects, Nat, ParseNatError, TooLarge};
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

const SMALL_MAX: u64 = (usize::MAX >> 1) as u64;

fn n(text: &str) -> Nat {
    text.parse().unwrap()
}

fn hash(value: &Nat) -> u64 {
    let mut h = DefaultHasher::new();
    value.hash(&mut h);
    h.finish()
}

#[test]
fn from_unsigned_and_back() {
    assert_eq!(Nat::from(0u8).to_string(), "0");
    assert_eq!(Nat::from(u8::MAX).to_string(), "255");
    assert_eq!(Nat::from(u16::MAX).to_string(), "65535");
    assert_eq!(Nat::from(u32::MAX).to_string(), "4294967295");
    assert_eq!(Nat::from(SMALL_MAX).to_string(), "9223372036854775807");
    assert_eq!(Nat::from(SMALL_MAX + 1).to_string(), "9223372036854775808");
    assert_eq!(Nat::from(u64::MAX).to_string(), "18446744073709551615");
    assert_eq!(Nat::from(usize::MAX).to_string(), usize::MAX.to_string());
    assert_eq!(Nat::from(u128::MAX).to_string(), "340282366920938463463374607431768211455");
    assert_eq!(Nat::from(1u128 << 64).to_string(), "18446744073709551616");

    for v in [0u64, 1, 255, 256, SMALL_MAX - 1, SMALL_MAX, SMALL_MAX + 1, u64::MAX - 1, u64::MAX] {
        let x = Nat::from(v);
        assert_eq!(u64::try_from(&x), Ok(v));
        assert_eq!(u128::try_from(&x), Ok(v as u128));
        assert_eq!(usize::try_from(&x), Ok(v as usize));
        assert_eq!(u8::try_from(&x), u8::try_from(v).map_err(|_| TooLarge));
        assert_eq!(u16::try_from(&x), u16::try_from(v).map_err(|_| TooLarge));
        assert_eq!(u32::try_from(&x), u32::try_from(v).map_err(|_| TooLarge));
        assert_eq!(u64::try_from(x.clone()), Ok(v));
    }
    for v in [u64::MAX as u128 + 1, u128::MAX - 1, u128::MAX] {
        let x = Nat::from(v);
        assert_eq!(u128::try_from(&x), Ok(v));
        assert_eq!(u64::try_from(&x), Err(TooLarge));
        assert_eq!(usize::try_from(&x), Err(TooLarge));
        assert_eq!(u8::try_from(x), Err(TooLarge));
    }
    let two_128 = n("340282366920938463463374607431768211456");
    assert_eq!(u128::try_from(&two_128), Err(TooLarge));
    assert_eq!(u64::try_from(&two_128), Err(TooLarge));
    assert_eq!(u8::try_from(two_128), Err(TooLarge));
    assert_eq!(TooLarge.to_string(), "the natural number does not fit the integer type");
}

#[test]
fn equal_values_from_different_sources() {
    // Canonical representation: the same number is equal however it was made.
    assert_eq!(Nat::from(SMALL_MAX + 1), n("9223372036854775808"));
    assert_eq!(Nat::from(SMALL_MAX + 1), Nat::from((SMALL_MAX + 1) as u128));
    assert_eq!(Nat::from(SMALL_MAX), Nat::from(SMALL_MAX as u128));
    assert_eq!(Nat::from(5u8), Nat::from(5u128));
    assert_eq!(Nat::from(0u32), Nat::default());
    assert_eq!(Nat::from(&Nat::from(7u8)), Nat::from(7u64));
    assert_eq!(n("000"), Nat::from(0u8));
    assert_eq!(n("0000000000000000000000000000018446744073709551616"), Nat::from(1u128 << 64));
}

#[test]
fn parse_and_print_round_trip() {
    let samples = [
        "0",
        "1",
        "9",
        "10",
        "9223372036854775807",
        "9223372036854775808",
        "18446744073709551615",
        "18446744073709551616",
        "10000000000000000000",
        "9999999999999999999",
        "99999999999999999999",
        "100000000000000000000000000000000000000",
        "340282366920938463463374607431768211456",
        "123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890",
    ];
    for text in samples {
        let x = n(text);
        assert_eq!(x.to_string(), text);
        assert_eq!(format!("{x:?}"), text);
        assert_eq!(n(&x.to_string()), x);
    }
    // 2^k and 10^k for many k.
    let mut p = 1u128;
    for k in 0..128 {
        assert_eq!(Nat::from(1u128 << k).to_string(), (1u128 << k).to_string(), "2^{k}");
        if k < 38 {
            assert_eq!(n(&p.to_string()), Nat::from(p));
            p *= 10;
        }
    }
    // Formatting options apply.
    assert_eq!(format!("{:>6}", Nat::from(42u8)), "    42");
    assert_eq!(format!("{:<4}|", Nat::from(7u8)), "7   |");
    assert_eq!(format!("{:+}", Nat::from(7u8)), "+7");
    assert_eq!(format!("{:05}", Nat::from(7u8)), "00007");
}

#[test]
fn parse_errors() {
    for text in ["", " 1", "1 ", "-1", "+1", "1_000", "0x10", "1e3", "١٢", "12a"] {
        assert_eq!(text.parse::<Nat>(), Err(ParseNatError), "{text:?}");
    }
    assert_eq!(ParseNatError.to_string(), "expected a natural number in decimal digits");
}

#[test]
fn ordering() {
    let values: Vec<Nat> = [
        "0",
        "1",
        "2",
        "9223372036854775806",
        "9223372036854775807",
        "9223372036854775808",
        "18446744073709551615",
        "18446744073709551616",
        "18446744073709551617",
        "36893488147419103232",
        "340282366920938463463374607431768211455",
        "340282366920938463463374607431768211456",
        "1000000000000000000000000000000000000000000000000000",
    ]
    .iter()
    .map(|t| n(t))
    .collect();
    for (i, a) in values.iter().enumerate() {
        for (j, b) in values.iter().enumerate() {
            assert_eq!(a.cmp(b), i.cmp(&j), "{a} vs {b}");
            assert_eq!(a == b, i == j);
            assert_eq!(a < b, i < j);
        }
    }
    let mut shuffled: Vec<Nat> = values.iter().rev().cloned().collect();
    shuffled.sort();
    assert_eq!(shuffled, values);
    assert_eq!(values.iter().max(), values.last());
}

#[test]
fn hash_agrees_with_equality() {
    let pairs = [
        (Nat::from(5u8), n("5")),
        (Nat::from(SMALL_MAX + 1), n("9223372036854775808")),
        (Nat::from(u128::MAX), n("340282366920938463463374607431768211455")),
        (Nat::from(0u8), Nat::default()),
    ];
    for (a, b) in &pairs {
        assert_eq!(a, b);
        assert_eq!(hash(a), hash(b));
    }
    let set: std::collections::HashSet<Nat> = pairs.iter().flat_map(|(a, b)| [a.clone(), b.clone()]).collect();
    assert_eq!(set.len(), 4);
    assert!(set.contains(&Nat::from(5u64)));
    assert!(!set.contains(&Nat::from(6u64)));
}

/// Limbs lent by `limbs` and taken by `from_limbs_iter` make numbers equal, hashed and
/// ordered like the same numbers made any other way.
#[test]
fn lent_and_iterated_limbs_agree_with_other_conversions() {
    let start = live_objects();
    for text in ["0", "1", "9223372036854775807", "9223372036854775808", "18446744073709551615", "18446744073709551616", "340282366920938463463374607431768211456"] {
        let x = n(text);
        let y = Nat::from_limbs_iter(x.limbs().iter().copied().chain([0, 0, 0]));
        assert_eq!(y, x);
        assert_eq!(hash(&y), hash(&x));
        assert_eq!(y.cmp(&x), std::cmp::Ordering::Equal);
        assert_eq!(y.to_string(), text);
        assert_eq!(*y.limbs(), *x.limbs());
        assert_eq!(x.limbs().len(), x.to_limbs().len());
        let set: std::collections::HashSet<Nat> = [x.clone(), y].into_iter().collect();
        assert_eq!(set.len(), 1);
    }
    assert_eq!(Nat::from_limbs_iter([SMALL_MAX + 1]), Nat::from(SMALL_MAX + 1));
    assert_eq!(*Nat::from(SMALL_MAX).limbs(), [SMALL_MAX]);
    assert_eq!(*Nat::from(SMALL_MAX + 1).limbs(), [SMALL_MAX + 1]);
    assert!(Nat::from_limbs_iter([0u64; 0]) < Nat::from_limbs_iter([1]));
    assert!(Nat::from_limbs_iter([u64::MAX]) < Nat::from_limbs_iter([0, 1]));
    assert_eq!(live_objects(), start);
}

#[test]
fn clone_and_drop_balance() {
    let start = live_objects();
    {
        let big = n("123456789012345678901234567890123456789");
        if cfg!(debug_assertions) {
            assert_eq!(live_objects(), start + 1, "a big number is one heap object");
        }
        let copies: Vec<Nat> = (0..10).map(|_| big.clone()).collect();
        // Each clone of a big number is an object of its own, so that a `Nat` can go to any
        // thread; a small one is the pointer bits.
        if cfg!(debug_assertions) {
            assert_eq!(live_objects(), start + 11);
        }
        assert!(copies.iter().all(|c| c.as_raw() != big.as_raw()));
        let small_copy = Nat::from(7u8).clone();
        assert_eq!(small_copy.as_raw(), Nat::from(7u8).as_raw());
        drop(big);
        assert_eq!(copies[9].to_string(), "123456789012345678901234567890123456789");
        let small = Nat::from(7u8);
        let _small_copy = small.clone();
        let _ = Nat::from(u128::MAX);
        let _ = Nat::from(SMALL_MAX + 1);
        let _ = Nat::from(&copies[0]);
        let _ = u64::try_from(&copies[0]);
        let _ = copies[0].to_string();
        let _ = copies[0] == copies[1];
        let _ = hash(&copies[0]);
    }
    assert_eq!(live_objects(), start);
}

#[test]
fn into_raw_and_from_raw() {
    let start = live_objects();
    let x = n("99999999999999999999999999");
    let raw = x.into_raw();
    let back = unsafe { Nat::from_raw(raw) };
    assert_eq!(back.to_string(), "99999999999999999999999999");
    assert_eq!(back.as_raw(), raw);
    drop(back);
    assert_eq!(live_objects(), start);
}

#[test]
fn resolve_nat_primitives() {
    use inlean_runtime::resolve;
    assert_eq!(resolve("lean_nat_add").as_deref(), Some("nat::nat_add"));
    assert_eq!(resolve("lean_nat_dec_eq").as_deref(), Some("nat::nat_dec_eq"));
    assert_eq!(resolve("lean_uint64_of_nat").as_deref(), Some("nat::uint64_of_nat"));
    assert_eq!(resolve("lean_uint8_of_nat_mk").as_deref(), Some("nat::uint8_of_nat_mk"));
    assert_eq!(resolve("lean_usize_to_nat").as_deref(), Some("nat::usize_to_nat"));
    assert_eq!(resolve("lean_int8_of_nat").as_deref(), Some("nat::int8_of_nat"));
    // Scalars still resolve through the same function.
    assert_eq!(resolve("lean_uint32_add").as_deref(), Some("scalar::uint32::add"));
    assert_eq!(resolve("lean_uint8_mod").as_deref(), Some("scalar::uint8::r#mod"));
    // Unknown and non-exported helpers.
    for symbol in ["lean_nat_frob", "nat_add", "lean_nat_", "lean_of_u128", "lean_to_decimal", "lean_ordering", "lean_free_big", "lean_thing_frob"] {
        assert_eq!(resolve(symbol), None, "{symbol}");
    }
}

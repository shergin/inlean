//! The public `Int` type: conversions, parsing and printing, ordering, hashing, and its
//! reference counting.

use inlean_runtime::codec;
use inlean_runtime::{live_objects, Codec, Int, Nat, ParseIntError, TooLarge};
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

fn i(text: &str) -> Int {
    text.parse().unwrap_or_else(|e| panic!("{text}: {e:?}"))
}

fn hash(value: &Int) -> u64 {
    let mut h = DefaultHasher::new();
    value.hash(&mut h);
    h.finish()
}

#[test]
fn boundaries_both_ways() {
    let start = live_objects();
    let i128s = [
        0i128,
        1,
        -1,
        i32::MAX as i128,
        i32::MAX as i128 + 1,
        i32::MIN as i128,
        i32::MIN as i128 - 1,
        u32::MAX as i128,
        u32::MAX as i128 + 1,
        -(u32::MAX as i128) - 1,
        i64::MAX as i128,
        i64::MAX as i128 + 1,
        i64::MIN as i128,
        i64::MIN as i128 - 1,
        u64::MAX as i128,
        u64::MAX as i128 + 1,
        -(u64::MAX as i128),
        -(u64::MAX as i128) - 1,
        i128::MAX,
        i128::MAX - 1,
        i128::MIN,
        i128::MIN + 1,
    ];
    for v in i128s {
        let x = Int::from(v);
        assert_eq!(x.to_string(), v.to_string());
        assert_eq!(i128::try_from(&x), Ok(v));
        assert_eq!(i(&v.to_string()), x, "{v}");
        assert_eq!(i64::try_from(&x), i64::try_from(v).map_err(|_| TooLarge), "{v}");
        assert_eq!(i32::try_from(&x), i32::try_from(v).map_err(|_| TooLarge), "{v}");
        assert_eq!(i16::try_from(&x), i16::try_from(v).map_err(|_| TooLarge), "{v}");
        assert_eq!(i8::try_from(&x), i8::try_from(v).map_err(|_| TooLarge), "{v}");
        assert_eq!(isize::try_from(x.clone()), isize::try_from(v).map_err(|_| TooLarge), "{v}");
        if let Ok(small) = i64::try_from(v) {
            assert_eq!(Int::from(small), x);
        }
        if let Ok(small) = i32::try_from(v) {
            assert_eq!(Int::from(small), x);
        }
    }
    for v in [i8::MIN, -1, 0, i8::MAX] {
        assert_eq!(Int::from(v).to_string(), v.to_string());
    }
    for v in [i16::MIN, i16::MAX] {
        assert_eq!(Int::from(v).to_string(), v.to_string());
    }
    for v in [isize::MIN, isize::MAX] {
        assert_eq!(Int::from(v).to_string(), v.to_string());
    }
    // Beyond i128.
    for text in ["170141183460469231731687303715884105728", "-170141183460469231731687303715884105729", "-340282366920938463463374607431768211456"] {
        let x = i(text);
        assert_eq!(x.to_string(), text);
        assert_eq!(i128::try_from(&x), Err(TooLarge));
        assert_eq!(i64::try_from(x), Err(TooLarge));
    }
    assert_eq!(live_objects(), start);
}

#[test]
fn from_nat() {
    for text in ["0", "2147483647", "2147483648", "9223372036854775808", "340282366920938463463374607431768211456"] {
        let n: Nat = text.parse().unwrap();
        assert_eq!(Int::from(n).to_string(), text);
    }
}

#[test]
fn parse_and_print() {
    for text in ["0", "-1", "7", "-2147483648", "-2147483649", "123456789012345678901234567890", "-123456789012345678901234567890"] {
        assert_eq!(i(text).to_string(), text);
        assert_eq!(format!("{:?}", i(text)), text);
    }
    // `-0` is zero, and leading zeros are accepted.
    assert_eq!(i("-0"), Int::default());
    assert_eq!(i("-0").to_string(), "0");
    assert_eq!(hash(&i("-0")), hash(&Int::from(0i8)));
    assert_eq!(i("-000123"), Int::from(-123i32));
    assert_eq!(i("-00000000000000000000000000000000000000000"), Int::default());
    for bad in ["", "-", "--1", "+1", " 1", "1 ", "- 1", "1-", "0x10", "1e3", "١٢", "-a"] {
        assert_eq!(bad.parse::<Int>(), Err(ParseIntError), "{bad:?}");
    }
    assert_eq!(ParseIntError.to_string(), "expected an integer in decimal digits");
    // Formatting options.
    assert_eq!(format!("{:>5}", Int::from(-42i8)), "  -42");
    assert_eq!(format!("{:+}", Int::from(42i8)), "+42");
    assert_eq!(format!("{:05}", Int::from(-42i8)), "-0042");
}

#[test]
fn ordering_across_signs() {
    let values: Vec<Int> = [
        "-340282366920938463463374607431768211456",
        "-18446744073709551616",
        "-9223372036854775809",
        "-9223372036854775808",
        "-2147483649",
        "-2147483648",
        "-1",
        "0",
        "1",
        "2147483647",
        "2147483648",
        "9223372036854775808",
        "18446744073709551616",
        "340282366920938463463374607431768211456",
    ]
    .iter()
    .map(|t| i(t))
    .collect();
    for (a_i, a) in values.iter().enumerate() {
        for (b_i, b) in values.iter().enumerate() {
            assert_eq!(a.cmp(b), a_i.cmp(&b_i), "{a} vs {b}");
        }
    }
    let mut sorted: Vec<Int> = values.iter().rev().cloned().collect();
    sorted.sort();
    assert_eq!(sorted, values);
}

#[test]
fn hash_agrees_with_equality() {
    let pairs = [
        (Int::from(-5i8), i("-5")),
        (Int::from(i32::MIN as i64 - 1), i("-2147483649")),
        (Int::from(i128::MIN), i("-170141183460469231731687303715884105728")),
        (Int::from(0i64), i("-0")),
    ];
    for (a, b) in &pairs {
        assert_eq!(a, b);
        assert_eq!(hash(a), hash(b));
    }
    assert_ne!(Int::from(5i8), Int::from(-5i8));
}

#[test]
fn clone_drop_and_round_trip_balance() {
    let start = live_objects();
    {
        let big = i("-123456789012345678901234567890123456789");
        let copies: Vec<Int> = (0..10).map(|_| big.clone()).collect();
        // Each clone of a big number is an object of its own.
        assert!(copies.iter().all(|c| c.as_raw() != big.as_raw()));
        if cfg!(debug_assertions) {
            assert_eq!(live_objects(), start + 11);
        }
        drop(big);
        assert_eq!(copies[3].to_string(), "-123456789012345678901234567890123456789");
        for text in ["0", "-2147483649", "2147483648", "-99999999999999999999999"] {
            let x = i(text);
            let back = codec::Int::from_lean(codec::Int::to_lean(&x));
            assert_eq!(back, x);
            let back = codec::Int::from_lean(codec::Int::into_lean(x.clone()));
            assert_eq!(back, x);
        }
        let v = vec![Int::from(-1i8), i("99999999999999999999999")];
        assert_eq!(codec::Array::<codec::Int>::from_lean(codec::Array::<codec::Int>::to_lean(&v)), v);
    }
    assert_eq!(live_objects(), start);
}

//! The public `Int` type: conversions, parsing and printing, ordering, hashing, its sign
//! and magnitude, and its reference counting.

use inlean_runtime::codec;
use inlean_runtime::{is_scalar, live_objects, Codec, Constant, Int, Limbs, Nat, Obj, ParseIntError, TooLarge};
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

// An `Int` from a sign and a `Nat`, and the sign and limbs of its absolute value.

/// A loop count: `native` normally, and the smaller `miri` under Miri.
const fn size(native: usize, miri: usize) -> usize {
    if cfg!(miri) { miri } else { native }
}

/// SplitMix64, fixed seed.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// Up to `len` random limbs, the top ones sometimes zero.
    fn limbs(&mut self, len: usize) -> Vec<u64> {
        (0..len).map(|_| if self.next() % 5 == 0 { 0 } else { self.next() }).collect()
    }
}

fn nat(text: &str) -> Nat {
    text.parse().unwrap()
}

fn trimmed(limbs: &[u64]) -> Vec<u64> {
    let mut v = limbs.to_vec();
    while v.last() == Some(&0) {
        v.pop();
    }
    v
}

/// The same integer in the same representation: equal, hashed alike, ordered alike, and
/// the very pointer bits when it is stored there.
fn assert_same_representation(a: &Int, b: &Int) {
    assert_eq!(a, b);
    assert_eq!(a.cmp(b), std::cmp::Ordering::Equal, "{a}");
    assert_eq!(hash(a), hash(b), "{a}");
    assert_eq!(is_scalar(a.as_raw()), is_scalar(b.as_raw()), "{a}");
    if is_scalar(a.as_raw()) {
        assert_eq!(a.as_raw(), b.as_raw(), "{a}");
    }
    assert_eq!(a.is_negative(), b.is_negative(), "{a}");
    assert_eq!(*a.magnitude(), *b.magnitude(), "{a}");
}

/// Magnitudes at every edge: zero, the `i32` range, the pointer bits of a `Nat`, one and two
/// limbs, `i128`, and several limbs.
fn magnitudes() -> Vec<Nat> {
    let mut out: Vec<Nat> = [0u128, 1, 2, i32::MAX as u128 - 1, i32::MAX as u128, 1 << 31, (1 << 31) + 1, (1 << 31) + 2, u32::MAX as u128, 1 << 32]
        .into_iter()
        .chain([(1 << 62) - 1, 1 << 62, (1 << 63) - 1, 1 << 63, (1 << 63) + 1, u64::MAX as u128, 1 << 64, (1 << 64) + 1])
        .chain([(1 << 127) - 1, 1 << 127, (1 << 127) + 1, u128::MAX])
        .map(Nat::from)
        .collect();
    out.push(nat("340282366920938463463374607431768211456"));
    out.push(Nat::from_limbs(&[1, 2, 3, 4, 5]));
    out.push(Nat::from_limbs(&[u64::MAX; 9]));
    out
}

#[test]
fn from_parts_at_the_boundaries() {
    let start = live_objects();
    for magnitude in magnitudes() {
        for negative in [false, true] {
            let text = match (negative, magnitude == Nat::from(0u8)) {
                (true, false) => format!("-{magnitude}"),
                _ => magnitude.to_string(),
            };
            let x = Int::from_parts(negative, magnitude.clone());
            assert_eq!(x.to_string(), text);
            assert_same_representation(&x, &i(&text));
            assert_same_representation(&x, &Int::from_parts(negative, nat(&magnitude.to_string())));
            if let Ok(v) = text.parse::<i128>() {
                assert_same_representation(&x, &Int::from(v));
                assert_eq!(i128::try_from(&x), Ok(v));
                assert_eq!(is_scalar(x.as_raw()), i32::try_from(v).is_ok(), "{v}");
            } else {
                assert_eq!(i128::try_from(&x), Err(TooLarge));
                assert!(!is_scalar(x.as_raw()));
            }
            if !negative {
                assert_same_representation(&x, &Int::from(magnitude.clone()));
            }
            assert_eq!(x.is_negative(), negative && magnitude != Nat::from(0u8), "{text}");
            assert_eq!(*x.magnitude(), *magnitude.limbs(), "{text}");
            assert_eq!(&*x.magnitude(), &magnitude.to_limbs()[..], "{text}");
        }
    }
    // Zero is zero with either sign.
    for negative in [false, true] {
        let zero = Int::from_parts(negative, Nat::from(0u8));
        assert_same_representation(&zero, &Int::default());
        assert_same_representation(&zero, &i("-0"));
        assert!(!zero.is_negative());
        assert!(zero.magnitude().is_empty());
        assert_same_representation(&Int::from_parts(negative, Nat::from_limbs(&[0, 0, 0])), &Int::from(0i8));
    }
    assert_same_representation(&Int::from_parts(true, Nat::from(1u8)), &Int::from(-1i8));
    assert_same_representation(&Int::from_parts(false, Nat::from(1u8)), &Int::from(1i8));
    assert_same_representation(&Int::from_parts(false, Nat::from(i32::MAX as u32)), &Int::from(i32::MAX));
    assert_same_representation(&Int::from_parts(true, Nat::from(1u32 << 31)), &Int::from(i32::MIN));
    assert_same_representation(&Int::from_parts(false, Nat::from(1u32 << 31)), &Int::from(i32::MAX as i64 + 1));
    assert_same_representation(&Int::from_parts(true, Nat::from((1u32 << 31) + 1)), &Int::from(i32::MIN as i64 - 1));
    assert_same_representation(&Int::from_parts(true, Nat::from(1u64 << 63)), &Int::from(i64::MIN));
    assert_same_representation(&Int::from_parts(false, Nat::from((1u64 << 63) - 1)), &Int::from(i64::MAX));
    assert_same_representation(&Int::from_parts(true, Nat::from(1u128 << 127)), &Int::from(i128::MIN));
    assert_same_representation(&Int::from_parts(false, Nat::from((1u128 << 127) - 1)), &Int::from(i128::MAX));
    assert_same_representation(&Int::from_parts(true, Nat::from(u128::MAX)), &i("-340282366920938463463374607431768211455"));
    assert_eq!(live_objects(), start);
}

/// Integers made from parts sort and compare as the same integers parsed from decimal.
#[test]
fn from_parts_orders_like_parsed_integers() {
    let start = live_objects();
    // Every other magnitude under Miri, where the pairs below take long.
    let made: Vec<Int> = magnitudes()
        .into_iter()
        .step_by(size(1, 2))
        .flat_map(|m| [Int::from_parts(true, m.clone()), Int::from_parts(false, m)])
        .collect();
    let parsed: Vec<Int> = made.iter().map(|x| i(&x.to_string())).collect();
    for (a, pa) in made.iter().zip(&parsed) {
        for (b, pb) in made.iter().zip(&parsed) {
            assert_eq!(a.cmp(b), pa.cmp(pb), "{a} vs {b}");
            assert_eq!(a == b, pa == pb, "{a} vs {b}");
        }
    }
    let mut sorted = made.clone();
    sorted.sort();
    let mut sorted_parsed = parsed.clone();
    sorted_parsed.sort();
    assert_eq!(sorted, sorted_parsed);
    assert!(sorted.windows(2).all(|w| w[0] <= w[1]));
    // Both zeros are one key, and every other value is a key of its own.
    let set: std::collections::HashSet<Int> = made.iter().cloned().collect();
    assert_eq!(set.len(), made.len() - 1);
    assert!(parsed.iter().all(|x| set.contains(x)));
    drop((made, parsed, sorted, sorted_parsed, set));
    assert_eq!(live_objects(), start);
}

/// Each way `from_parts` can go: a magnitude in the pointer bits that fits them again or
/// needs an object, and an object kept as it is, made negative in place, or copied because
/// it is a constant that others read.
#[test]
fn from_parts_takes_reuses_or_copies_the_magnitude() {
    static BIG: Constant = Constant::new();
    unsafe fn init() -> Obj {
        Nat::from_limbs(&[21, 22, 23]).into_raw()
    }
    let persistent = || unsafe { Nat::owning(BIG.get(init)) };
    let persistent_raw = persistent().as_raw();
    let start = live_objects();

    // In the pointer bits, and still there: no object.
    for (negative, m, v) in [(false, 5u64, 5i32), (true, 5, -5), (false, i32::MAX as u64, i32::MAX), (true, 1 << 31, i32::MIN)] {
        let x = Int::from_parts(negative, Nat::from(m));
        assert_eq!(x.as_raw(), Int::from(v).as_raw());
        assert_eq!(live_objects(), start);
    }
    // In the pointer bits of a `Nat` but not of an `Int`: one new object.
    for (negative, m) in [(false, 1u64 << 31), (true, (1 << 31) + 1), (false, (1 << 63) - 1), (true, (1 << 63) - 1)] {
        let n = Nat::from(m);
        assert!(is_scalar(n.as_raw()));
        let x = Int::from_parts(negative, n);
        assert!(!is_scalar(x.as_raw()));
        if cfg!(debug_assertions) {
            assert_eq!(live_objects(), start + 1);
        }
        assert_eq!(i128::try_from(&x), Ok(if negative { -(m as i128) } else { m as i128 }));
        drop(x);
        assert_eq!(live_objects(), start);
    }
    // An object that becomes a positive integer is the integer.
    for limbs in [&[1u64 << 63][..], &[u64::MAX], &[1, 2, 3, 4, 5, 6, 7, 8, 9]] {
        let m = Nat::from_limbs(limbs);
        let raw = m.as_raw();
        let text = m.to_string();
        let x = Int::from_parts(false, m);
        assert_eq!(x.as_raw(), raw);
        assert!(!x.is_negative());
        assert_eq!(x.to_string(), text);
        if cfg!(debug_assertions) {
            assert_eq!(live_objects(), start + 1);
        }
        drop(x);
        assert_eq!(live_objects(), start);
    }
    // An object owned only by the `Nat` turns negative in place.
    for limbs in [&[1u64 << 63][..], &[u64::MAX], &[1, 2, 3, 4, 5, 6, 7, 8, 9]] {
        let m = Nat::from_limbs(limbs);
        let raw = m.as_raw();
        let text = format!("-{m}");
        let x = Int::from_parts(true, m);
        assert_eq!(x.as_raw(), raw);
        assert!(x.is_negative());
        assert_eq!(x.to_string(), text);
        assert_same_representation(&x, &i(&text));
        if cfg!(debug_assertions) {
            assert_eq!(live_objects(), start + 1);
        }
        drop(x);
        assert_eq!(live_objects(), start);
    }
    // A persistent object is read by others and never written: a positive integer may be
    // it, and a negative one is a copy.
    let x = Int::from_parts(false, persistent());
    assert_eq!(x.as_raw(), persistent_raw);
    assert_eq!(x, Int::from(Nat::from_limbs(&[21, 22, 23])));
    drop(x);
    let x = Int::from_parts(true, persistent());
    assert_ne!(x.as_raw(), persistent_raw);
    assert!(x.is_negative());
    assert_eq!(*x.magnitude(), [21, 22, 23]);
    assert_same_representation(&x, &Int::from_parts(true, Nat::from_limbs(&[21, 22, 23])));
    if cfg!(debug_assertions) {
        assert_eq!(live_objects(), start + 1);
    }
    drop(x);
    assert_eq!(live_objects(), start);
    // The constant is untouched, on this thread and others.
    let n = persistent();
    assert_eq!(n.as_raw(), persistent_raw);
    assert_eq!(*n.limbs(), [21, 22, 23]);
    assert!(!Int::from(n).is_negative());
    std::thread::scope(|scope| {
        for _ in 0..2 {
            scope.spawn(|| {
                let x = Int::from_parts(true, persistent());
                assert_eq!(x.to_string(), format!("-{}", persistent()));
                assert!(!Int::from_parts(false, persistent()).is_negative());
            });
        }
    });
    assert_eq!(persistent().to_string(), Nat::from_limbs(&[21, 22, 23]).to_string());
    assert_eq!(live_objects(), start);
}

#[test]
fn sign_and_magnitude_at_the_boundaries() {
    let start = live_objects();
    let i128s = [
        0i128,
        1,
        -1,
        i32::MAX as i128,
        i32::MAX as i128 + 1,
        i32::MIN as i128,
        i32::MIN as i128 - 1,
        i64::MAX as i128,
        i64::MAX as i128 + 1,
        i64::MIN as i128,
        i64::MIN as i128 - 1,
        u64::MAX as i128,
        u64::MAX as i128 + 1,
        -(u64::MAX as i128),
        -(u64::MAX as i128) - 1,
        i128::MAX,
        i128::MIN + 1,
        i128::MIN,
    ];
    for v in i128s {
        let x = Int::from(v);
        assert_eq!(x.is_negative(), v < 0, "{v}");
        let m = v.unsigned_abs();
        assert_eq!(&*x.magnitude(), &trimmed(&[m as u64, (m >> 64) as u64])[..], "{v}");
        assert_eq!(x.magnitude().len(), (128 - m.leading_zeros() as usize).div_ceil(64), "{v}");
        let back = Int::from_parts(x.is_negative(), Nat::from_limbs(&x.magnitude()));
        assert_same_representation(&back, &x);
        assert_eq!(format!("{:?}", x.magnitude()), format!("{:?}", trimmed(&[m as u64, (m >> 64) as u64])));
    }
    // The magnitudes that do not fit the signed type of the same width.
    assert_eq!(*Int::from(i32::MIN).magnitude(), [1 << 31]);
    assert_eq!(*Int::from(i64::MIN).magnitude(), [1 << 63]);
    assert_eq!(*Int::from(i128::MIN).magnitude(), [0, 1 << 63]);
    assert_eq!(*i("-9223372036854775808").magnitude(), [1 << 63]);
    assert!(Int::from(0i8).magnitude().is_empty());
    assert!(i("-0").magnitude().is_empty());
    assert!(!i("-0").is_negative());
    // Beyond i128.
    for (text, limbs) in [
        ("170141183460469231731687303715884105728", vec![0, 1 << 63]),
        ("-340282366920938463463374607431768211455", vec![u64::MAX, u64::MAX]),
        ("-340282366920938463463374607431768211456", vec![0, 0, 1]),
        ("340282366920938463463374607431768211456", vec![0, 0, 1]),
    ] {
        let x = i(text);
        assert_eq!(x.is_negative(), text.starts_with('-'));
        assert_eq!(*x.magnitude(), limbs[..]);
        assert_eq!(x.magnitude()[limbs.len() - 1], *limbs.last().unwrap());
    }
    // Two loans of one integer at once, and copies of them.
    let x = Int::from(i128::MIN);
    let (a, b) = (x.magnitude(), x.magnitude());
    let c = a;
    assert_eq!(*a, *b);
    assert_eq!(*c, [0, 1 << 63]);
    assert_eq!(a.as_ptr(), b.as_ptr());
    drop(x);
    assert_eq!(live_objects(), start);
}

#[test]
fn from_parts_round_trips_random_integers() {
    let start = live_objects();
    let mut rng = Rng(10);
    for len in (0..=12).chain([20, 64]) {
        for _ in 0..size(20, 3) {
            let limbs = rng.limbs(len);
            let negative = rng.next() & 1 == 0;
            let m = Nat::from_limbs(&limbs);
            let x = Int::from_parts(negative, Nat::from_limbs_iter(limbs.iter().copied()));
            // Against decimal text, which is slow for long numbers under Miri.
            if len <= size(64, 3) {
                let text = match negative && !limbs.iter().all(|&l| l == 0) {
                    true => format!("-{m}"),
                    false => m.to_string(),
                };
                assert_same_representation(&x, &i(&text));
            }
            assert_eq!(x.is_negative(), negative && m != Nat::from(0u8));
            assert_eq!(&*x.magnitude(), &trimmed(&limbs)[..]);
            let back = Int::from_parts(x.is_negative(), Nat::from_limbs(&x.magnitude()));
            assert_same_representation(&back, &x);
            let back = Int::from_parts(x.is_negative(), Nat::from_limbs_iter(x.magnitude().iter().copied()));
            assert_same_representation(&back, &x);
        }
    }
    // Machine integers of every width.
    for _ in 0..size(500, 50) {
        let raw = (rng.next() as u128) << 64 | rng.next() as u128;
        let v = match rng.next() % 4 {
            0 => raw as i32 as i128,
            1 => raw as i64 as i128,
            2 => (raw as i64 as i128) << (rng.next() % 64),
            _ => raw as i128,
        };
        let x = Int::from(v);
        let back = Int::from_parts(x.is_negative(), Nat::from_limbs(&x.magnitude()));
        assert_same_representation(&back, &x);
        assert_eq!(i128::try_from(&back), Ok(v));
    }
    assert_eq!(live_objects(), start);
}

#[test]
fn magnitudes_are_read_on_other_threads() {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<Limbs<'static>>();
    let ints = vec![
        Int::from(0i8),
        Int::from(-7i8),
        Int::from(i32::MIN),
        Int::from(i32::MIN as i64 - 1),
        Int::from(i64::MIN),
        Int::from(i128::MIN),
        Int::from_parts(true, Nat::from_limbs(&[1, 2, 3, 4, 5, 6, 7, 8, 9])),
    ];
    let expected: Vec<(bool, Vec<u64>)> = ints.iter().map(|x| (x.is_negative(), x.magnitude().to_vec())).collect();
    let lent: Vec<Limbs<'_>> = ints.iter().map(Int::magnitude).collect();
    let (ints, expected) = (&ints, &expected);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            let lent = lent.clone();
            scope.spawn(move || {
                for _ in 0..size(50, 2) {
                    for ((x, l), (negative, limbs)) in ints.iter().zip(&lent).zip(expected) {
                        assert_eq!(&**l, &limbs[..]);
                        assert_eq!(&*x.magnitude(), &limbs[..]);
                        assert_eq!(x.is_negative(), *negative);
                        assert_eq!(Int::from_parts(*negative, Nat::from_limbs_iter(l.iter().copied())), *x);
                    }
                }
            });
        }
    });
}

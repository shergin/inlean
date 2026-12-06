//! Values and helpers shared by the tests of this crate.

#![allow(dead_code, unused_imports)]

pub use inlean_numeric::num_bigint_05::num_bigint::{BigInt, BigUint, Sign};
pub use inlean_numeric::ruint_1::ruint::aliases::{U128, U256, U512, U64};

/// SplitMix64, fixed seed.
pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A natural number of up to `limbs` random limbs.
    pub fn nat(&mut self, limbs: usize) -> BigUint {
        let len = (self.next() % (limbs as u64 + 1)) as usize;
        let bytes: Vec<u8> = (0..len).flat_map(|_| self.next().to_le_bytes()).collect();
        BigUint::from_bytes_le(&bytes)
    }

    pub fn int(&mut self, limbs: usize) -> BigInt {
        let sign = if self.next() % 2 == 0 { Sign::Minus } else { Sign::Plus };
        BigInt::from_biguint(sign, self.nat(limbs))
    }
}

pub fn nat(text: &str) -> BigUint {
    text.parse().unwrap()
}

pub fn int(text: &str) -> BigInt {
    text.parse().unwrap()
}

pub fn pow2(k: u32) -> BigUint {
    BigUint::from(1u8) << k
}

/// Natural numbers on each side of the scalar boundary (2^63), the limb boundaries and
/// beyond, and a few random ones.
pub fn naturals() -> Vec<BigUint> {
    let mut out: Vec<BigUint> = [0u64, 1, 2, 3, 7, 10, 255, 65_536, u32::MAX as u64]
        .into_iter()
        .map(BigUint::from)
        .collect();
    for k in [31, 32, 63, 64, 65, 127, 128, 192, 256, 512] {
        out.push(pow2(k) - 1u8);
        out.push(pow2(k));
        out.push(pow2(k) + 1u8);
    }
    out.push(nat("10000000000000000000000000000000000000000"));
    out.push(nat("123456789012345678901234567890123456789012345678901234567890"));
    let mut rng = Rng(0xa11ce);
    out.extend((0..6).map(|_| rng.nat(6)));
    out
}

/// Integers of both signs on each side of the scalar boundary (the 32-bit range), the
/// machine minimums, and the magnitudes of [`naturals`].
pub fn integers() -> Vec<BigInt> {
    let mut out: Vec<BigInt> = [
        i32::MIN as i128 - 1,
        i32::MIN as i128,
        i32::MIN as i128 + 1,
        i32::MAX as i128,
        i32::MAX as i128 + 1,
        i64::MIN as i128,
        i64::MIN as i128 - 1,
        i64::MAX as i128,
        i128::MIN,
        i128::MAX,
    ]
    .into_iter()
    .map(BigInt::from)
    .collect();
    for n in naturals() {
        let i = BigInt::from(n);
        if i != BigInt::default() {
            out.push(-i.clone());
        }
        out.push(i);
    }
    out
}

/// 256-bit values with set bits in every limb, the extremes, and random ones.
pub fn words() -> Vec<U256> {
    let mut out = vec![
        U256::ZERO,
        U256::from(1u64),
        U256::from(u64::MAX),
        U256::from_limbs([0, 1, 0, 0]),
        U256::from_limbs([0, 0, 1, 0]),
        U256::from_limbs([0, 0, 0, 1 << 63]),
        U256::MAX,
        U256::MAX - U256::from(1u64),
        U256::from_limbs([0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210, 7, 0x8000_0000_0000_0001]),
    ];
    let mut rng = Rng(256);
    out.extend((0..6).map(|_| U256::from_limbs([rng.next(), rng.next(), rng.next(), rng.next()])));
    out
}

/// A number of another type with the same digits: the conversion the tests use to compute
/// expected values with one library and compare with another.
pub fn via<T: std::str::FromStr>(x: impl std::fmt::Display) -> T
where
    T::Err: std::fmt::Debug,
{
    x.to_string().parse().unwrap()
}

/// Runs `f` twice and checks that the second run leaves no Lean object behind (the first may
/// create constants that live forever).
pub fn no_leaks<T>(what: &str, f: impl Fn() -> T) -> T {
    f();
    let start = inlean::__rt::live_objects();
    let out = f();
    assert_eq!(inlean::__rt::live_objects() - start, 0, "{what} leaked");
    out
}

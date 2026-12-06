// The markers for one release of `num-bigint`. `lib.rs` includes this file once for each
// release it supports, in a module that names the release `num_bigint`.

/// Lean's `Nat` as a [`num_bigint::BigUint`]: name this type for `"Nat"` under
/// `[package.metadata.inlean.types]`.
///
/// Every `BigUint` is a `Nat` and every `Nat` a `BigUint`, so nothing can fail in either
/// direction. A crossing copies the limbs, and a number of up to 512 bits allocates nothing
/// but the result.
///
/// ```
/// use inlean::Primitive;
#[doc = concat!(" use ", module_path!(), "::{num_bigint, BigUint};")]
///
/// let big = num_bigint::BigUint::from(1u8) << 200u32;
/// let nat: inlean::Nat = BigUint::to_lean(&big);
/// assert_eq!(nat.to_string(), big.to_string());
/// assert_eq!(BigUint::from_lean(nat), big);
/// ```
pub enum BigUint {}

impl inlean::Primitive for BigUint {
    type Lean = inlean::Nat;
    type Rust = num_bigint::BigUint;

    fn to_lean(value: &num_bigint::BigUint) -> inlean::Nat {
        inlean::Nat::from_limbs_iter(value.iter_u64_digits())
    }

    fn from_lean(value: inlean::Nat) -> num_bigint::BigUint {
        magnitude(&value.limbs())
    }
}

/// Lean's `Int` as a [`num_bigint::BigInt`]: name this type for `"Int"` under
/// `[package.metadata.inlean.types]`.
///
/// Every `BigInt` is an `Int` and every `Int` a `BigInt`, so nothing can fail in either
/// direction. A crossing copies the limbs, and a number of up to 512 bits allocates nothing
/// but the result.
///
/// ```
/// use inlean::Primitive;
#[doc = concat!(" use ", module_path!(), "::{num_bigint, BigInt};")]
///
/// let big = -(num_bigint::BigInt::from(1u8) << 200u32);
/// let int: inlean::Int = BigInt::to_lean(&big);
/// assert_eq!(int.to_string(), big.to_string());
/// assert_eq!(BigInt::from_lean(int), big);
/// ```
pub enum BigInt {}

impl inlean::Primitive for BigInt {
    type Lean = inlean::Int;
    type Rust = num_bigint::BigInt;

    fn to_lean(value: &num_bigint::BigInt) -> inlean::Int {
        let magnitude = inlean::Nat::from_limbs_iter(value.iter_u64_digits());
        inlean::Int::from_parts(value.sign() == num_bigint::Sign::Minus, magnitude)
    }

    fn from_lean(value: inlean::Int) -> num_bigint::BigInt {
        // A zero gets no sign whatever is given here.
        let sign = if value.is_negative() { num_bigint::Sign::Minus } else { num_bigint::Sign::Plus };
        num_bigint::BigInt::from_biguint(sign, magnitude(&value.magnitude()))
    }
}

/// How many limbs are split into 32-bit digits on the stack: 512 bits, as many as inlean
/// gathers on the stack in the other direction.
const INLINE: usize = 8;

/// The number with these 64-bit limbs, least significant first. `num-bigint` takes digits of
/// 32 bits and copies them into its own, so a number above 128 bits goes through a buffer of
/// such digits: on the stack up to 512 bits, and on the heap above.
fn magnitude(limbs: &[u64]) -> num_bigint::BigUint {
    let halves = |limb: u64| [limb as u32, (limb >> 32) as u32];
    match *limbs {
        [] => num_bigint::BigUint::default(),
        [low] => num_bigint::BigUint::from(low),
        [low, high] => num_bigint::BigUint::from((high as u128) << 64 | low as u128),
        _ if limbs.len() <= INLINE => {
            let mut digits = [0u32; 2 * INLINE];
            for (pair, &limb) in digits.chunks_exact_mut(2).zip(limbs) {
                pair.copy_from_slice(&halves(limb));
            }
            num_bigint::BigUint::from_slice(&digits[..2 * limbs.len()])
        }
        _ => {
            let digits: Vec<u32> = limbs.iter().copied().flat_map(halves).collect();
            num_bigint::BigUint::from_slice(&digits)
        }
    }
}

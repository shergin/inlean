//! `ruint` 1: `Uint<BITS, LIMBS>` for Lean's `BitVec BITS`.
//!
//! `alloy-primitives` exports the same types, so its `U256` is covered where it is built with
//! this release of `ruint`.

/// The `ruint` crate the markers of this module are for.
pub use ::ruint_1 as ruint;

/// Lean's `BitVec BITS` as a [`ruint::Uint<BITS, LIMBS>`], for a width that is a multiple of
/// 64 other than 64 and 128: the widths inlean gives as `[u64; LIMBS]`. `BITS` must be
/// `64 * LIMBS`, or a crate that names the marker for a `BitVec` does not compile.
///
/// `Cargo.toml` takes a path without arguments, so name one of the aliases of this module,
/// such as [`U256`], or an alias of the crate's own for another width:
/// `type U704 = inlean_numeric::ruint_1::Uint<704, 11>;`.
///
/// A crossing copies the limbs, which the two types hold in the same order.
///
/// ```
/// use inlean::Primitive;
/// use inlean_numeric::ruint_1::{ruint, U256};
///
/// let x = ruint::aliases::U256::MAX;
/// let limbs: [u64; 4] = U256::to_lean(&x);
/// assert_eq!(limbs, [u64::MAX; 4]);
/// assert_eq!(U256::from_lean(limbs), x);
/// ```
pub enum Uint<const BITS: usize, const LIMBS: usize> {}

impl<const BITS: usize, const LIMBS: usize> Uint<BITS, LIMBS> {
    /// A `Uint` whose width is not that of its limbs has bit patterns that are not values,
    /// and could not stand for a `BitVec`.
    const EXACT: () = assert!(BITS == 64 * LIMBS, "inlean-numeric: a `Uint` for a `BitVec` has 64 bits for each limb");
}

impl<const BITS: usize, const LIMBS: usize> inlean::Primitive for Uint<BITS, LIMBS> {
    type Lean = [u64; LIMBS];
    type Rust = ruint::Uint<BITS, LIMBS>;

    fn to_lean(value: &ruint::Uint<BITS, LIMBS>) -> [u64; LIMBS] {
        let () = Self::EXACT;
        *value.as_limbs()
    }

    fn from_lean(limbs: [u64; LIMBS]) -> ruint::Uint<BITS, LIMBS> {
        let () = Self::EXACT;
        ruint::Uint::from_limbs(limbs)
    }
}

macro_rules! aliases {
    ($($name:ident $bits:literal $limbs:literal),*) => {$(
        #[doc = concat!("Lean's `BitVec ", $bits, "` as a `ruint::aliases::", stringify!($name), "`.")]
        pub type $name = Uint<$bits, $limbs>;
    )*};
}

aliases!(U192 192 3, U256 256 4, U320 320 5, U384 384 6, U448 448 7, U512 512 8, U768 768 12, U1024 1024 16, U2048 2048 32, U4096 4096 64);

/// Lean's `BitVec 64` as a `ruint::aliases::U64`. inlean gives this width as a `u64`, so it
/// has a marker of its own.
pub enum U64 {}

impl inlean::Primitive for U64 {
    type Lean = u64;
    type Rust = ruint::aliases::U64;

    fn to_lean(value: &ruint::aliases::U64) -> u64 {
        value.as_limbs()[0]
    }

    fn from_lean(value: u64) -> ruint::aliases::U64 {
        ruint::Uint::from_limbs([value])
    }
}

/// Lean's `BitVec 128` as a `ruint::aliases::U128`. inlean gives this width as a `u128`, so
/// it has a marker of its own.
pub enum U128 {}

impl inlean::Primitive for U128 {
    type Lean = u128;
    type Rust = ruint::aliases::U128;

    fn to_lean(value: &ruint::aliases::U128) -> u128 {
        let [low, high] = *value.as_limbs();
        (high as u128) << 64 | low as u128
    }

    fn from_lean(value: u128) -> ruint::aliases::U128 {
        ruint::Uint::from_limbs([value as u64, (value >> 64) as u64])
    }
}

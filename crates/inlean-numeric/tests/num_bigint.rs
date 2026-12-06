//! The `BigUint` and `BigInt` markers of each `num-bigint` release: round trips both ways,
//! decimal digits as a check that does not go through limbs, boundaries of the scalar and
//! limb-count cases, and random values of many sizes. The same body runs for each release.

#![cfg(any(feature = "num-bigint-04", feature = "num-bigint-05"))]

mod common;

#[cfg(feature = "num-bigint-04")]
mod num_bigint_04 {
    use inlean_numeric::num_bigint_04::{num_bigint, BigInt as IntMarker, BigUint as NatMarker};

    include!("common/num_bigint_body.rs");
}

#[cfg(feature = "num-bigint-05")]
mod num_bigint_05 {
    use inlean_numeric::num_bigint_05::{num_bigint, BigInt as IntMarker, BigUint as NatMarker};

    include!("common/num_bigint_body.rs");
}

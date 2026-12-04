//! Lean values as Rust values: the types that appear in the signatures of generated
//! functions.

use crate::nat;
use crate::object::{box_, dec, inc, Obj};
use std::cmp::Ordering;
use std::fmt;
use std::str::FromStr;

/// A natural number of any size: Lean's `Nat`.
///
/// Converts from every unsigned integer type, and back with `TryFrom` when the value fits.
/// It prints and parses as decimal digits.
///
/// ```
/// use inlean_runtime::Nat;
/// let n: Nat = "340282366920938463463374607431768211456".parse().unwrap(); // 2^128
/// assert!(u128::try_from(&n).is_err());
/// assert_eq!(Nat::from(7u8).to_string(), "7");
/// ```
///
/// A `Nat` cannot be sent to another thread: Lean counts references without synchronization.
pub struct Nat(Obj);

impl Nat {
    /// Wraps a Lean object that is a `Nat`, taking over one reference to it.
    ///
    /// # Safety
    /// `raw` must be a `Nat` produced by this runtime, and the caller must own a reference.
    #[doc(hidden)]
    pub unsafe fn from_raw(raw: Obj) -> Nat {
        Nat(raw)
    }

    /// The Lean object, still owned by `self`.
    #[doc(hidden)]
    pub fn as_raw(&self) -> Obj {
        self.0
    }

    /// The Lean object, with the reference `self` owned.
    #[doc(hidden)]
    pub fn into_raw(self) -> Obj {
        let raw = self.0;
        std::mem::forget(self);
        raw
    }
}

impl Clone for Nat {
    fn clone(&self) -> Nat {
        unsafe { inc(self.0) };
        Nat(self.0)
    }
}

impl Drop for Nat {
    fn drop(&mut self) {
        unsafe { dec(self.0) };
    }
}

impl Default for Nat {
    fn default() -> Nat {
        Nat(box_(0))
    }
}

impl From<&Nat> for Nat {
    fn from(value: &Nat) -> Nat {
        value.clone()
    }
}

impl From<u128> for Nat {
    fn from(value: u128) -> Nat {
        Nat(nat::of_u128(value))
    }
}

macro_rules! conversions {
    ($($ty:ty),*) => {$(
        impl From<$ty> for Nat {
            fn from(value: $ty) -> Nat {
                Nat(nat::uint64_to_nat(value as u64))
            }
        }

        impl TryFrom<&Nat> for $ty {
            type Error = TooLarge;

            fn try_from(value: &Nat) -> Result<$ty, TooLarge> {
                u128::try_from(value)?.try_into().map_err(|_| TooLarge)
            }
        }

        impl TryFrom<Nat> for $ty {
            type Error = TooLarge;

            fn try_from(value: Nat) -> Result<$ty, TooLarge> {
                <$ty>::try_from(&value)
            }
        }
    )*};
}

conversions!(u8, u16, u32, u64, usize);

impl TryFrom<&Nat> for u128 {
    type Error = TooLarge;

    fn try_from(value: &Nat) -> Result<u128, TooLarge> {
        unsafe { nat::to_u128(value.0) }.ok_or(TooLarge)
    }
}

impl TryFrom<Nat> for u128 {
    type Error = TooLarge;

    fn try_from(value: Nat) -> Result<u128, TooLarge> {
        u128::try_from(&value)
    }
}

/// A [`Nat`] does not fit the integer type it was converted to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TooLarge;

impl fmt::Display for TooLarge {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the natural number does not fit the integer type")
    }
}

impl std::error::Error for TooLarge {}

/// A string is not a natural number in decimal digits.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ParseNatError;

impl fmt::Display for ParseNatError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("expected a natural number in decimal digits")
    }
}

impl std::error::Error for ParseNatError {}

impl FromStr for Nat {
    type Err = ParseNatError;

    fn from_str(text: &str) -> Result<Nat, ParseNatError> {
        if text.is_empty() || !text.bytes().all(|b| b.is_ascii_digit()) {
            return Err(ParseNatError);
        }
        Ok(Nat(nat::cstr_to_nat(text)))
    }
}

impl fmt::Display for Nat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.pad_integral(true, "", &unsafe { nat::to_decimal(self.0) })
    }
}

impl fmt::Debug for Nat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl PartialEq for Nat {
    fn eq(&self, other: &Nat) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for Nat {}

impl PartialOrd for Nat {
    fn partial_cmp(&self, other: &Nat) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Nat {
    fn cmp(&self, other: &Nat) -> Ordering {
        unsafe { nat::ordering(self.0, other.0) }
    }
}

impl std::hash::Hash for Nat {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        unsafe { nat::to_decimal(self.0) }.hash(state);
    }
}

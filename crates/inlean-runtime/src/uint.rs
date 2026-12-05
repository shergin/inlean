//! `Inlean.UInt w`: an unsigned integer of `w` bits with native operations.
//!
//! Lean represents the type as the natural number below 2^w that it encodes, the same object
//! a `BitVec w` is. Lean's own code for a `BitVec` operation computes on unbounded naturals
//! and then divides by 2^w; the functions here do one pass over the limbs and cut the result
//! to `w` bits. Each is the `@[extern]` implementation of the definition of the same name
//! in `Inlean.lean`, which is what proofs are about.
//!
//! All arguments are borrowed. The width comes first, as Lean passes it.

use crate::bignum::{self, Limbs};
use crate::nat::{of_limbs, with_limbs};
use crate::object::{inc, is_scalar, unbox, Obj};

/// The width in bits. A width that does not fit a word could not have a value in memory.
unsafe fn width(w: Obj) -> usize {
    if is_scalar(w) {
        unbox(w)
    } else {
        usize::MAX
    }
}

/// `value` modulo 2^bits.
fn cut(value: Limbs, bits: usize) -> Limbs {
    if bignum::bit_length(&value) <= bits {
        value
    } else {
        bignum::low_bits(&value, bits)
    }
}

/// 2^bits - `value`, for a nonzero `value` below 2^bits: the two's complement.
fn complement_plus_one(value: &[u64], bits: usize) -> Limbs {
    let mut out = Limbs::zeros(bits.div_ceil(64));
    let mut carry = true;
    for (i, limb) in out.iter_mut().enumerate() {
        let (flipped, overflow) = (!value.get(i).copied().unwrap_or(0)).overflowing_add(carry as u64);
        *limb = flipped;
        carry = overflow;
    }
    cut(out, bits)
}

/// Applies `op` to the limbs of two numbers and cuts the result to the width.
unsafe fn binary(w: Obj, a: Obj, b: Obj, op: impl FnOnce(&[u64], &[u64]) -> Limbs) -> Obj {
    let bits = width(w);
    with_limbs(a, |x| with_limbs(b, |y| of_limbs(&cut(op(x, y), bits))))
}

pub unsafe fn add(w: Obj, a: Obj, b: Obj) -> Obj {
    if is_scalar(a) && is_scalar(b) && width(w) >= 64 {
        // Both are below 2^63, so the sum fits a word and the width.
        return of_limbs(&[(unbox(a) + unbox(b)) as u64]);
    }
    binary(w, a, b, bignum::add)
}

pub unsafe fn sub(w: Obj, a: Obj, b: Obj) -> Obj {
    let bits = width(w);
    binary(w, a, b, |x, y| match bignum::compare(x, y) {
        std::cmp::Ordering::Less => complement_plus_one(&bignum::sub(y, x), bits),
        _ => bignum::sub(x, y),
    })
}

pub unsafe fn mul(w: Obj, a: Obj, b: Obj) -> Obj {
    binary(w, a, b, bignum::mul)
}

/// Division rounding down; zero when the divisor is zero.
pub unsafe fn div(_w: Obj, a: Obj, b: Obj) -> Obj {
    crate::nat::nat_div(a, b)
}

/// Remainder; the dividend when the divisor is zero.
pub unsafe fn mod_(_w: Obj, a: Obj, b: Obj) -> Obj {
    crate::nat::nat_mod(a, b)
}

pub unsafe fn land(_w: Obj, a: Obj, b: Obj) -> Obj {
    crate::nat::nat_land(a, b)
}

pub unsafe fn lor(_w: Obj, a: Obj, b: Obj) -> Obj {
    crate::nat::nat_lor(a, b)
}

pub unsafe fn xor(_w: Obj, a: Obj, b: Obj) -> Obj {
    crate::nat::nat_lxor(a, b)
}

/// Every bit of the width flipped.
pub unsafe fn complement(w: Obj, a: Obj) -> Obj {
    let bits = width(w);
    with_limbs(a, |x| {
        let mut out = Limbs::zeros(bits.div_ceil(64));
        for (i, limb) in out.iter_mut().enumerate() {
            *limb = !x.get(i).copied().unwrap_or(0);
        }
        of_limbs(&cut(out, bits))
    })
}

/// 2^w - `a`, and zero for zero.
pub unsafe fn neg(w: Obj, a: Obj) -> Obj {
    let bits = width(w);
    with_limbs(a, |x| match x {
        [] => a,
        _ => of_limbs(&complement_plus_one(x, bits)),
    })
}

/// `a` shifted left by the natural number `n`, keeping `w` bits.
pub unsafe fn shift_left(w: Obj, a: Obj, n: Obj) -> Obj {
    let bits = width(w);
    if !is_scalar(n) || unbox(n) >= bits {
        return crate::object::box_(0);
    }
    with_limbs(a, |x| of_limbs(&cut(bignum::shl(x, unbox(n)), bits)))
}

/// `a` shifted right by the natural number `n`.
pub unsafe fn shift_right(w: Obj, a: Obj, n: Obj) -> Obj {
    if !is_scalar(n) || unbox(n) >= width(w) {
        return crate::object::box_(0);
    }
    with_limbs(a, |x| of_limbs(&bignum::shr(x, unbox(n))))
}

/// The natural number `n` modulo 2^w.
pub unsafe fn of_nat(w: Obj, n: Obj) -> Obj {
    let bits = width(w);
    with_limbs(n, |x| {
        if bignum::bit_length(x) <= bits {
            inc(n);
            n
        } else {
            of_limbs(&bignum::low_bits(x, bits))
        }
    })
}

/// A value of width `w` at width `v`: cut when `v` is smaller.
pub unsafe fn resize(_w: Obj, a: Obj, v: Obj) -> Obj {
    of_nat(v, a)
}

/// Whether the sum does not fit the width.
pub unsafe fn add_overflow(w: Obj, a: Obj, b: Obj) -> u8 {
    let bits = width(w);
    with_limbs(a, |x| with_limbs(b, |y| bignum::bit_length(&bignum::add(x, y)) > bits)) as u8
}

/// Whether the product does not fit the width.
pub unsafe fn mul_overflow(w: Obj, a: Obj, b: Obj) -> u8 {
    let bits = width(w);
    with_limbs(a, |x| {
        with_limbs(b, |y| {
            // The product has the bits of both factors, or one less.
            let most = bignum::bit_length(x) + bignum::bit_length(y);
            most > bits && (most > bits + 1 || bignum::bit_length(&bignum::mul(x, y)) > bits)
        })
    }) as u8
}

/// `Option.some` of the number with these limbs.
unsafe fn some(limbs: &[u64]) -> Obj {
    let some = crate::object::alloc_ctor(1, 1, 0, 0);
    crate::object::ctor_set(some, 0, of_limbs(limbs));
    some
}

/// `Option.some` of `value` if it fits `bits` bits, and `Option.none` otherwise.
unsafe fn fitting(value: Option<Limbs>, bits: usize) -> Obj {
    match value {
        Some(value) if bignum::bit_length(&value) <= bits => some(&value),
        _ => crate::object::box_(0),
    }
}

/// Applies `op` to the limbs of two numbers; the result is an `Option` that is none when
/// `op` has no result or the result does not fit the width.
unsafe fn checked(w: Obj, a: Obj, b: Obj, op: impl FnOnce(&[u64], &[u64]) -> Option<Limbs>) -> Obj {
    let bits = width(w);
    with_limbs(a, |x| with_limbs(b, |y| fitting(op(x, y), bits)))
}

/// The sum as an `Option`: none when it does not fit the width.
pub unsafe fn checked_add(w: Obj, a: Obj, b: Obj) -> Obj {
    checked(w, a, b, |x, y| Some(bignum::add(x, y)))
}

/// The difference as an `Option`: none when `b` is the larger.
pub unsafe fn checked_sub(w: Obj, a: Obj, b: Obj) -> Obj {
    checked(w, a, b, |x, y| (bignum::compare(x, y) != std::cmp::Ordering::Less).then(|| bignum::sub(x, y)))
}

/// The product as an `Option`: none when it does not fit the width.
pub unsafe fn checked_mul(w: Obj, a: Obj, b: Obj) -> Obj {
    let bits = width(w);
    // A product has the bits of both factors, or one less; do not compute one that cannot fit.
    checked(w, a, b, |x, y| (bignum::bit_length(x) + bignum::bit_length(y) <= bits + 1).then(|| bignum::mul(x, y)))
}

/// The quotient as an `Option`: none when the divisor is zero.
pub unsafe fn checked_div(w: Obj, a: Obj, b: Obj) -> Obj {
    checked(w, a, b, |x, y| (!y.is_empty()).then(|| bignum::divrem(x, y).0))
}

/// `a * b / c` computed without cutting the product, as an `Option`: none when `c` is zero
/// or the quotient does not fit the width.
pub unsafe fn mul_div(w: Obj, a: Obj, b: Obj, c: Obj) -> Obj {
    let bits = width(w);
    let quotient =
        with_limbs(a, |x| with_limbs(b, |y| with_limbs(c, |z| (!z.is_empty()).then(|| bignum::divrem(&bignum::mul(x, y), z).0))));
    fitting(quotient, bits)
}

/// The functions of this module that generated code may call, named as in `Inlean.lean`
/// without the `inlean_uint_` prefix.
pub(crate) const OPS: &[&str] = &[
    "add", "sub", "mul", "div", "mod", "land", "lor", "xor", "complement", "neg", "shift_left", "shift_right",
    "of_nat", "resize", "add_overflow", "mul_overflow", "mul_div", "checked_add", "checked_sub", "checked_mul",
    "checked_div",
];

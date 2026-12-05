//! The native operations of `Inlean.UInt w` (`uint.rs`) called directly, at every width
//! including those that do not cross the boundary (0, 1, 65, 100, 1000 bits): each against
//! the same computation on unbounded naturals reduced modulo 2^w, which is the definition in
//! `Inlean.lean`, and the small widths also against Rust's own `u128` arithmetic. Every call
//! is checked for leaks.

use inlean_runtime::{box_, ctor_get, dec, inc, is_scalar, unbox};
use inlean_runtime::{live_objects, nat, uint, Nat, Obj};
use std::cmp::Ordering;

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
}

fn binop(f: unsafe fn(Obj, Obj) -> Obj, a: &Nat, b: &Nat) -> Nat {
    unsafe { Nat::from_raw(f(a.as_raw(), b.as_raw())) }
}

fn pow2(k: usize) -> Nat {
    let mut limbs = vec![0u64; k / 64 + 1];
    limbs[k / 64] = 1 << (k % 64);
    Nat::from_limbs(&limbs)
}

/// `x` modulo 2^w.
fn wrap(x: &Nat, w: usize) -> Nat {
    binop(nat::nat_mod, x, &pow2(w))
}

/// `x` cut to `w` bits, by masking its limbs in Rust.
fn masked(limbs: &[u64], w: usize) -> Nat {
    let mut out = limbs.to_vec();
    out.truncate(w.div_ceil(64));
    if w % 64 != 0 {
        if let Some(top) = out.get_mut(w / 64) {
            *top &= (1u64 << (w % 64)) - 1;
        }
    }
    Nat::from_limbs(&out)
}

/// The value of an `Option Nat` object, which this consumes.
unsafe fn option(o: Obj) -> Option<Nat> {
    if is_scalar(o) {
        assert_eq!(unbox(o), 0, "none is the scalar 0");
        return None;
    }
    let value = ctor_get(o, 0);
    inc(value);
    dec(o);
    Some(Nat::from_raw(value))
}

type Unary = unsafe fn(Obj, Obj) -> Obj;
type Binary = unsafe fn(Obj, Obj, Obj) -> Obj;

fn unary(f: Unary, w: &Nat, a: &Nat) -> Nat {
    unsafe { Nat::from_raw(f(w.as_raw(), a.as_raw())) }
}

fn binary(f: Binary, w: &Nat, a: &Nat, b: &Nat) -> Nat {
    unsafe { Nat::from_raw(f(w.as_raw(), a.as_raw(), b.as_raw())) }
}

fn checked(f: Binary, w: &Nat, a: &Nat, b: &Nat) -> Option<Nat> {
    unsafe { option(f(w.as_raw(), a.as_raw(), b.as_raw())) }
}

/// Values of width `w`: the edges and random ones of every length.
fn values(w: usize, rng: &mut Rng) -> Vec<Nat> {
    let mut out: Vec<Vec<u64>> = vec![vec![], vec![1], vec![2], vec![(1 << 63) - 1], vec![1 << 63], vec![u64::MAX], vec![0, 1], vec![1, 0, 1], vec![0, 0, 0, 1]];
    let limbs = w.div_ceil(64).max(1);
    out.push(vec![u64::MAX; limbs]);
    let mut top = vec![0u64; limbs];
    if w > 0 {
        top[(w - 1) / 64] = 1 << ((w - 1) % 64);
    }
    out.push(top.clone());
    top[0] |= 1;
    out.push(top);
    for len in 1..=limbs {
        for _ in 0..3 {
            let mut v: Vec<u64> = (0..len).map(|_| rng.next()).collect();
            if rng.next() % 3 == 0 && len > 2 {
                v[1] = 0;
            }
            out.push(v);
        }
    }
    let mut seen: Vec<Nat> = Vec::new();
    for v in out {
        let n = masked(&v, w);
        if !seen.contains(&n) {
            seen.push(n);
        }
    }
    seen
}

const WIDTHS: [usize; 16] = [0, 1, 7, 8, 16, 32, 63, 64, 65, 100, 127, 128, 129, 256, 512, 1000];

#[test]
fn operations_agree_with_modular_arithmetic_without_leaks() {
    let mut rng = Rng(0x0417);
    for w in WIDTHS {
        let wn = Nat::from(w as u64);
        let modulus = pow2(w);
        let values = values(w, &mut rng);
        let shifts: Vec<Nat> = [0usize, 1, 7, 63, 64, 65, w.saturating_sub(1), w, w + 1, w + 64]
            .into_iter()
            .map(|k| Nat::from(k as u64))
            .chain([Nat::from(u64::MAX), pow2(100)])
            .collect();
        let start = live_objects();
        for a in &values {
            // Unary operations.
            let not = binop(nat::nat_sub, &binop(nat::nat_sub, &modulus, &Nat::from(1u8)), a);
            let not = if w == 0 { Nat::from(0u8) } else { not };
            assert_eq!(unary(uint::complement, &wn, a), not, "~~~{a} at {w}");
            assert_eq!(unary(uint::neg, &wn, a), wrap(&binop(nat::nat_sub, &modulus, a), w), "-{a} at {w}");
            for k in &shifts {
                let small = u128::try_from(k).ok().filter(|&k| k < 4096).map(|k| k as u64);
                let left = match small {
                    Some(k) => wrap(&binop(nat::nat_shiftl, a, &Nat::from(k)), w),
                    None => Nat::from(0u8),
                };
                assert_eq!(binary(uint::shift_left, &wn, a, k), left, "{a} <<< {k} at {w}");
                let right = match small {
                    Some(_) => binop(nat::nat_shiftr, a, k),
                    None => Nat::from(0u8),
                };
                assert_eq!(binary(uint::shift_right, &wn, a, k), right, "{a} >>> {k} at {w}");
            }
            // Resizing to every width, and `ofNat` of numbers larger than the width.
            for v in WIDTHS {
                assert_eq!(binary(uint::resize, &wn, a, &Nat::from(v as u64)), wrap(a, v), "resize {a} from {w} to {v}");
            }
            let big = binop(nat::nat_add, &binop(nat::nat_mul, a, &modulus), &Nat::from(5u8));
            assert_eq!(unary(uint::of_nat, &wn, &big), wrap(&big, w), "ofNat {big} at {w}");
            assert_eq!(unary(uint::of_nat, &wn, a), *a, "ofNat {a} at {w}");

            for b in &values {
                let sum = binop(nat::nat_add, a, b);
                let product = binop(nat::nat_mul, a, b);
                assert_eq!(binary(uint::add, &wn, a, b), wrap(&sum, w), "{a} + {b} at {w}");
                assert_eq!(binary(uint::sub, &wn, a, b), wrap(&binop(nat::nat_sub, &binop(nat::nat_add, a, &modulus), b), w), "{a} - {b} at {w}");
                assert_eq!(binary(uint::mul, &wn, a, b), wrap(&product, w), "{a} * {b} at {w}");
                assert_eq!(binary(uint::div, &wn, a, b), binop(nat::nat_div, a, b), "{a} / {b} at {w}");
                assert_eq!(binary(uint::mod_, &wn, a, b), binop(nat::nat_mod, a, b), "{a} % {b} at {w}");
                assert_eq!(binary(uint::land, &wn, a, b), binop(nat::nat_land, a, b));
                assert_eq!(binary(uint::lor, &wn, a, b), binop(nat::nat_lor, a, b));
                assert_eq!(binary(uint::xor, &wn, a, b), binop(nat::nat_lxor, a, b));
                let add_over = sum >= modulus;
                let mul_over = product >= modulus;
                assert_eq!(unsafe { uint::add_overflow(wn.as_raw(), a.as_raw(), b.as_raw()) } != 0, add_over, "addOverflow {a} {b} at {w}");
                assert_eq!(unsafe { uint::mul_overflow(wn.as_raw(), a.as_raw(), b.as_raw()) } != 0, mul_over, "mulOverflow {a} {b} at {w}");
                assert_eq!(checked(uint::checked_add, &wn, a, b), (!add_over).then(|| sum.clone()), "checkedAdd {a} {b} at {w}");
                assert_eq!(checked(uint::checked_mul, &wn, a, b), (!mul_over).then(|| product.clone()), "checkedMul {a} {b} at {w}");
                let difference = (a.cmp(b) != Ordering::Less).then(|| binop(nat::nat_sub, a, b));
                assert_eq!(checked(uint::checked_sub, &wn, a, b), difference, "checkedSub {a} {b} at {w}");
                let zero = Nat::from(0u8);
                let quotient = (*b != zero).then(|| binop(nat::nat_div, a, b));
                assert_eq!(checked(uint::checked_div, &wn, a, b), quotient, "checkedDiv {a} {b} at {w}");
                for c in values.iter().step_by(3).chain([b, &zero]) {
                    let expected = (*c != zero).then(|| binop(nat::nat_div, &product, c)).filter(|q| *q < modulus);
                    let got = unsafe { option(uint::mul_div(wn.as_raw(), a.as_raw(), b.as_raw(), c.as_raw())) };
                    assert_eq!(got, expected, "mulDiv {a} {b} {c} at {w}");
                }
            }
        }
        assert_eq!(live_objects(), start, "objects leaked at width {w}");
    }
}

/// Widths of up to 64 bits against `u128` arithmetic, on random values.
#[test]
fn small_widths_agree_with_u128() {
    let mut rng = Rng(0xfeed);
    let start = live_objects();
    for w in [1usize, 7, 8, 16, 31, 32, 33, 63, 64] {
        let wn = Nat::from(w as u64);
        let mask = if w == 64 { u64::MAX } else { (1u64 << w) - 1 };
        let n = |x: u64| Nat::from(x);
        for i in 0..3000 {
            let pick = |rng: &mut Rng| match i % 4 {
                0 => rng.next() & mask,
                1 => (rng.next() >> (rng.next() % 64)) & mask,
                2 => mask - (rng.next() % 3).min(mask),
                _ => rng.next() % 5 & mask,
            };
            let (a, b, c) = (pick(&mut rng), pick(&mut rng), pick(&mut rng));
            let (na, nb, nc) = (n(a), n(b), n(c));
            let m = mask as u128;
            assert_eq!(binary(uint::add, &wn, &na, &nb), n(((a as u128 + b as u128) & m) as u64));
            assert_eq!(binary(uint::sub, &wn, &na, &nb), n(a.wrapping_sub(b) & mask));
            assert_eq!(binary(uint::mul, &wn, &na, &nb), n(((a as u128 * b as u128) & m) as u64));
            assert_eq!(unary(uint::neg, &wn, &na), n(a.wrapping_neg() & mask));
            assert_eq!(unary(uint::complement, &wn, &na), n(!a & mask));
            let k = rng.next() % 70;
            assert_eq!(binary(uint::shift_left, &wn, &na, &n(k)), n(if (k as usize) < w { (a << k) & mask } else { 0 }));
            assert_eq!(binary(uint::shift_right, &wn, &na, &n(k)), n(if (k as usize) < w { a >> k } else { 0 }));
            let sum = a as u128 + b as u128;
            let product = a as u128 * b as u128;
            assert_eq!(checked(uint::checked_add, &wn, &na, &nb), (sum <= m).then(|| n(sum as u64)));
            assert_eq!(checked(uint::checked_mul, &wn, &na, &nb), (product <= m).then(|| n(product as u64)));
            assert_eq!(checked(uint::checked_sub, &wn, &na, &nb), a.checked_sub(b).map(n));
            assert_eq!(checked(uint::checked_div, &wn, &na, &nb), a.checked_div(b).map(n));
            let expected = product.checked_div(c as u128).filter(|&q| q <= m).map(|q| n(q as u64));
            let got = unsafe { option(uint::mul_div(wn.as_raw(), na.as_raw(), nb.as_raw(), nc.as_raw())) };
            assert_eq!(got, expected, "mulDiv {a} {b} {c} at {w}");
        }
    }
    assert_eq!(live_objects(), start);
}

/// A shift amount or a width too large for a word: nothing is left of the value.
#[test]
fn huge_shift_amounts_and_widths() {
    let start = live_objects();
    check_huge_shifts_and_widths();
    assert_eq!(live_objects(), start);
}

fn check_huge_shifts_and_widths() {
    let huge = pow2(200);
    for w in [8u64, 64, 256] {
        let wn = Nat::from(w);
        let a = Nat::from_limbs(&[u64::MAX, u64::MAX, u64::MAX, u64::MAX]);
        let a = wrap(&a, w as usize);
        assert_eq!(binary(uint::shift_left, &wn, &a, &huge), Nat::from(0u8));
        assert_eq!(binary(uint::shift_right, &wn, &a, &huge), Nat::from(0u8));
        // A huge target width keeps the value.
        assert_eq!(binary(uint::resize, &wn, &a, &huge), a);
    }
    // At a huge width every value fits: `ofNat` is the identity and nothing overflows.
    let big = Nat::from_limbs(&[1, 2, 3, 4, 5, 6, 7, 8, 9]);
    assert_eq!(unary(uint::of_nat, &huge, &big), big);
    assert_eq!(unsafe { uint::mul_overflow(huge.as_raw(), big.as_raw(), big.as_raw()) }, 0);
    assert_eq!(unsafe { uint::add_overflow(huge.as_raw(), big.as_raw(), big.as_raw()) }, 0);
    // Zero is a scalar, and `neg` of zero returns its argument.
    let zero = unsafe { Nat::from_raw(box_(0)) };
    assert_eq!(unary(uint::neg, &Nat::from(256u64), &zero), zero);
}

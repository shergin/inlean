//! Arithmetic on natural numbers of any size.
//!
//! A number is a slice of 64-bit limbs, least significant first, without leading zero
//! limbs; zero is the empty slice. The algorithms are the schoolbook ones: simple, and fast
//! enough for numbers of a few hundred digits.

use std::cmp::Ordering;

/// How many limbs a number holds without an allocation: enough for the product of two
/// 256-bit numbers.
const INLINE: usize = 8;

/// The limbs of a number being computed: a vector that stays on the stack while it is short.
pub struct Limbs {
    inline: [u64; INLINE],
    /// The length while the limbs are inline; `heap` holds them once they outgrow that.
    len: usize,
    spilled: bool,
    heap: Vec<u64>,
}

impl Limbs {
    pub fn new() -> Limbs {
        Limbs { inline: [0; INLINE], len: 0, spilled: false, heap: Vec::new() }
    }

    pub fn zeros(len: usize) -> Limbs {
        let mut limbs = Limbs::new();
        match len <= INLINE {
            // The inline limbs start as zeros.
            true => limbs.len = len,
            false => limbs.resize(len, 0),
        }
        limbs
    }

    pub fn push(&mut self, limb: u64) {
        if !self.spilled && self.len < INLINE {
            self.inline[self.len] = limb;
            self.len += 1;
        } else {
            self.spill(1).push(limb);
        }
    }

    pub fn pop(&mut self) -> Option<u64> {
        if self.spilled {
            return self.heap.pop();
        }
        self.len = self.len.checked_sub(1)?;
        Some(self.inline[self.len])
    }

    #[cfg(test)]
    pub fn truncate(&mut self, len: usize) {
        match self.spilled {
            true => self.heap.truncate(len),
            false => self.len = self.len.min(len),
        }
    }

    pub fn resize(&mut self, len: usize, limb: u64) {
        if !self.spilled && len <= INLINE {
            if len > self.len {
                self.inline[self.len..len].fill(limb);
            }
            self.len = len;
        } else {
            self.spill(len).resize(len, limb);
        }
    }

    pub fn extend_from_slice(&mut self, limbs: &[u64]) {
        if !self.spilled && self.len + limbs.len() <= INLINE {
            self.inline[self.len..self.len + limbs.len()].copy_from_slice(limbs);
            self.len += limbs.len();
        } else {
            self.spill(limbs.len()).extend_from_slice(limbs);
        }
    }

    /// Moves the limbs to the heap, with room for `more`.
    fn spill(&mut self, more: usize) -> &mut Vec<u64> {
        if !self.spilled {
            self.heap = Vec::with_capacity(self.len + more);
            self.heap.extend_from_slice(&self.inline[..self.len]);
            self.spilled = true;
        }
        &mut self.heap
    }
}

impl std::ops::Deref for Limbs {
    type Target = [u64];

    fn deref(&self) -> &[u64] {
        match self.spilled {
            true => &self.heap,
            false => &self.inline[..self.len],
        }
    }
}

impl std::ops::DerefMut for Limbs {
    fn deref_mut(&mut self) -> &mut [u64] {
        match self.spilled {
            true => &mut self.heap,
            false => &mut self.inline[..self.len],
        }
    }
}

impl From<&[u64]> for Limbs {
    fn from(limbs: &[u64]) -> Limbs {
        let mut out = Limbs::new();
        out.extend_from_slice(limbs);
        out
    }
}

impl FromIterator<u64> for Limbs {
    fn from_iter<I: IntoIterator<Item = u64>>(limbs: I) -> Limbs {
        let mut out = Limbs::new();
        for limb in limbs {
            out.push(limb);
        }
        out
    }
}

fn trim(mut limbs: Limbs) -> Limbs {
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    limbs
}

pub fn compare(a: &[u64], b: &[u64]) -> Ordering {
    a.len().cmp(&b.len()).then_with(|| a.iter().rev().cmp(b.iter().rev()))
}

pub fn add(a: &[u64], b: &[u64]) -> Limbs {
    let (long, short) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let mut out = Limbs::zeros(long.len() + 1);
    let limbs: &mut [u64] = &mut out;
    limbs[..long.len()].copy_from_slice(long);
    let mut carry = false;
    for (i, limb) in limbs.iter_mut().enumerate() {
        if i >= short.len() && !carry {
            break;
        }
        let (sum, c1) = limb.overflowing_add(short.get(i).copied().unwrap_or(0));
        let (sum, c2) = sum.overflowing_add(carry as u64);
        carry = c1 || c2;
        *limb = sum;
    }
    trim(out)
}

/// `a - b`, for `a >= b`.
pub fn sub(a: &[u64], b: &[u64]) -> Limbs {
    let mut out = Limbs::from(a);
    let mut borrow = false;
    for (i, limb) in out.iter_mut().enumerate() {
        if i >= b.len() && !borrow {
            break;
        }
        let (diff, b1) = limb.overflowing_sub(b.get(i).copied().unwrap_or(0));
        let (diff, b2) = diff.overflowing_sub(borrow as u64);
        borrow = b1 || b2;
        *limb = diff;
    }
    trim(out)
}

pub fn mul(a: &[u64], b: &[u64]) -> Limbs {
    if a.is_empty() || b.is_empty() {
        return Limbs::new();
    }
    let mut product = Limbs::zeros(a.len() + b.len());
    let out: &mut [u64] = &mut product;
    for (i, &x) in a.iter().enumerate() {
        let mut carry = 0u128;
        for (j, &y) in b.iter().enumerate() {
            let t = x as u128 * y as u128 + out[i + j] as u128 + carry;
            out[i + j] = t as u64;
            carry = t >> 64;
        }
        out[i + b.len()] = carry as u64;
    }
    trim(product)
}

/// Quotient and remainder by one nonzero limb.
pub fn divrem_small(a: &[u64], b: u64) -> (Limbs, u64) {
    let mut digits = Limbs::zeros(a.len());
    let quotient: &mut [u64] = &mut digits;
    let mut remainder = 0u64;
    for i in (0..a.len()).rev() {
        if remainder == 0 {
            // No carry from above: a division of machine words.
            quotient[i] = a[i] / b;
            remainder = a[i] % b;
            continue;
        }
        let current = ((remainder as u128) << 64) | a[i] as u128;
        quotient[i] = (current / b as u128) as u64;
        remainder = (current % b as u128) as u64;
    }
    (trim(digits), remainder)
}

/// Quotient and remainder of the two-limb number `high`, `low` by `divisor`, for a divisor
/// with its top bit set and `high` below it, so that the quotient fits a limb. Two divisions
/// of machine words, where dividing a `u128` is a call into a general routine.
fn div_two_by_one(high: u64, low: u64, divisor: u64) -> (u64, u64) {
    const HALF: u64 = 1 << 32;
    let (d1, d0) = (divisor >> 32, divisor & (HALF - 1));
    let (l1, l0) = (low >> 32, low & (HALF - 1));
    // One half-limb digit of the quotient of `top`, `next` by the divisor.
    let digit = |top: u64, next: u64| {
        let mut q = top / d1;
        let mut r = top % d1;
        while q >= HALF || q * d0 > (r << 32 | next) {
            q -= 1;
            r += d1;
            if r >= HALF {
                break;
            }
        }
        q
    };
    let q1 = digit(high, l1);
    let middle = (high << 32 | l1).wrapping_sub(q1.wrapping_mul(divisor));
    let q0 = digit(middle, l0);
    let remainder = (middle << 32 | l0).wrapping_sub(q0.wrapping_mul(divisor));
    (q1 << 32 | q0, remainder)
}

/// Quotient and remainder, for nonzero `b`. Knuth's algorithm D.
pub fn divrem(a: &[u64], b: &[u64]) -> (Limbs, Limbs) {
    if compare(a, b) == Ordering::Less {
        return (Limbs::new(), Limbs::from(a));
    }
    if let [single] = b {
        let (quotient, remainder) = divrem_small(a, *single);
        return (quotient, if remainder == 0 { Limbs::new() } else { Limbs::from(&[remainder][..]) });
    }
    // Normalize so that the divisor's top bit is set; the quotient is unchanged.
    let shift = b[b.len() - 1].leading_zeros() as usize;
    let normalized = |x: &[u64], extra: usize| {
        let mut out = Limbs::zeros(x.len() + extra);
        let mut carry = 0u64;
        for (limb, &value) in out.iter_mut().zip(x) {
            *limb = if shift == 0 { value } else { (value << shift) | carry };
            carry = if shift == 0 { 0 } else { value >> (64 - shift) };
        }
        if extra != 0 {
            out[x.len()] = carry;
        }
        out
    };
    // `a` is not below `b`, so it has at least as many limbs, and one more for the shift.
    let divisor = normalized(b, 0);
    let mut dividend = normalized(a, 1);
    // Plain slices from here on: the loops below index them heavily.
    let (b, a): (&[u64], &mut [u64]) = (&divisor, &mut dividend);
    let n = b.len();
    let m = a.len() - n - 1;
    let mut digits = Limbs::zeros(m + 1);
    let quotient: &mut [u64] = &mut digits;
    for j in (0..=m).rev() {
        // Estimate the quotient digit from the top two limbs, then correct it.
        let (mut digit, mut rest) = if a[j + n] < b[n - 1] {
            let (digit, rest) = div_two_by_one(a[j + n], a[j + n - 1], b[n - 1]);
            (digit as u128, rest as u128)
        } else {
            // The estimate does not fit a limb; the correction below brings it down.
            let top = ((a[j + n] as u128) << 64) | a[j + n - 1] as u128;
            (top / b[n - 1] as u128, top % b[n - 1] as u128)
        };
        while digit >> 64 != 0 || digit * b[n - 2] as u128 > ((rest << 64) | a[j + n - 2] as u128) {
            digit -= 1;
            rest += b[n - 1] as u128;
            if rest >> 64 != 0 {
                break;
            }
        }
        // a[j..=j+n] -= digit * b
        let mut carry = 0u128;
        let mut borrow = false;
        for i in 0..n {
            let product = digit * b[i] as u128 + carry;
            carry = product >> 64;
            let (diff, b1) = a[i + j].overflowing_sub(product as u64);
            let (diff, b2) = diff.overflowing_sub(borrow as u64);
            a[i + j] = diff;
            borrow = b1 || b2;
        }
        let (diff, b1) = a[j + n].overflowing_sub(carry as u64);
        let (diff, b2) = diff.overflowing_sub(borrow as u64);
        a[j + n] = diff;
        if b1 || b2 {
            // The estimate was one too large: add the divisor back.
            digit -= 1;
            let mut carry = false;
            for i in 0..n {
                let (sum, c1) = a[i + j].overflowing_add(b[i]);
                let (sum, c2) = sum.overflowing_add(carry as u64);
                a[i + j] = sum;
                carry = c1 || c2;
            }
            a[j + n] = a[j + n].wrapping_add(carry as u64);
        }
        quotient[j] = digit as u64;
    }
    let remainder = shr(&a[..n], shift);
    (trim(digits), remainder)
}

pub fn shl(a: &[u64], bits: usize) -> Limbs {
    if a.is_empty() {
        return Limbs::new();
    }
    let (limbs, bits) = (bits / 64, bits % 64);
    let mut shifted = Limbs::zeros(limbs + a.len() + 1);
    let out = &mut shifted[limbs..];
    if bits == 0 {
        out[..a.len()].copy_from_slice(a);
    } else {
        let mut carry = 0u64;
        for (limb, &x) in out.iter_mut().zip(a) {
            *limb = (x << bits) | carry;
            carry = x >> (64 - bits);
        }
        out[a.len()] = carry;
    }
    trim(shifted)
}

pub fn shr(a: &[u64], bits: usize) -> Limbs {
    let (limbs, bits) = (bits / 64, bits % 64);
    if limbs >= a.len() {
        return Limbs::new();
    }
    let a = &a[limbs..];
    if bits == 0 {
        return trim(Limbs::from(a));
    }
    let mut out = Limbs::zeros(a.len());
    for (i, limb) in out.iter_mut().enumerate() {
        let high = a.get(i + 1).copied().unwrap_or(0);
        *limb = (a[i] >> bits) | (high << (64 - bits));
    }
    trim(out)
}

pub fn bitwise(a: &[u64], b: &[u64], op: fn(u64, u64) -> u64) -> Limbs {
    let len = a.len().max(b.len());
    trim((0..len).map(|i| op(a.get(i).copied().unwrap_or(0), b.get(i).copied().unwrap_or(0))).collect())
}

/// The number of bits in the binary representation; zero for zero.
pub fn bit_length(a: &[u64]) -> usize {
    match a.last() {
        Some(top) => a.len() * 64 - top.leading_zeros() as usize,
        None => 0,
    }
}

/// `n` for a number that is 2^n.
pub fn power_of_two(a: &[u64]) -> Option<usize> {
    let (top, rest) = a.split_last()?;
    (top.is_power_of_two() && rest.iter().all(|&limb| limb == 0)).then(|| rest.len() * 64 + top.trailing_zeros() as usize)
}

/// `a` modulo 2^bits, for an `a` that has more bits than that.
pub fn low_bits(a: &[u64], bits: usize) -> Limbs {
    let mut out = Limbs::from(&a[..bits.div_ceil(64)]);
    if bits % 64 != 0 {
        *out.last_mut().unwrap() &= (1 << (bits % 64)) - 1;
    }
    trim(out)
}

pub fn pow(base: &[u64], mut exponent: usize) -> Limbs {
    if base == [2] {
        return shl(&[1], exponent);
    }
    let mut result = Limbs::from(&[1u64][..]);
    let mut square = Limbs::from(base);
    while exponent != 0 {
        if exponent & 1 == 1 {
            result = mul(&result, &square);
        }
        exponent >>= 1;
        if exponent != 0 {
            square = mul(&square, &square);
        }
    }
    result
}

pub fn gcd(a: &[u64], b: &[u64]) -> Limbs {
    let (mut a, mut b) = (Limbs::from(a), Limbs::from(b));
    while !b.is_empty() {
        let (_, remainder) = divrem(&a, &b);
        a = b;
        b = remainder;
    }
    a
}

/// 10^19, the largest power of ten in one limb.
const CHUNK: u64 = 10_000_000_000_000_000_000;
const CHUNK_DIGITS: usize = 19;

pub fn to_decimal(a: &[u64]) -> String {
    if a.is_empty() {
        return "0".to_owned();
    }
    let mut chunks = Vec::new();
    let mut rest = Limbs::from(a);
    while !rest.is_empty() {
        let (quotient, remainder) = divrem_small(&rest, CHUNK);
        chunks.push(remainder);
        rest = quotient;
    }
    let mut out = chunks.pop().unwrap_or(0).to_string();
    for chunk in chunks.iter().rev() {
        out.push_str(&format!("{chunk:019}"));
    }
    out
}

/// Parses a nonempty string of decimal digits.
pub fn from_decimal(digits: &str) -> Option<Limbs> {
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let mut out: Limbs = Limbs::new();
    let bytes = digits.as_bytes();
    let mut start = 0;
    while start < bytes.len() {
        // The first chunk takes the odd digits so that every later chunk is full.
        let len = match (bytes.len() - start) % CHUNK_DIGITS {
            0 => CHUNK_DIGITS,
            partial => partial,
        };
        let chunk: u64 = digits[start..start + len].parse().ok()?;
        out = add(&mul(&out, &[10u64.pow(len as u32)]), &[chunk]);
        start += len;
    }
    Some(trim(out))
}

#[cfg(test)]
mod tests {
    use super::*;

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

        /// `len` limbs with a nonzero top limb.
        fn number(&mut self, len: usize) -> Vec<u64> {
            let mut out: Vec<u64> = (0..len).map(|_| self.next()).collect();
            if let Some(top) = out.last_mut() {
                *top |= 1 << (self.next() % 64);
            }
            out
        }
    }

    /// Reference arithmetic on plain vectors, without `Limbs` or any shortcut.
    fn ref_trim(mut v: Vec<u64>) -> Vec<u64> {
        while v.last() == Some(&0) {
            v.pop();
        }
        v
    }

    fn ref_add(a: &[u64], b: &[u64]) -> Vec<u64> {
        let mut out = vec![0u64; a.len().max(b.len()) + 1];
        let mut carry = 0u128;
        for (i, slot) in out.iter_mut().enumerate() {
            let sum = a.get(i).copied().unwrap_or(0) as u128 + b.get(i).copied().unwrap_or(0) as u128 + carry;
            *slot = sum as u64;
            carry = sum >> 64;
        }
        ref_trim(out)
    }

    fn ref_mul(a: &[u64], b: &[u64]) -> Vec<u64> {
        let mut out = vec![0u64; a.len() + b.len() + 1];
        for (i, &x) in a.iter().enumerate() {
            let mut carry = 0u128;
            for j in 0..=b.len() {
                let y = b.get(j).copied().unwrap_or(0);
                let t = x as u128 * y as u128 + out[i + j] as u128 + carry;
                out[i + j] = t as u64;
                carry = t >> 64;
            }
            out[i + b.len() + 1] = carry as u64;
        }
        ref_trim(out)
    }

    /// `a` shifted left one bit at a time.
    fn ref_shl(a: &[u64], bits: usize) -> Vec<u64> {
        let mut out = a.to_vec();
        for _ in 0..bits {
            out = ref_add(&out, &out);
        }
        out
    }

    /// The number 2^k, built without `shl` or `pow`.
    fn ref_pow2(k: usize) -> Vec<u64> {
        let mut out = vec![0u64; k / 64 + 1];
        out[k / 64] = 1 << (k % 64);
        out
    }

    fn v(limbs: &Limbs) -> Vec<u64> {
        limbs.to_vec()
    }

    #[test]
    fn limbs_grow_and_shrink_across_the_inline_capacity() {
        let mut limbs = Limbs::new();
        let mut model: Vec<u64> = Vec::new();
        for i in 0..20u64 {
            limbs.push(i * 3 + 1);
            model.push(i * 3 + 1);
            assert_eq!(&*limbs, &model[..]);
        }
        while let Some(top) = model.pop() {
            assert_eq!(limbs.pop(), Some(top));
            assert_eq!(&*limbs, &model[..]);
        }
        assert_eq!(limbs.pop(), None);

        // Exactly the capacity stays inline; one more moves to the heap, keeping the contents.
        for len in [0, 1, INLINE - 1, INLINE, INLINE + 1, 2 * INLINE, 3 * INLINE + 5] {
            let source: Vec<u64> = (1..=len as u64).collect();
            let from = Limbs::from(&source[..]);
            assert_eq!(&*from, &source[..]);
            let collected: Limbs = source.iter().copied().collect();
            assert_eq!(&*collected, &source[..]);
            let zeros = Limbs::zeros(len);
            assert_eq!(&*zeros, &vec![0u64; len][..]);
        }
    }

    #[test]
    fn limbs_resize_truncate_and_extend() {
        for start in [0, 3, INLINE, INLINE + 2] {
            for target in [0, 1, INLINE - 1, INLINE, INLINE + 1, 17] {
                let mut limbs: Limbs = (1..=start as u64).collect();
                let mut model: Vec<u64> = (1..=start as u64).collect();
                limbs.resize(target, 7);
                model.resize(target, 7);
                assert_eq!(&*limbs, &model[..], "resize {start} -> {target}");
                limbs.extend_from_slice(&[9, 8, 7, 6, 5]);
                model.extend_from_slice(&[9, 8, 7, 6, 5]);
                assert_eq!(&*limbs, &model[..], "extend after resize {start} -> {target}");
                limbs.truncate(target / 2);
                model.truncate(target / 2);
                assert_eq!(&*limbs, &model[..], "truncate after resize {start} -> {target}");
                for slot in limbs.iter_mut() {
                    *slot ^= 1;
                }
                for slot in model.iter_mut() {
                    *slot ^= 1;
                }
                assert_eq!(&*limbs, &model[..]);
                limbs.push(42);
                model.push(42);
                assert_eq!(&*limbs, &model[..]);
            }
        }
        // Truncating past the length changes nothing.
        let mut limbs = Limbs::from(&[1u64, 2, 3][..]);
        limbs.truncate(10);
        assert_eq!(&*limbs, &[1, 2, 3]);
    }

    /// Results of 7, 8, 9 and 16 or more limbs, on both sides of the inline capacity.
    #[test]
    fn arithmetic_results_across_the_inline_capacity() {
        let mut rng = Rng(0x5eed);
        let lens = [0usize, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 17, 24, 33];
        for &la in &lens {
            for &lb in &lens {
                let (a, b) = (rng.number(la), rng.number(lb));
                let sum = add(&a, &b);
                assert_eq!(v(&sum), ref_add(&a, &b), "add {la}+{lb}");
                let product = mul(&a, &b);
                assert_eq!(v(&product), ref_mul(&a, &b), "mul {la}*{lb}");
                if !b.is_empty() {
                    let (q, r) = divrem(&product, &b);
                    assert_eq!(v(&q), a, "div {la}*{lb}");
                    assert!(r.is_empty(), "rem {la}*{lb}");
                    // A remainder that is not zero, and a quotient that crosses the capacity.
                    let shifted = add(&product, &a.get(..1).map_or(vec![], |x| x.to_vec()));
                    let (q, r) = divrem(&shifted, &b);
                    let back = add(&mul(&q, &b), &r);
                    assert_eq!(v(&back), v(&shifted), "q*b+r {la} {lb}");
                    assert_eq!(compare(&r, &b), Ordering::Less, "r < b {la} {lb}");
                }
                if la >= lb && compare(&a, &b) != Ordering::Less {
                    let diff = sub(&a, &b);
                    assert_eq!(v(&add(&diff, &b)), a, "sub {la}-{lb}");
                }
            }
        }
        // All-ones operands: carries run through every limb and the result grows by one.
        for len in [6usize, 7, 8, 9, 15, 16, 17] {
            let ones = vec![u64::MAX; len];
            let sum = add(&ones, &[1]);
            assert_eq!(sum.len(), len + 1);
            assert_eq!(v(&sum), ref_pow2(64 * len));
            assert_eq!(v(&mul(&ones, &ones)), ref_mul(&ones, &ones));
            assert_eq!(v(&sub(&sum, &[1])), ones);
        }
    }

    #[test]
    fn shifts_across_the_inline_capacity() {
        let mut rng = Rng(7);
        for len in [1usize, 2, 7, 8, 9, 16] {
            let a = rng.number(len);
            for bits in [0usize, 1, 63, 64, 65, 127, 128, 200, 448, 511, 512, 513, 1000] {
                let left = shl(&a, bits);
                assert_eq!(v(&left), ref_shl(&a, bits), "shl {len} limbs by {bits}");
                assert_eq!(v(&shr(&left, bits)), a, "shr back {len} limbs by {bits}");
                let (q, _) = divrem(&a, &ref_pow2(bits));
                assert_eq!(v(&shr(&a, bits)), v(&q), "shr {len} limbs by {bits} against division");
            }
        }
        assert!(shl(&[], 1000).is_empty());
        assert!(shr(&[1, 2, 3], 192).is_empty());
    }

    #[test]
    fn power_of_two_recognises_exactly_the_powers() {
        for k in [0usize, 1, 62, 63, 64, 65, 127, 128, 255, 256, 511, 512, 1000] {
            assert_eq!(power_of_two(&ref_pow2(k)), Some(k));
            assert_eq!(power_of_two(&ref_add(&ref_pow2(k), &[1])), if k == 0 { Some(1) } else { None });
            if k > 0 {
                let below = sub(&ref_pow2(k), &[1]);
                assert_eq!(power_of_two(&below), if k == 1 { Some(0) } else { None }, "2^{k} - 1");
            }
        }
        assert_eq!(power_of_two(&[]), None);
        assert_eq!(power_of_two(&[3]), None);
        assert_eq!(power_of_two(&[1, 1]), None);
        assert_eq!(power_of_two(&[0, 6]), None);
    }

    /// `low_bits` and `shr` agree with Knuth division by the same power of two.
    #[test]
    fn low_bits_and_shr_agree_with_division() {
        let mut rng = Rng(99);
        for len in [1usize, 2, 4, 7, 8, 9, 16, 17] {
            let a = rng.number(len);
            for k in [1usize, 5, 63, 64, 65, 100, 128, 191, 192, 255, 256, 448, 511, 512, 1023] {
                if bit_length(&a) <= k {
                    continue;
                }
                let divisor = ref_pow2(k);
                let (q, r) = divrem(&a, &divisor);
                assert_eq!(v(&low_bits(&a, k)), v(&r), "{len} limbs mod 2^{k}");
                assert_eq!(v(&shr(&a, k)), v(&q), "{len} limbs div 2^{k}");
            }
        }
        // Low bits that are all zero trim to nothing.
        assert!(low_bits(&[0, 0, 5], 128).is_empty());
        assert_eq!(v(&low_bits(&[u64::MAX, u64::MAX], 65)), vec![u64::MAX, 1]);
    }

    #[test]
    fn pow_of_two_agrees_with_repeated_multiplication() {
        for exponent in [0usize, 1, 2, 63, 64, 65, 127, 128, 256, 511, 512, 513, 1100] {
            let mut expected = vec![1u64];
            for _ in 0..exponent {
                expected = ref_mul(&expected, &[2]);
            }
            assert_eq!(v(&pow(&[2], exponent)), expected, "2^{exponent}");
        }
        // Other bases take the general path; 4^n is 2^(2n).
        for exponent in [0usize, 1, 31, 32, 100, 300] {
            assert_eq!(v(&pow(&[4], exponent)), ref_pow2(2 * exponent), "4^{exponent}");
        }
        let three = pow(&[3], 200);
        let mut expected = vec![1u64];
        for _ in 0..200 {
            expected = ref_mul(&expected, &[3]);
        }
        assert_eq!(v(&three), expected);
    }
}

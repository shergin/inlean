//! Helpers shared by the conversion tests.

#![allow(dead_code)]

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

    /// `len` random limbs, some of them zero and some with a zero 32-bit half, so that every
    /// shape of limb comes up.
    pub fn limbs(&mut self, len: usize) -> Vec<u64> {
        (0..len)
            .map(|_| match self.next() % 8 {
                0 => 0,
                1 => self.next() & 0xffff_ffff,
                2 => self.next() & 0xffff_ffff_0000_0000,
                3 => u64::MAX,
                _ => self.next(),
            })
            .collect()
    }
}

/// Little-endian bytes of the limbs, for building a library number without the adapter.
pub fn le_bytes(limbs: &[u64]) -> Vec<u8> {
    limbs.iter().flat_map(|l| l.to_le_bytes()).collect()
}

/// Limbs with the given bits set, least significant first.
pub fn bits(set: &[usize]) -> Vec<u64> {
    let len = set.iter().map(|&b| b / 64 + 1).max().unwrap_or(0);
    let mut limbs = vec![0u64; len];
    for &b in set {
        limbs[b / 64] |= 1 << (b % 64);
    }
    limbs
}

/// The limbs of `2^k - 1`, `2^k` and `2^k + 1`, for `k > 0`.
pub fn around_power(k: usize) -> [Vec<u64>; 3] {
    assert!(k > 0);
    let power = bits(&[k]);
    let mut below = power.clone();
    for limb in below.iter_mut() {
        let (v, borrow) = limb.overflowing_sub(1);
        *limb = v;
        if !borrow {
            break;
        }
    }
    let mut above = power.clone();
    above[0] |= 1;
    [below, power, above]
}

/// Numbers at every boundary the conversions care about, as limbs (some with leading zero
/// limbs, which are the same numbers).
pub fn boundaries() -> Vec<Vec<u64>> {
    let mut out = vec![vec![], vec![0], vec![0, 0, 0], vec![1], vec![1, 0]];
    for k in [1, 31, 32, 33, 62, 63, 64, 65, 96, 127, 128, 129, 191, 192, 255, 256, 511, 512, 513, 1000, 4095, 4096, 5003] {
        out.extend(around_power(k));
    }
    // Limbs whose low or high 32-bit half is zero, alone and among others.
    for len in 1..=5 {
        out.push(vec![0xffff_ffff_0000_0000; len]);
        out.push(vec![0x0000_0000_ffff_ffff; len]);
        out.push((0..len).map(|i| if i % 2 == 0 { 0xdead_beef_0000_0000 } else { 0x0000_0000_cafe_f00d }).collect());
        out.push((0..len).map(|i| if i % 2 == 0 { 0 } else { 0x1_0000_0000 }).collect());
        out.push(vec![u64::MAX; len]);
    }
    // Each way out of Lean (up to 2 limbs, 3 to 8, 9 and more) and both sides of each switch,
    // with a top limb whose high or low 32-bit half is zero, under limbs of every shape.
    for len in [1, 2, 3, 4, 7, 8, 9, 10, 16, 17] {
        for top in [1, 0xffff_ffff, 0x1_0000_0000, 0xffff_ffff_0000_0000, 0x8000_0000_0000_0000, u64::MAX] {
            for below in [0, u64::MAX, 0xffff_ffff, 0xffff_ffff_0000_0000] {
                let mut limbs = vec![below; len];
                limbs[len - 1] = top;
                out.push(limbs);
            }
        }
    }
    out.push(vec![0, 0, 0x8000_0000]);
    out.push(vec![0x8000_0000, 0, 0]);
    out.push(vec![0x1234_5678_9abc_def0, 0x0fed_cba9_8765_4321, 1]);
    out
}

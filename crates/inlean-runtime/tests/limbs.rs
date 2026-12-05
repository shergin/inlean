//! `Nat` as 64-bit limbs, the power-of-two shortcuts of `nat_mod`, `nat_div` and `nat_pow`
//! against computations that avoid them, and the recycling of small objects.

use inlean_runtime::nat;
use inlean_runtime::{live_objects, Nat, Obj, TooLarge};

const SMALL_MAX: u64 = (usize::MAX >> 1) as u64;

/// A loop count: `native` normally, and the smaller `miri` under Miri, which interprets
/// every step and would take many minutes over the full counts. The smaller counts still
/// reach every size of number and every path; the native run keeps the full ones.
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

fn binop(f: unsafe fn(Obj, Obj) -> Obj, a: &Nat, b: &Nat) -> Nat {
    unsafe { Nat::from_raw(f(a.as_raw(), b.as_raw())) }
}

fn trimmed(limbs: &[u64]) -> Vec<u64> {
    let mut v = limbs.to_vec();
    while v.last() == Some(&0) {
        v.pop();
    }
    v
}

/// 2^k, from its limbs rather than by shifting or raising to a power.
fn pow2(k: usize) -> Nat {
    let mut limbs = vec![0u64; k / 64 + 1];
    limbs[k / 64] = 1 << (k % 64);
    Nat::from_limbs(&limbs)
}

/// The low `k` bits of `a`, masked limb by limb in Rust.
fn masked(a: &Nat, k: usize) -> Nat {
    let mut limbs = a.to_limbs();
    limbs.truncate(k.div_ceil(64));
    if k % 64 != 0 {
        if let Some(top) = limbs.get_mut(k / 64) {
            *top &= (1u64 << (k % 64)) - 1;
        }
    }
    Nat::from_limbs(&limbs)
}

/// `a` without its low `k` bits, shifted limb by limb in Rust.
fn shifted(a: &Nat, k: usize) -> Nat {
    let limbs = a.to_limbs();
    let (whole, bits) = (k / 64, k % 64);
    let out: Vec<u64> = (whole..limbs.len())
        .map(|i| {
            let low = limbs[i] >> bits;
            let high = if bits == 0 { 0 } else { limbs.get(i + 1).map_or(0, |h| h << (64 - bits)) };
            low | high
        })
        .collect();
    Nat::from_limbs(&out)
}

#[test]
fn limbs_round_trip() {
    let mut rng = Rng(1);
    for len in 0..12 {
        for _ in 0..size(20, 5) {
            let limbs = rng.limbs(len);
            let n = Nat::from_limbs(&limbs);
            assert_eq!(n.to_limbs(), trimmed(&limbs));
            assert_eq!(Nat::from_limbs(&n.to_limbs()), n);
            // Through decimal, an independent representation.
            let parsed: Nat = n.to_string().parse().unwrap();
            assert_eq!(parsed, n);
        }
    }
}

#[test]
fn zero_and_leading_zero_limbs() {
    assert_eq!(Nat::from_limbs(&[]), Nat::from(0u8));
    assert_eq!(Nat::from_limbs(&[0]), Nat::from(0u8));
    assert_eq!(Nat::from_limbs(&[0, 0, 0, 0]), Nat::from(0u8));
    assert_eq!(Nat::from(0u8).to_limbs(), Vec::<u64>::new());
    assert_eq!(Nat::from([0u64; 0]), Nat::from(0u8));
    assert_eq!(Nat::from([0u64; 8]), Nat::from(0u8));
    assert_eq!(Nat::from_limbs(&[5, 0, 0]), Nat::from(5u8));
    assert_eq!(Nat::from_limbs(&[5, 0, 0]).to_limbs(), vec![5]);
    assert_eq!(Nat::from_limbs(&[0, 1, 0, 0]), Nat::from(1u128 << 64));
    assert_eq!(Nat::from_limbs(&[0, 1, 0, 0]).to_limbs(), vec![0, 1]);
    // Equal numbers are equal whatever the padding, and hash alike.
    let mut set = std::collections::HashSet::new();
    set.insert(Nat::from_limbs(&[7, 0]));
    assert!(set.contains(&Nat::from_limbs(&[7])));
    assert!(set.contains(&Nat::from([7u64, 0, 0, 0])));
}

#[test]
fn values_at_the_small_and_word_boundaries() {
    for v in [1u64, 2, SMALL_MAX - 1, SMALL_MAX, SMALL_MAX + 1, u64::MAX - 1, u64::MAX] {
        let n = Nat::from_limbs(&[v]);
        assert_eq!(n, Nat::from(v), "{v}");
        assert_eq!(n.to_limbs(), vec![v]);
        assert_eq!(n.to_string(), v.to_string());
        assert_eq!(<[u64; 1]>::try_from(&n), Ok([v]));
        assert_eq!(<[u64; 3]>::try_from(&n), Ok([v, 0, 0]));
        assert_eq!(<[u64; 0]>::try_from(&n), Err(TooLarge));
    }
    // 2^64, 2^64 - 1 and 2^64 + 1 straddle the first limb.
    let two_64 = Nat::from_limbs(&[0, 1]);
    assert_eq!(two_64.to_string(), "18446744073709551616");
    assert_eq!(<[u64; 1]>::try_from(&two_64), Err(TooLarge));
    assert_eq!(<[u64; 2]>::try_from(&two_64), Ok([0, 1]));
    assert_eq!(Nat::from_limbs(&[1, 1]), Nat::from((1u128 << 64) + 1));
    assert_eq!(Nat::from(u128::MAX).to_limbs(), vec![u64::MAX, u64::MAX]);
    assert_eq!(<[u64; 2]>::try_from(Nat::from(u128::MAX)), Ok([u64::MAX; 2]));
    assert_eq!(<[u64; 1]>::try_from(Nat::from(u128::MAX)), Err(TooLarge));
}

#[test]
fn fixed_arrays_and_too_large() {
    let all_ones = [u64::MAX; 4];
    let n = Nat::from(all_ones);
    assert_eq!(n.to_string(), "115792089237316195423570985008687907853269984665640564039457584007913129639935");
    assert_eq!(<[u64; 4]>::try_from(&n), Ok(all_ones));
    assert_eq!(<[u64; 5]>::try_from(&n), Ok([u64::MAX, u64::MAX, u64::MAX, u64::MAX, 0]));
    assert_eq!(<[u64; 3]>::try_from(&n), Err(TooLarge));
    assert_eq!(<[u64; 3]>::try_from(n.clone()), Err(TooLarge));
    // 2^256 needs a fifth limb.
    let n = pow2(256);
    assert_eq!(<[u64; 4]>::try_from(&n), Err(TooLarge));
    assert_eq!(<[u64; 5]>::try_from(&n), Ok([0, 0, 0, 0, 1]));
    // Zero fits any width, even none.
    assert_eq!(<[u64; 0]>::try_from(Nat::from(0u8)), Ok([]));
    assert_eq!(<[u64; 2]>::try_from(Nat::from(0u8)), Ok([0, 0]));
}

#[test]
fn limb_conversions_do_not_leak() {
    let start = live_objects();
    let mut rng = Rng(2);
    for len in 0..10 {
        let limbs = rng.limbs(len);
        let n = Nat::from_limbs(&limbs);
        let _ = n.to_limbs();
        let _ = <[u64; 9]>::try_from(&n);
        let _ = <[u64; 2]>::try_from(n.clone());
        let fixed = [limbs.first().copied().unwrap_or(0), u64::MAX, 0];
        drop(Nat::from(fixed));
    }
    assert_eq!(live_objects(), start);
}

/// Dividends around 2^k and divisors that are, or nearly are, powers of two.
#[test]
fn mod_and_div_by_powers_of_two_agree_with_masks_and_shifts() {
    let start = live_objects();
    let mut rng = Rng(3);
    let ks = [0usize, 1, 7, 62, 63, 64, 65, 100, 127, 128, 129, 192, 255, 256, 257, 511, 512, 513, 640];
    let mut dividends: Vec<Nat> = vec![Nat::from(0u8), Nat::from(1u8), Nat::from(SMALL_MAX), Nat::from(SMALL_MAX + 1), Nat::from(u64::MAX)];
    for len in [1usize, 2, 3, 4, 5, 8, 9, 12] {
        for _ in 0..size(4, 1) {
            dividends.push(Nat::from_limbs(&rng.limbs(len)));
        }
        dividends.push(Nat::from_limbs(&vec![u64::MAX; len]));
    }
    for &k in &ks {
        // At, just below and just above the divisor.
        dividends.push(pow2(k));
        dividends.push(binop(nat::nat_sub, &pow2(k), &Nat::from(1u8)));
        dividends.push(binop(nat::nat_add, &pow2(k), &Nat::from(1u8)));
    }
    for &k in &ks {
        let divisor = pow2(k);
        for a in &dividends {
            let r = binop(nat::nat_mod, a, &divisor);
            assert_eq!(r, masked(a, k), "{a} % 2^{k}");
            let q = binop(nat::nat_div, a, &divisor);
            assert_eq!(q, shifted(a, k), "{a} / 2^{k}");
            // The two together rebuild the dividend.
            let back = binop(nat::nat_add, &binop(nat::nat_mul, &q, &divisor), &r);
            assert_eq!(&back, a, "q * 2^{k} + r for {a}");
            // `land` with 2^k - 1 is the same as the remainder, without the shortcut.
            let mask = binop(nat::nat_sub, &divisor, &Nat::from(1u8));
            assert_eq!(binop(nat::nat_land, a, &mask), r, "{a} & (2^{k} - 1)");
        }
    }
    drop(dividends);
    assert_eq!(live_objects(), start);
}

/// Divisors next to powers of two take the general path; the results must fit the same
/// identities.
#[test]
fn mod_and_div_by_neighbours_of_powers_of_two() {
    let start = live_objects();
    let mut rng = Rng(4);
    for k in [2usize, 63, 64, 65, 128, 256, 300] {
        for delta in [-1i32, 1] {
            let divisor = match delta {
                -1 => binop(nat::nat_sub, &pow2(k), &Nat::from(1u8)),
                _ => binop(nat::nat_add, &pow2(k), &Nat::from(1u8)),
            };
            for len in [1usize, 3, 6, 9] {
                let a = Nat::from_limbs(&rng.limbs(len));
                let q = binop(nat::nat_div, &a, &divisor);
                let r = binop(nat::nat_mod, &a, &divisor);
                assert!(r < divisor, "{a} % {divisor}");
                assert_eq!(binop(nat::nat_add, &binop(nat::nat_mul, &q, &divisor), &r), a);
            }
        }
    }
    assert_eq!(live_objects(), start);
}

#[test]
fn mod_and_div_by_zero_and_one() {
    let start = live_objects();
    let zero = Nat::from(0u8);
    let one = Nat::from(1u8);
    for a in [Nat::from(0u8), Nat::from(5u8), Nat::from(u64::MAX), pow2(64), Nat::from([u64::MAX; 9])] {
        // Lean's convention: x % 0 = x and x / 0 = 0.
        assert_eq!(binop(nat::nat_mod, &a, &zero), a);
        assert_eq!(binop(nat::nat_div, &a, &zero), zero);
        // 1 is 2^0.
        assert_eq!(binop(nat::nat_mod, &a, &one), zero);
        assert_eq!(binop(nat::nat_div, &a, &one), a);
    }
    assert_eq!(live_objects(), start);
}

/// A remainder that is the dividend itself is shared, so its reference count must be right:
/// both the result and the original stay usable after the other is dropped.
#[test]
fn mod_returning_its_dividend_keeps_counts_right() {
    let start = live_objects();
    for a in [Nat::from(u64::MAX), Nat::from([1u64, 2, 3, 4]), Nat::from([u64::MAX; 9])] {
        for divisor in [pow2(600), Nat::from(0u8), Nat::from([0u64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5])] {
            let r = binop(nat::nat_mod, &a, &divisor);
            assert_eq!(r, a);
            let text = a.to_string();
            drop(r);
            assert_eq!(a.to_string(), text);
            let r = binop(nat::nat_mod, &a, &divisor);
            drop(divisor);
            drop(a.clone());
            assert_eq!(r.to_string(), text);
        }
    }
    assert_eq!(live_objects(), start);
}

#[test]
fn pow_of_two_agrees_with_shift_and_repeated_multiplication() {
    let start = live_objects();
    let two = Nat::from(2u8);
    for e in [0u64, 1, 2, 62, 63, 64, 65, 127, 128, 255, 256, 512, 1000] {
        let p = binop(nat::nat_pow, &two, &Nat::from(e));
        assert_eq!(p, pow2(e as usize), "2^{e}");
        let shift = binop(nat::nat_shiftl, &Nat::from(1u8), &Nat::from(e));
        assert_eq!(p, shift);
        let mut product = Nat::from(1u8);
        for _ in 0..e {
            product = binop(nat::nat_mul, &product, &two);
        }
        assert_eq!(p, product, "2^{e} by multiplication");
        // 2^e via the general path: (2^e)^1 with base 2^e for e > 1 is not base 2.
        if e > 1 {
            assert_eq!(binop(nat::nat_pow, &pow2(e as usize), &Nat::from(1u8)), p);
        }
    }
    // A big base that is a power of two takes the general path too.
    assert_eq!(binop(nat::nat_pow, &pow2(64), &Nat::from(5u8)), pow2(320));
    assert_eq!(binop(nat::nat_pow, &Nat::from(4u8), &Nat::from(100u8)), pow2(200));
    assert_eq!(live_objects(), start);
}

/// Objects of every size up to the pooled limit and beyond, freed and allocated again in
/// interleaved orders, keep their values: a recycled block must not alias a live one.
#[test]
fn recycled_objects_keep_their_values() {
    let start = live_objects();
    let mut rng = Rng(5);
    let mut live: Vec<(Vec<u64>, Nat)> = Vec::new();
    for round in 0..size(4000, 1000) {
        let len = 1 + (rng.next() % 20) as usize;
        let mut limbs: Vec<u64> = (0..len).map(|_| rng.next()).collect();
        limbs[len - 1] |= 1 << 63;
        let n = Nat::from_limbs(&limbs);
        live.push((limbs, n));
        if round % 3 != 0 && !live.is_empty() {
            let i = (rng.next() as usize) % live.len();
            live.swap_remove(i);
        }
        if round % 500 == 0 {
            for (limbs, n) in &live {
                assert_eq!(&n.to_limbs(), limbs);
            }
        }
    }
    for (limbs, n) in &live {
        assert_eq!(&n.to_limbs(), limbs);
    }
    drop(live);
    assert_eq!(live_objects(), start);
}

/// A thread that ends returns its pooled blocks; one that starts afterwards works normally.
#[test]
fn pools_of_finished_threads() {
    for _ in 0..4 {
        std::thread::spawn(|| {
            let start = live_objects();
            let numbers: Vec<Nat> = (0..size(1000, 250) as u64).map(|i| Nat::from_limbs(&[i, i | 1, 1 + i % 7])).collect();
            let total = numbers.iter().fold(Nat::from(0u8), |acc, n| binop(nat::nat_add, &acc, n));
            drop(numbers);
            assert!(total > Nat::from(0u8));
            // Kept alive until the end of the thread, after the pool may be gone.
            thread_local! {
                static KEEP: std::cell::RefCell<Vec<Nat>> = const { std::cell::RefCell::new(Vec::new()) };
            }
            KEEP.with(|keep| keep.borrow_mut().push(total));
            assert_eq!(live_objects(), start + 1);
        })
        .join()
        .unwrap();
    }
}

/// Arithmetic that allocates and frees numbers of every pooled size and larger ones, and
/// checks the results; returns the number of objects it leaves alive (none).
fn churn(seed: u64) -> isize {
    let start = live_objects();
    let mut rng = Rng(seed);
    let mut total = Nat::from(0u8);
    for i in 0..size(300, 30) {
        // Up to 20 limbs: past the largest pooled block, so both kinds of memory are used.
        let len = 1 + (rng.next() % 20) as usize;
        let mut limbs: Vec<u64> = (0..len).map(|_| rng.next()).collect();
        limbs[len - 1] |= 1;
        let a = Nat::from_limbs(&limbs);
        let b = Nat::from(i as u64 + 1);
        let product = binop(nat::nat_mul, &a, &b);
        let (q, r) = (binop(nat::nat_div, &product, &b), binop(nat::nat_mod, &product, &b));
        assert_eq!(q.to_limbs(), limbs);
        assert_eq!(r, Nat::from(0u8));
        total = binop(nat::nat_add, &total, &q);
    }
    assert!(total > Nat::from(0u8));
    drop(total);
    live_objects() - start
}

/// Runs `churn` when dropped, which happens in the destructors of a thread's locals.
struct ChurnOnDrop(u64);

impl Drop for ChurnOnDrop {
    fn drop(&mut self) {
        assert_eq!(churn(self.0), 0);
    }
}

/// Destructors of thread locals that allocate and free numbers, registered before the
/// first allocation of the thread and after it: whichever runs before or after the pool
/// is emptied, nothing crashes and every value is right.
#[test]
fn allocation_in_thread_local_destructors() {
    thread_local! {
        static BEFORE: ChurnOnDrop = const { ChurnOnDrop(11) };
        static AFTER: ChurnOnDrop = const { ChurnOnDrop(12) };
        static KEEP: std::cell::RefCell<Vec<Nat>> = const { std::cell::RefCell::new(Vec::new()) };
    }
    for round in 0..8 {
        std::thread::spawn(move || {
            if round % 2 == 0 {
                // Registered before anything is allocated on this thread.
                BEFORE.with(|_| ());
            }
            assert_eq!(churn(round), 0);
            // Numbers of every size kept until the locals are destroyed, then freed there.
            KEEP.with(|keep| {
                for len in 1..20u64 {
                    keep.borrow_mut().push(Nat::from_limbs(&vec![len; len as usize]));
                }
            });
            if round % 2 == 1 {
                AFTER.with(|_| ());
            }
        })
        .join()
        .unwrap();
    }
    // This thread is unaffected.
    assert_eq!(churn(99), 0);
}

/// Threads that only free what they allocate in one burst, many at once, and threads that
/// end without allocating anything.
#[test]
fn many_threads_with_short_lives() {
    let handles: Vec<_> = (0..16u64)
        .map(|i| {
            std::thread::spawn(move || {
                if i % 4 == 0 {
                    return 0;
                }
                churn(i) + churn(i + 100)
            })
        })
        .collect();
    for handle in handles {
        assert_eq!(handle.join().unwrap(), 0);
    }
    // A thread whose only objects are larger than the pooled blocks.
    std::thread::spawn(|| {
        let start = live_objects();
        let big: Vec<Nat> = (0..50u64).map(|i| Nat::from_limbs(&vec![i | 1; 40])).collect();
        let sum = big.iter().fold(Nat::from(0u8), |acc, n| binop(nat::nat_add, &acc, n));
        drop(big);
        drop(sum);
        assert_eq!(live_objects(), start);
    })
    .join()
    .unwrap();
}

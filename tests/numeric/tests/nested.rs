//! The library types inside `Option`, `Array`, `List`, pairs and `Except`, and as fields of a
//! structure of the block, in arguments and results, without leaks.

mod common;

use common::*;
use inlean_numeric_tests::lean::*;

#[test]
fn options() {
    assert_eq!(num_nat_pred(BigUint::default()), None);
    assert_eq!(num_nat_pred(pow2(64)), Some(BigUint::from(u64::MAX)));
    assert_eq!(num_nat_pred(&pow2(200)), Some(pow2(200) - 1u8));
    assert_eq!(num_nat_or_zero(None), BigUint::default());
    assert_eq!(num_nat_or_zero(Some(pow2(100))), pow2(100));
    assert_eq!(num_nat_or_zero(&Some(BigUint::from(7u8))), BigUint::from(7u8));
    for (a, b) in [(U256::MAX, U256::from(1u64)), (U256::MAX - U256::from(1u64), U256::from(1u64)), (U256::ZERO, U256::ZERO)] {
        let expected = a.checked_add(b);
        assert_eq!(num_bv256_checked(a, &b), expected);
    }
    no_leaks("options", || {
        num_nat_pred(pow2(200));
        num_nat_or_zero(Some(pow2(100)));
        num_bv256_checked(U256::MAX, U256::MAX);
    });
}

#[test]
fn arrays_and_lists() {
    let naturals = naturals();
    let total: BigUint = naturals.iter().sum();
    assert_eq!(num_nat_sum(&naturals), total);
    assert_eq!(num_nat_sum(naturals.as_slice()), total);
    assert_eq!(num_nat_sum(naturals.clone()), total);
    assert_eq!(num_nat_sum(&[]), BigUint::default());

    let powers: Vec<BigUint> = num_nat_powers(BigUint::from(3u8), BigUint::from(90u8));
    assert_eq!(powers.len(), 90);
    for (i, p) in powers.iter().enumerate() {
        assert_eq!(*p, BigUint::from(3u8).pow(i as u32));
    }

    let integers = integers();
    let sum: BigInt = integers.iter().sum();
    assert_eq!(num_int_sum_list(&integers), sum);
    assert_eq!(num_int_sum_list(integers.clone()), sum);
    let negated: Vec<BigInt> = num_int_negs(&integers);
    assert_eq!(negated, integers.iter().map(|i| -i).collect::<Vec<_>>());

    let nonneg: Vec<BigInt> = naturals.iter().cloned().map(BigInt::from).collect();
    assert_eq!(num_int_nonneg(&nonneg), Some(naturals.clone()));
    assert_eq!(num_int_nonneg(&integers), None);
    assert_eq!(num_int_nonneg(Vec::<BigInt>::new()), Some(vec![]));

    let words = words();
    let mut total = U256::ZERO;
    for w in &words {
        total = total.wrapping_add(*w);
    }
    assert_eq!(num_bv256_sum(&words), (total, BigUint::from(words.len())));
    no_leaks("arrays and lists", || {
        num_nat_sum(&naturals);
        num_nat_powers(BigUint::from(3u8), BigUint::from(90u8));
        num_int_sum_list(&integers);
        num_int_negs(&integers);
        num_int_nonneg(&nonneg);
        num_int_nonneg(&integers);
        num_bv256_sum(&words);
    });
}

#[test]
fn pairs() {
    for a in naturals() {
        for b in [BigUint::from(1u8), BigUint::from(10u8), pow2(64) + 1u8, pow2(100)] {
            assert_eq!(num_nat_div_mod(&a, &b), (&a / &b, &a % &b));
        }
    }
    no_leaks("pairs", || num_nat_div_mod(pow2(500), pow2(64) + 1u8));
}

#[test]
fn except() {
    let i = |v: i64| BigInt::from(v);
    assert_eq!(num_int_checked_div(i(7), i(0)), Err("division by zero".to_owned()));
    assert_eq!(num_int_checked_div(i(-7), i(2)), Ok(i(-4)));
    let big = BigInt::from(1u8) << 300u32;
    assert_eq!(num_int_checked_div(&big, i(-2)), Ok(-(BigInt::from(1u8) << 299u32)));
    assert_eq!(num_nat_checked_sub(pow2(100), BigUint::from(1u8)), Ok(pow2(100) - 1u8));
    assert_eq!(num_nat_checked_sub(BigUint::from(1u8), pow2(100)), Err(pow2(100) - 1u8));
    assert_eq!(num_nat_checked_sub(&pow2(64), &pow2(64)), Ok(BigUint::default()));
    no_leaks("except", || {
        let _ = num_int_checked_div(&big, i(0));
        let _ = num_int_checked_div(&big, i(3));
        let _ = num_nat_checked_sub(BigUint::from(1u8), pow2(100));
    });
}

/// `x mod 2^bits` of an integer, as `BitVec.ofInt` takes it.
fn wrap(x: &BigInt, bits: u32) -> BigUint {
    let m = BigInt::from(pow2(bits));
    let r = ((x % &m) + &m) % &m;
    r.magnitude().clone()
}

#[test]
fn structure_fields() {
    let seed = pow2(70) + 3u8;
    let l: Ledger = num_ledger_open("ada", &seed);
    assert_eq!(l.owner, "ada");
    assert_eq!(l.total, seed);
    assert_eq!(l.balance, -BigInt::from(seed.clone()));
    assert!(l.entries.is_empty());
    assert_eq!(l.cap, Some(&seed * &seed));
    assert_eq!(l.hash, via::<U256>(&seed));
    assert_eq!(l.wide, via::<U512>(&seed * pow2(300) % pow2(512)));
    assert_eq!(l.small, U64::from(3u64));
    assert_eq!(l.mid, via::<U128>(&seed * pow2(64) % pow2(128)));
    assert_eq!(num_ledger_open("z", BigUint::default()).cap, None);

    let amounts = [BigInt::from(5), BigInt::from(-1) << 100u32, BigInt::from(i32::MIN), BigInt::from(1u8) << 600u32];
    let mut l = l;
    for (k, amount) in amounts.iter().enumerate() {
        let before = l.clone();
        l = if k % 2 == 0 { num_ledger_post(&l, amount) } else { num_ledger_post(l, amount.clone()) };
        assert_eq!(l.owner, "ada");
        assert_eq!(l.total, &before.total + amount.magnitude());
        assert_eq!(l.balance, &before.balance + amount);
        assert_eq!(l.entries.len(), k + 1);
        assert_eq!(l.entries.last(), Some(amount));
        assert_eq!(l.cap, before.cap);
        let hash = before.hash.wrapping_mul(U256::from(31u64)).wrapping_add(via::<U256>(wrap(amount, 256)));
        assert_eq!(l.hash, hash);
        assert_eq!(l.wide, before.wide.wrapping_add(via::<U512>(wrap(amount, 512))));
        assert_eq!(l.small, before.small.wrapping_add(via::<U64>(wrap(amount, 64))));
        assert_eq!(l.mid, before.mid.wrapping_sub(via::<U128>(wrap(amount, 128))));
    }
    assert_eq!(l.entries, amounts);

    // A structure built in Rust.
    let built = Ledger {
        owner: "é".into(),
        total: pow2(64),
        balance: BigInt::from(i32::MIN),
        entries: vec![BigInt::from(-1), BigInt::from(1u8) << 200u32],
        cap: Some(pow2(500)),
        hash: U256::MAX,
        wide: U512::MAX,
        small: U64::MAX,
        mid: U128::ZERO,
    };
    let after = num_ledger_post(&built, BigInt::from(1));
    assert_eq!(after.total, pow2(64) + 1u8);
    assert_eq!(after.balance, BigInt::from(i32::MIN as i64 + 1));
    assert_eq!(after.entries.len(), 3);
    assert_eq!(after.cap, Some(pow2(500)));
    assert_eq!(after.hash, U256::MAX.wrapping_mul(U256::from(31u64)).wrapping_add(U256::from(1u64)));
    assert_eq!(after.wide, U512::ZERO);
    assert_eq!(after.small, U64::ZERO);
    assert_eq!(after.mid, U128::MAX);
    no_leaks("ledger", || {
        num_ledger_post(&built, BigInt::from(1));
        num_ledger_open("x", pow2(70));
    });
}

#[test]
fn structure_derives_clone_debug_partial_eq() {
    fn assert_derives<T: Clone + std::fmt::Debug + PartialEq>() {}
    assert_derives::<Ledger>();
    let l = num_ledger_open("x", BigUint::from(1u8));
    assert_eq!(l.clone(), l);
    assert!(format!("{l:?}").contains("Ledger"));
}

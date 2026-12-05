//! Collections of `Nat` and `Int` (`lean/numbers.lean`), passed between threads and used from
//! several at once, and the rule a number follows when it comes out of Lean: one Lean holds the
//! only reference to is taken, one Lean still holds is copied, and one the caller lends is
//! copied on the way in, so the caller's number is never touched.

use inlean::{Int, Nat};
use inlean_collections::numbers::*;
use std::collections::HashMap;
use std::sync::Arc;

fn big(k: u64) -> Nat {
    Nat::from_limbs(&[k, k + 1, 7])
}

#[test]
fn collections_of_numbers() {
    let powers = num_powers(6);
    let expected: Vec<Nat> = (0..6u32).map(|i| pow2(31 * i)).collect();
    assert_eq!(powers, expected);
    // 1 + 2^31 + 2^62 + 2^93 + 2^124 + 2^155: three limbs.
    assert_eq!(num_total(&powers), Nat::from_limbs(&[1 + (1 << 31) + (1 << 62), (1 << 29) | (1 << 60), 1 << 27]));
    let mut m: HashMap<Nat, Int> = HashMap::new();
    m.insert(big(1), Int::from(-(1i128 << 100)));
    m.insert(Nat::from(1u64 << 63), Int::from(5i8));
    let m = num_negate(m, &big(1));
    let m = num_negate(m, Nat::from(u64::MAX));
    assert_eq!(m[&big(1)], Int::from(1i128 << 100));
    assert_eq!(m[&Nat::from(u64::MAX)], Int::from(0i8));
    assert_eq!(num_lookup(&m, Nat::from(1u64 << 63)), Some(Int::from(5i8)));
    assert_eq!(num_lookup(&m, big(2)), None);
    let stock: Arc<HashMap<String, Nat>> = Arc::new([("tea".to_owned(), big(3))].into_iter().collect());
    assert_eq!(num_stock(&stock, "tea"), big(3));
    let restocked = num_restock(stock.clone(), "tea", Nat::from(1u8));
    assert_eq!(restocked["tea"], Nat::from_limbs(&[4, 4, 7]));
    assert_eq!(stock["tea"], big(3), "the caller's `Arc` kept its map");
    let orders = vec![Order { item: "a".into(), quantity: big(0) }, Order { item: "b".into(), quantity: Nat::from(2u8) }];
    assert_eq!(num_quantities(&orders), Nat::from_limbs(&[2, 1, 7]));
    let more = num_add_order(orders, "c", Nat::from(1u64 << 63));
    assert_eq!(more[2], Order { item: "c".into(), quantity: Nat::from(1u64 << 63) });
}

fn pow2(bits: u32) -> Nat {
    let mut limbs = vec![0u64; bits as usize / 64 + 1];
    limbs[bits as usize / 64] = 1 << (bits % 64);
    Nat::from_limbs(&limbs)
}

/// Collections of numbers made on one thread, sent to others, and used from several at once.
#[test]
fn collections_of_numbers_across_threads() {
    let powers = num_powers(20);
    let total = num_total(&powers);
    let mut m: HashMap<Nat, Int> = HashMap::new();
    for k in 0..50u64 {
        m.insert(big(k), Int::from(-(k as i128) << 70));
    }
    let shared = Arc::new((powers, m));
    std::thread::scope(|scope| {
        for t in 0..8u64 {
            let (shared, total) = (shared.clone(), &total);
            scope.spawn(move || {
                for k in 0..50u64 {
                    assert_eq!(num_total(&shared.0), *total);
                    assert_eq!(num_lookup(&shared.1, big(k)), Some(Int::from(-(k as i128) << 70)));
                    let negated = num_negate(&shared.1, big((k + t) % 50));
                    assert_eq!(negated[&big((k + t) % 50)], Int::from((((k + t) % 50) as i128) << 70));
                }
            });
        }
    });
    // Moved to another thread and consumed there.
    let shared = Arc::try_unwrap(shared).unwrap();
    let back = std::thread::spawn(move || (num_total(shared.0), num_negate(shared.1, big(0)))).join().unwrap();
    assert_eq!(back.0, total);
    assert_eq!(back.1.len(), 50);
}

/// `(n, n)`: Lean holds the number twice, so one of the two is a copy. An identity returns
/// the object it was given. A number passed by reference is copied on the way in.
#[test]
fn the_copy_rule() {
    let n = big(9);
    let (a, b) = num_twice(n.clone());
    assert_eq!((&a, &b), (&n, &n));
    assert_ne!(a.as_raw(), b.as_raw(), "two objects");
    let raw = n.as_raw();
    let same = num_same(n);
    assert_eq!(same.as_raw(), raw, "taken, not copied");
    let kept = big(10);
    let raw = kept.as_raw();
    let got = num_same(&kept);
    assert_eq!(got, kept);
    assert_ne!(got.as_raw(), raw);
    assert_eq!((kept.as_raw(), kept.to_limbs()), (raw, vec![10, 11, 7]), "the caller's number is untouched");
    // The same for `Int`.
    let i = Int::from(-(1i128 << 100));
    let (a, b) = num_twice_int(i.clone());
    assert_eq!((&a, &b), (&i, &i));
    assert_ne!(a.as_raw(), b.as_raw());
    let raw = i.as_raw();
    assert_eq!(num_same_int(i).as_raw(), raw);
    // Small numbers are the pointer bits, and the same either way.
    let (a, b) = num_twice(Nat::from(5u8));
    assert_eq!(a.as_raw(), b.as_raw());
    // A number that came out of Lean goes to another thread.
    let (a, b) = num_twice(big(11));
    let back = std::thread::spawn(move || (a.to_string(), b)).join().unwrap();
    assert_eq!(back.0.parse::<Nat>().unwrap(), back.1);
}

//! A foreign type whose Rust value holds a `Nat`: `BigCounter`, returned by a Rust function
//! and kept by Lean as a constant (`BigCounter.zero`), which every thread reads. Before `Nat`
//! was `Send` and `Sync` such a value could not be returned by a trusted function.

use inlean::Nat;
use inlean_foreign::lean::*;
use inlean_foreign::BigCounter;

fn assert_send_sync<T: Send + Sync>() {}

#[test]
fn a_counter_over_nat() {
    assert_send_sync::<BigCounter>();
    let k = Nat::from_limbs(&[u64::MAX, 1]);
    // 1000 * (2^65 - 1), past any machine word.
    let c = big_counter_count(&k, Nat::from(1000u16));
    let expected: Nat = "36893488147419103231000".parse::<Nat>().unwrap();
    assert_eq!(big_counter_value(&c), expected);
    let c = big_counter_add(c, Nat::from(1u8));
    assert_eq!(c.0, "36893488147419103231001".parse::<Nat>().unwrap());
    assert_eq!(big_counter_zero_value(Nat::from(5u8)), Nat::from(5u8));
    // `BigCounter.add_value`, on the Rust values.
    let d = BigCounter(Nat::from(u64::MAX));
    assert_eq!(big_counter_value(big_counter_add(d.clone(), Nat::from(1u8))), Nat::from_limbs(&[0, 1]));
}

/// Two threads use counters and the constant at once; a counter made on one is used on the other.
#[test]
fn counters_used_from_two_threads() {
    let made = big_counter_count(Nat::from(u64::MAX), Nat::from(3u8));
    std::thread::scope(|scope| {
        for t in 0..2u64 {
            let made = &made;
            scope.spawn(move || {
                for i in 0..200u64 {
                    assert_eq!(big_counter_zero_value(Nat::from(i + t)), Nat::from(i + t));
                    let c = big_counter_add(made, Nat::from_limbs(&[i, t]));
                    assert_eq!(big_counter_value(c), Nat::from(3 * u64::MAX as u128 + i as u128 + ((t as u128) << 64)));
                }
            });
        }
    });
    let sent = std::thread::spawn(move || big_counter_add(made, Nat::from(3u8))).join().unwrap();
    assert_eq!(sent.0, Nat::from_limbs(&[0, 3]));
}

//! A constant that holds a Rust value: Lean computes a closed term once and keeps it for every
//! thread, which is why a Rust type returned by a bound declaration must be `Sync`. Many
//! threads read it at once, and each gets the same value.

use inlean::Nat;
use inlean_foreign::threads::*;
use inlean_foreign::Counter;
use std::sync::Barrier;

#[test]
fn threads_read_a_kept_constant_at_once() {
    const THREADS: usize = 8;
    let barrier = Barrier::new(THREADS);
    std::thread::scope(|scope| {
        for t in 0..THREADS {
            let barrier = &barrier;
            scope.spawn(move || {
                barrier.wait();
                for k in 0..200u64 {
                    match (t + k as usize) % 3 {
                        0 => assert_eq!(shared_ten(0), Counter::new(10)),
                        1 => assert_eq!(shared_ten_value(Nat::from(k as u128)), Nat::from(10 + k as u128)),
                        _ => assert_eq!(shared_ten_plus(Nat::from(k as u128 % 5)), Counter::new(10 + k % 5)),
                    }
                }
            });
        }
    });
    assert_eq!(shared_ten(0), Counter::new(10));
}

/// Every thread that reads the constant leaves no Lean object behind after its first call.
#[test]
fn reading_the_constant_leaves_nothing() {
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                shared_ten(0);
                let live = inlean::__rt::live_objects();
                for k in 0..10u8 {
                    shared_ten(0);
                    shared_ten_value(Nat::from(k));
                    shared_ten_plus(Nat::from(k));
                }
                assert_eq!(inlean::__rt::live_objects(), live);
            });
        }
    });
}

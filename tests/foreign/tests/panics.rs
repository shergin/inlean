//! A trusted function that panics: the panic reaches the caller of the export as a Rust panic,
//! and later calls work. `Counter` agrees with its model below 2^64 and panics at 2^64, where
//! the model, over `Nat`, has a value it cannot hold; `Shape` panics the same way for sizes it
//! cannot hold. A panic is allowed where a trusted function cannot compute what the model
//! says; a different value is not.

use inlean::Nat;
use inlean_foreign::lean::*;
use inlean_foreign::{Counter, Shape, OVERFLOW};
use std::panic::{catch_unwind, AssertUnwindSafe};

/// The message of the panic of `f`, which must panic.
fn panic_message<T>(f: impl FnOnce() -> T) -> String {
    let payload = match catch_unwind(AssertUnwindSafe(f)) {
        Ok(_) => panic!("no panic"),
        Err(payload) => payload,
    };
    payload
        .downcast_ref::<String>()
        .cloned()
        .or_else(|| payload.downcast_ref::<&str>().map(|s| s.to_string()))
        .unwrap_or_default()
}

#[test]
fn a_panic_in_a_trusted_function_reaches_the_caller() {
    let max = u64::MAX;
    assert_eq!(counter_incr(Counter::new(max - 1)), Counter::new(max), "the last value below 2^64");
    assert!(panic_message(|| counter_incr(Counter::new(max))).contains(OVERFLOW));
    // In the middle of a fold, after nine calls that returned.
    assert!(panic_message(|| counter_bump(Counter::new(max - 9), Nat::from(10u8))).contains(OVERFLOW));
    // In the middle of `Array.map`.
    assert!(panic_message(|| counter_incr_all(vec![Counter::new(1), Counter::new(max), Counter::new(2)])).contains(OVERFLOW));
    // A lent argument of the Rust function, past 2^64.
    let big: Nat = "18446744073709551616".parse().unwrap();
    assert!(panic_message(|| counter_add(Counter::new(0), &big)).contains(OVERFLOW));
    // A constructor of an inductive type.
    assert!(panic_message(|| shape_circle(&big)).contains("below 2^64"));
    // Later calls work.
    assert_eq!(counter_incr(Counter::new(1)), Counter::new(2));
    assert_eq!(counter_bump(Counter::new(0), Nat::from(3u8)), Counter::new(3));
    assert_eq!(counter_incr_all(vec![Counter::new(1)]), vec![Counter::new(2)]);
    assert_eq!(shape_circle(Nat::from(2u8)), Shape::Circle(2));
}

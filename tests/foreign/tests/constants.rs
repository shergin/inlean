//! Bound declarations with no parameters. Lean takes the value of such a declaration for a
//! constant: the Rust function runs once, the value is kept for every thread, and Lean's code
//! stores it in several places and lends it without counting references to it. Every call
//! after the first leaves no Lean object behind. A declaration that returns a scalar is a
//! plain call.

use inlean::Nat;
use inlean_foreign::constants::*;
use inlean_foreign::{counts, since, Counter, ORIGIN_CALLS};
use std::sync::atomic::Ordering;

/// Runs `f` twice and checks that the second run leaves the number of live objects where it
/// was (the first may make the constant), and that every counted value the second run made
/// was dropped.
fn balanced(what: &str, f: impl Fn()) {
    f();
    let start = counts();
    let live = inlean::__rt::live_objects();
    f();
    assert_eq!(inlean::__rt::live_objects() - live, 0, "{what}: Lean objects left");
    let c = since(start);
    assert_eq!(c.creates, c.drops, "{what}: values made and dropped differ: {c:?}");
}

/// `#[c, Counter.origin, Counter.origin]` stores the one value of `Counter.origin` twice.
#[test]
fn the_constant_stored_twice() {
    balanced("stored twice", || {
        let got = constants_with_origins(Counter::new(5));
        assert_eq!(got, vec![Counter::new(5), Counter::new(100), Counter::new(100)]);
    });
}

/// `cs[0]!` lends the default, `Counter.origin`, to `Array.get!Internal`.
#[test]
fn the_constant_lent_as_a_default() {
    balanced("cs[0]!", || {
        assert_eq!(constants_first_or_origin(vec![Counter::new(7)]), Counter::new(7));
    });
}

/// A fold over nothing gives the constant it starts from straight to `Counter.value`, which
/// only borrows it.
#[test]
fn the_constant_at_the_start_of_an_empty_fold() {
    balanced("fold", || {
        assert_eq!(constants_total_or_origin(Vec::<Counter>::new()), Nat::from(100u8));
        assert_eq!(constants_total_or_origin(vec![Counter::new(1), Counter::new(300)]), Nat::from(300u16));
    });
}

/// The Rust function runs once, however many exports read the constant and on however many
/// threads. The other tests of this file read the same constant, so the count stays 1.
#[test]
fn the_rust_function_runs_once() {
    std::thread::scope(|scope| {
        for t in 0..8u64 {
            scope.spawn(move || {
                for k in 0..50u64 {
                    match (t + k) % 5 {
                        0 => assert_eq!(constants_origin(0), Counter::new(100)),
                        1 => assert_eq!(constants_origin_value(Nat::from(k as u128)), Nat::from(100 + k as u128)),
                        2 => assert_eq!(constants_first_or_origin(vec![Counter::new(k)]), Counter::new(k)),
                        3 => assert_eq!(constants_total_or_origin(Vec::<Counter>::new()), Nat::from(100u8)),
                        _ => assert_eq!(constants_with_origins(Counter::new(k)).len(), 3),
                    }
                }
            });
        }
    });
    assert_eq!(constants_origin(0), Counter::new(100));
    assert_eq!(ORIGIN_CALLS.load(Ordering::SeqCst), 1);
}

/// A declaration with no parameters that returns a scalar gives the right value on every call.
#[test]
fn a_scalar_constant() {
    for x in [0u64, 1, 999, 1000, 1001, u64::MAX] {
        assert_eq!(constants_below_limit(x), x < 1000, "{x}");
        assert_eq!(constants_limit_plus(x), x.wrapping_add(1000), "{x}");
    }
}

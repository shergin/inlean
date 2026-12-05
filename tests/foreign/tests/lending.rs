//! A held value that the caller passes by reference is lent to the call: the Lean value stands
//! for the caller's own value, a Rust function bound to a lent parameter is given the caller's
//! value itself, and a clone is made only where Lean needs a value of its own: for a Rust
//! function that takes the value owned, and when the value comes back out, alone or inside
//! what is returned. The caller's value is never changed.

use inlean::Nat;
use inlean_foreign::lean::*;
use inlean_foreign::{counts, since, Counter, Counts, Url};
use std::rc::Rc;
use std::sync::Arc;

/// Runs `f` twice and checks that the second run leaves the number of live objects where it
/// was, and that every counted value it made was dropped.
fn scenario(what: &str, f: impl Fn()) {
    f();
    let start = counts();
    let live = inlean::__rt::live_objects();
    f();
    assert_eq!(inlean::__rt::live_objects(), live, "{what}: Lean objects left");
    let c = since(start);
    assert_eq!(c.creates, c.drops, "{what}: values made and dropped differ: {c:?}");
}

fn counting<T>(f: impl FnOnce() -> T) -> (T, Counts) {
    let start = counts();
    let out = f();
    (out, since(start))
}

fn address<T>(value: &T) -> u64 {
    std::ptr::from_ref(value) as usize as u64
}

fn n(value: u64) -> Nat {
    Nat::from(value as u128)
}

/// A Rust function bound to a lent parameter is given the caller's own value, whichever kind
/// of reference the caller passes.
#[test]
fn a_bound_function_sees_the_callers_value() {
    scenario("addresses", || {
        let c = Counter::new(7);
        let (got, counts) = counting(|| counter_address(&c));
        assert_eq!(got, address(&c));
        assert_eq!(counts, Counts::default());
        let boxed = Box::new(Counter::new(7));
        assert_eq!(counter_address(&boxed), address(&*boxed));
        let rc = Rc::new(Counter::new(7));
        assert_eq!(counter_address(&rc), address(&*rc));
        let arc = Arc::new(Counter::new(7));
        assert_eq!(counter_address(&arc), address(&*arc));
        // The same value lent twice to one call.
        let (got, counts) = counting(|| counter_addresses(&c, &c));
        assert_eq!(got, (address(&c), address(&c)));
        assert_eq!(counts, Counts::default());
        assert!(counter_same(&c, &c));
        // An opaque type.
        let u = Url::new("https://lent.example/");
        let (got, counts) = counting(|| url_address(&u));
        assert_eq!(got, address(&u));
        assert_eq!(counts, Counts::default());
        let boxed = Box::new(Url::new("https://boxed.example/"));
        assert_eq!(url_address(&boxed), address(&*boxed));
        assert_eq!(url_host(&boxed), "boxed.example");
        // Given by value, the value moves into a Lean object: not the caller's place.
        let moved = Counter::new(1);
        let before = address(&moved);
        assert_ne!(counter_address(moved), before);
    });
}

/// Read only: nothing is cloned, whatever the reference.
#[test]
fn reading_a_lent_value_clones_nothing() {
    scenario("read only", || {
        let c = Counter::new(41);
        let (v, counts) = counting(|| {
            assert_eq!(counter_value(&c), n(41));
            assert_eq!(counter_value(&Box::new(Counter::new(41))), n(41));
            assert_eq!(counter_value(&Rc::new(Counter::new(41))), n(41));
            assert_eq!(counter_value(&Arc::new(Counter::new(41))), n(41));
            counter_value_times(&c, n(100))
        });
        assert_eq!(v, n(4100), "a recursive function over the lent value");
        // The three made by `new` and dropped: no clone.
        assert_eq!(counts, Counts { creates: 3, clones: 0, drops: 3 });
        // Lean drops it without using it.
        let (k, counts) = counting(|| counter_ignored(&c, 1));
        assert_eq!(k, 2);
        assert_eq!(counts, Counts::default());
        assert_eq!(c, Counter::new(41));
    });
}

/// A Rust function that takes the value owned gets a clone; the caller's value is untouched.
#[test]
fn an_owning_function_gets_a_clone() {
    scenario("owned", || {
        let c = Counter::new(5);
        let (got, counts) = counting(|| counter_incr(&c));
        assert_eq!(got, Counter::new(6));
        assert_eq!(counts, Counts { creates: 1, clones: 1, drops: 0 });
        let (got, counts) = counting(|| counter_incr(&Arc::new(Counter::new(5))));
        assert_eq!(got, Counter::new(6));
        assert_eq!(counts, Counts { creates: 2, clones: 1, drops: 1 });
        // `(c.incr, c.value)`: one clone, for `Counter::incr`.
        let ((x, v), counts) = counting(|| counter_pair(&c));
        assert_eq!((x, v), (Counter::new(6), n(5)));
        assert_eq!(counts.clones, 1);
        assert_eq!(c, Counter::new(5));
    });
}

/// A lent value that comes back out is cloned on the way out, once for each time it is in
/// what is returned: in an `Option`, an `Array`, a pair and a structure of the block.
#[test]
fn a_lent_value_returned_is_cloned_on_the_way_out() {
    scenario("returned", || {
        let c = Counter::new(9);
        let (got, counts) = counting(|| counter_some(&c));
        assert_eq!(got, Some(Counter::new(9)));
        assert_eq!(counts, Counts { creates: 1, clones: 1, drops: 0 });
        let (got, counts) = counting(|| counter_in_array(&c));
        assert_eq!(got, vec![Counter::new(9)]);
        assert_eq!(counts, Counts { creates: 1, clones: 1, drops: 0 });
        let (got, counts) = counting(|| counter_twice(&c));
        assert_eq!(got, (Counter::new(9), Counter::new(9)));
        assert_eq!(counts, Counts { creates: 2, clones: 2, drops: 0 });
        let (got, counts) = counting(|| tally_of(&c));
        assert_eq!(got, Tally { label: "lent".to_owned(), counter: Counter::new(9) });
        assert_eq!(counts, Counts { creates: 1, clones: 1, drops: 0 });
        // The result is a value of its own.
        let got = counter_some(&c).unwrap();
        assert_ne!(address(&got), address(&c));
        assert_eq!(c, Counter::new(9));
    });
}

/// Threads lend their own values at once; each call sees its caller's value.
#[test]
fn threads_lend_their_own_values_at_once() {
    std::thread::scope(|scope| {
        for t in 0..8u64 {
            scope.spawn(move || {
                let c = Counter::new(t);
                let u = Url::new(&format!("https://{t}.example/"));
                let start = counts();
                let live = inlean::__rt::live_objects();
                for k in 0..500u64 {
                    assert_eq!(counter_address(&c), address(&c));
                    assert_eq!(counter_value(&c), n(t));
                    assert_eq!(url_address(&u), address(&u));
                    assert_eq!(url_host(&u), format!("{t}.example"));
                    assert_eq!(counter_value_times(&c, n(k % 5)), n(t * (k % 5)));
                }
                assert_eq!(since(start), Counts::default(), "nothing cloned on thread {t}");
                assert_eq!(inlean::__rt::live_objects(), live);
            });
        }
    });
}

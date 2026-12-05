//! An opaque value the caller passes by reference is lent to the call: nothing is cloned when
//! the call starts, and a clone is made only when the value comes back out, once for each
//! place it has in what is returned. The caller's value is never changed, and every Lean object
//! the call made is gone when it returns.

use inlean::Nat;
use inlean_opaque::lean::*;
use inlean_opaque::{counts, since, Counts, Url};
use std::borrow::Cow;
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

fn long(c: char) -> Url {
    Url::new(&c.to_string().repeat(40))
}

/// Lean drops a lent value without using it, or only recurses past it: nothing is cloned,
/// whichever reference the caller holds.
#[test]
fn a_lent_value_lean_does_not_return_is_never_cloned() {
    scenario("dropped", || {
        let u = long('u');
        let boxed = Box::new(long('b'));
        let rc = Rc::new(long('r'));
        let arc = Arc::new(long('a'));
        let (got, c) = counting(|| {
            [
                url_discard(&u, 1u8),
                url_discard(&boxed, 2u8),
                url_discard(&rc, 3u8),
                url_discard(&arc, 4u8),
                url_count_down(&u, Nat::from(1000u16)),
            ]
        });
        assert_eq!(got, [2u16, 3, 4, 5, 1000].map(Nat::from));
        assert_eq!(c, Counts::default());
        assert_eq!((Rc::strong_count(&rc), Arc::strong_count(&arc)), (1, 1));
        // A borrowed `Cow` is not lent: it is cloned on the way in, as before.
        let (_, c) = counting(|| url_discard(Cow::Borrowed(&u), 1u8));
        assert_eq!(c, Counts { creates: 1, clones: 1, drops: 1 });
        assert_eq!(u.0, "u".repeat(40));
    });
}

/// The same value lent twice to one call: only what comes back out is cloned.
#[test]
fn the_same_value_lent_twice() {
    scenario("twice", || {
        let u = long('t');
        let (got, c) = counting(|| url_pick(&u, &u, false));
        assert_eq!(got, u);
        assert_eq!(c, Counts { creates: 1, clones: 1, drops: 0 });
    });
}

/// A lent value kept in what is returned is cloned on the way out, once for each place: an
/// `Option`, an `Array`, a pair, a structure and an inductive type of the block.
#[test]
fn a_lent_value_kept_in_the_result() {
    scenario("kept", || {
        let u = long('k');
        let p = u.0.as_ptr();
        let (got, c) = counting(|| url_some(&u));
        assert_eq!(got.as_ref(), Some(&u));
        assert_eq!(c, Counts { creates: 1, clones: 1, drops: 0 });
        let (got, c) = counting(|| url_in_array(&u));
        assert_eq!(got.len(), 2);
        assert_eq!(c, Counts { creates: 2, clones: 2, drops: 0 });
        let ((x, y), c) = counting(|| url_twice(&u));
        assert_eq!((&x, &y), (&u, &u));
        assert_eq!(c, Counts { creates: 2, clones: 2, drops: 0 });
        assert!(x.0.as_ptr() != p && y.0.as_ptr() != p, "both are clones");
        let (route, c) = counting(|| route_make(&u, 3));
        assert_eq!((&route.url, route.weight), (&u, 3));
        assert_eq!(c, Counts { creates: 1, clones: 1, drops: 0 });
        let (link, c) = counting(|| link_both(&u));
        assert_eq!(c, Counts { creates: 2, clones: 2, drops: 0 });
        drop(link);
        let (got, c) = counting(|| urls_or(None, &u));
        assert_eq!(got, u);
        assert_eq!(c, Counts { creates: 1, clones: 1, drops: 0 });
        assert_eq!((u.0.as_ptr(), u.0.as_str()), (p, "k".repeat(40).as_str()));
    });
}

/// Threads lend their own values at once.
#[test]
fn threads_lend_at_once() {
    std::thread::scope(|scope| {
        for t in 0..8 {
            scope.spawn(move || {
                let u = Url::new(&format!("thread {t}"));
                let live = inlean::__rt::live_objects();
                let start = counts();
                for k in 0..300u16 {
                    assert_eq!(url_count_down(&u, Nat::from(k)), Nat::from(k));
                    assert_eq!(url_keep(&u), u);
                }
                let c = since(start);
                assert_eq!(c, Counts { creates: 300, clones: 300, drops: 300 }, "one clone per `url_keep`");
                assert_eq!(inlean::__rt::live_objects(), live);
            });
        }
    });
}

//! Collections held in Rust's `Arc` (`instantiate ... as Arc`, in `lean/arc.lean`). A change is
//! made in place when the `Arc` is the only one and on a copy when the caller kept a clone; a
//! function that returns its argument returns the same `Arc`; a collection read out of another
//! is the same allocation; and the order of listings is the Rust map's.

use inlean_collections::arc::*;
use inlean_collections::{counts, since, Counts, Url};
use std::collections::{HashMap, HashSet, VecDeque};
use std::sync::Arc;

/// Runs `f` twice and checks that the second run leaves the number of live Lean objects where
/// it was.
fn balanced(what: &str, f: impl Fn()) {
    f();
    let live = inlean::__rt::live_objects();
    f();
    assert_eq!(inlean::__rt::live_objects(), live, "{what}: Lean objects left");
}

fn prices() -> Arc<HashMap<String, u64>> {
    Arc::new((0..50).map(|i| (format!("k{i}"), i)).collect())
}

#[test]
fn a_unique_arc_is_changed_in_place() {
    balanced("in place", || {
        let m = prices();
        let at = Arc::as_ptr(&m);
        let m = arc_restock(m, "new", 7);
        assert_eq!((Arc::as_ptr(&m), Arc::strong_count(&m), m["new"]), (at, 1, 7));
        let mut v = Vec::with_capacity(8);
        v.extend([1u64, 2]);
        let v = Arc::new(v);
        let (at, buffer) = (Arc::as_ptr(&v), v.as_ptr());
        let v = arc_push(v, 3);
        assert_eq!((Arc::as_ptr(&v), v.as_ptr(), &*v), (at, buffer, &vec![1, 2, 3]));
    });
}

#[test]
fn a_kept_arc_is_copied_and_the_callers_is_unchanged() {
    balanced("copy", || {
        let kept = prices();
        let changed = arc_restock(kept.clone(), "k1", 100);
        assert!(!Arc::ptr_eq(&kept, &changed));
        assert_eq!((kept["k1"], changed["k1"]), (1, 100));
        assert_eq!((Arc::strong_count(&kept), Arc::strong_count(&changed)), (1, 1));
        // By reference: the same.
        let changed = arc_restock(&kept, "k2", 200);
        assert_eq!((kept["k2"], changed["k2"]), (2, 200));
        // Kept and changed inside Lean: the kept one is the caller's, the changed one a copy.
        let (same, changed) = arc_kept_and_changed(kept.clone(), "k3");
        assert!(Arc::ptr_eq(&same, &kept));
        assert!(!Arc::ptr_eq(&changed, &kept));
        assert_eq!((kept["k3"], changed["k3"]), (3, 0));
        // The copy lists as the caller's map would after the same change.
        let mut expected = (*kept).clone();
        expected.insert("k3".to_owned(), 0);
        assert!(changed.iter().eq(expected.iter()));
    });
}

#[test]
fn a_function_that_returns_its_argument_returns_the_same_arc() {
    balanced("same", || {
        let m = prices();
        assert!(Arc::ptr_eq(&arc_same(m.clone()), &m));
        assert!(Arc::ptr_eq(&arc_same(&m), &m));
        let v = Arc::new(vec![1u64, 2]);
        assert!(Arc::ptr_eq(&arc_same_vec(v.clone()), &v));
        assert!(Arc::ptr_eq(&arc_same_vec(&v), &v));
        assert_eq!(Arc::strong_count(&v), 1);
    });
}

/// A collection held in an `Arc` inside a plain collection is read out by pointer, and one
/// changed inside the outer collection is a copy.
#[test]
fn an_element_is_read_by_pointer() {
    balanced("rows", || {
        let rows: Vec<Arc<Vec<u64>>> = vec![Arc::new(vec![1, 2, 3]), Arc::new(vec![4])];
        let first = arc_row(&rows, 0);
        assert!(Arc::ptr_eq(&first, &rows[0]));
        assert!(Arc::ptr_eq(&arc_row(rows.clone(), 1), &rows[1]));
        assert_eq!(*arc_row(&rows, 9), Vec::<u64>::new());
        let grown = arc_grow(rows.clone(), 9);
        assert_eq!(*grown[2], [1, 2, 3, 9]);
        assert_eq!(*rows[0], [1, 2, 3]);
        assert!(Arc::ptr_eq(&grown[0], &rows[0]) && Arc::ptr_eq(&grown[1], &rows[1]));
    });
}

/// A map whose values are held in `Arc`s (`Vec UInt64` is `as Arc` in the block).
#[test]
fn a_map_of_arcs() {
    balanced("tags", || {
        let m: HashMap<String, Arc<Vec<u64>>> = HashMap::new();
        let m = arc_tag(m, "a", 1);
        let m = arc_tag(m, "a", 2);
        let m = arc_tag(m, "b", 3);
        assert_eq!((&*m["a"], &*m["b"]), (&vec![1, 2], &vec![3]));
        let got = arc_tagged(&m, "a");
        assert!(Arc::ptr_eq(&got, &m["a"]), "read out by pointer");
        let before = m["a"].clone();
        let m2 = arc_tag(&m, "a", 9);
        assert_eq!((&*m["a"], &*m2["a"]), (&vec![1, 2], &vec![1, 2, 9]));
        assert!(Arc::ptr_eq(&m["a"], &before));
    });
}

#[test]
fn a_structure_with_a_field_in_an_arc() {
    balanced("ledger", || {
        let ledger = Ledger { name: "l".to_owned(), prices: prices() };
        let at = Arc::as_ptr(&ledger.prices);
        let ledger = arc_ledger_add(ledger, "x", 5);
        assert_eq!(Arc::as_ptr(&ledger.prices), at, "changed in place");
        assert_eq!(arc_ledger_price(&ledger, "x"), 5);
        let kept = ledger.prices.clone();
        let other = arc_ledger_add(&ledger, "y", 6);
        assert!(!Arc::ptr_eq(&other.prices, &kept));
        assert_eq!((kept.get("y"), other.prices.get("y")), (None, Some(&6)));
    });
}

/// `HashSet UInt64` is instantiated twice, `as Arc` and as `HashSet (UInt64)` without it; both
/// spellings are the one type held in an `Arc`. `VecDeque Bool` is held in an `Arc` by a mark
/// written by hand.
#[test]
fn two_spellings_and_a_hand_written_mark() {
    balanced("spellings", || {
        let s: Arc<HashSet<u64>> = Arc::new([1, 2].into_iter().collect());
        let t: Arc<HashSet<u64>> = s.clone();
        let (s2, t2) = arc_both_spellings(s.clone(), t, 3);
        assert_eq!((s2.len(), t2.len(), s.len()), (3, 2, 2));
        let d: Arc<VecDeque<bool>> = Arc::new(VecDeque::from([true]));
        let at = Arc::as_ptr(&d);
        let d = arc_bools(d, false);
        assert_eq!((Arc::as_ptr(&d), &*d), (at, &VecDeque::from([true, false])));
    });
}

#[test]
fn listings_are_in_the_order_of_the_rust_map() {
    balanced("listing", || {
        let m = prices();
        let listed: Vec<(String, u64)> = m.iter().map(|(k, v)| (k.clone(), *v)).collect();
        assert_eq!(arc_listing(&m), listed);
        assert_eq!(arc_listing(m.clone()), listed);
        assert_eq!(arc_keys(&m), m.keys().cloned().collect::<Vec<_>>());
        // After changes in Lean, as a Rust map after the same changes.
        let mut expected = (*m).clone();
        let mut held = m.clone();
        for i in 0..100u64 {
            held = arc_restock(held, &format!("n{i}"), i);
            expected.insert(format!("n{i}"), i);
        }
        assert!(held.iter().eq(expected.iter()));
        assert_eq!(arc_listing(&held), expected.into_iter().collect::<Vec<_>>());
    });
}

/// A collection lent by reference is not cloned for a read, the `Arc` is not cloned for it
/// either, and a change clones the collection once.
#[test]
fn lending_an_arc() {
    let v: Arc<Vec<Url>> = Arc::new((0..100).map(|i| Url::new(&format!("u{i}"))).collect());
    let start = counts();
    let live = inlean::__rt::live_objects();
    assert_eq!(arc_urls_size(&v), 100);
    assert_eq!(Arc::strong_count(&v), 1);
    assert_eq!(since(start), Counts::default(), "no element cloned for a read");
    // Returned unchanged: the same `Arc`, still no element cloned.
    let same = arc_urls_keep(&v);
    assert!(Arc::ptr_eq(&same, &v));
    drop(same);
    assert_eq!(since(start), Counts::default());
    // A change: the collection is copied once, the caller's is untouched.
    let pushed = arc_urls_push(&v, Url::new("new"));
    assert_eq!((pushed.len(), v.len()), (101, 100));
    drop(pushed);
    assert_eq!(since(start), Counts { creates: 101, clones: 100, drops: 101 });
    assert_eq!(Arc::strong_count(&v), 1);
    assert_eq!(inlean::__rt::live_objects(), live);
}

/// Threads share one `Arc` across calls: reads see it, changes are copies, and the shared map
/// is as it was.
#[test]
fn threads_share_one_arc() {
    let shared = prices();
    let at = Arc::as_ptr(&shared);
    std::thread::scope(|scope| {
        for t in 0..8u64 {
            let shared = shared.clone();
            scope.spawn(move || {
                for k in 0..200u64 {
                    assert_eq!(arc_price(&shared, &format!("k{}", k % 60)), if k % 60 < 50 { k % 60 } else { 0 });
                    assert!(Arc::ptr_eq(&arc_same(shared.clone()), &shared));
                    let changed = arc_restock(shared.clone(), &format!("t{t}"), k);
                    assert_eq!(changed[&format!("t{t}")], k);
                    assert!(!Arc::ptr_eq(&changed, &shared));
                }
            });
        }
    });
    assert_eq!((Arc::as_ptr(&shared), Arc::strong_count(&shared), shared.len()), (at, 1, 50));
}

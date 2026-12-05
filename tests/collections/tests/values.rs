//! How a collection crosses: by value it moves in and out without a copy, so a call that only
//! changes it changes it in place; by reference it is cloned once on the way in. A read of an
//! element clones that element and nothing else. Code that uses a collection after changing it
//! gets two correct values. The elements here are `Url`s, which count their clones and drops.

use inlean_collections::lean::*;
use inlean_collections::{counts, since, Counts, Url};
use std::collections::{HashMap, VecDeque};

fn urls(n: usize) -> Vec<Url> {
    (0..n).map(|i| Url::new(&format!("https://{i}.example"))).collect()
}

/// What `f` did to the counts, after checking that it left no Lean object behind. `f` runs
/// once beforehand, so that the kept empty collections already exist.
fn counted(f: impl Fn()) -> Counts {
    f();
    let live = inlean::__rt::live_objects();
    let start = counts();
    f();
    assert_eq!(inlean::__rt::live_objects(), live, "Lean objects left");
    since(start)
}

#[test]
fn a_vec_passed_by_value_is_the_same_allocation() {
    let mut v: Vec<u64> = Vec::with_capacity(32);
    v.extend([1, 2, 3]);
    let (buffer, capacity) = (v.as_ptr(), v.capacity());
    let v = vec_push_u64(v, 4);
    assert_eq!(v, vec![1, 2, 3, 4]);
    assert_eq!((v.as_ptr(), v.capacity()), (buffer, capacity), "pushed in place");
    let v = vec_push_u64(v, 5);
    assert_eq!((v.as_ptr(), v.capacity()), (buffer, capacity));
    // By reference: a copy, and the original is as it was.
    let copy = vec_push_u64(&v, 6);
    assert_ne!(copy.as_ptr(), buffer);
    assert_eq!(v, vec![1, 2, 3, 4, 5]);
    assert_eq!(copy, vec![1, 2, 3, 4, 5, 6]);
}

#[test]
fn elements_moved_in_and_out_are_not_cloned() {
    let c = counted(|| {
        let v = urls(3);
        let buffer = v.as_ptr();
        let v = urls_keep(v);
        assert_eq!(v.as_ptr(), buffer);
        let v = urls_push(v, Url::new("https://new.example"));
        assert_eq!(v.len(), 4);
        assert_eq!(urls_size(v), 4);
    });
    assert_eq!(c, Counts { creates: 4, clones: 0, drops: 4 });
    let c = counted(|| {
        let mut d: VecDeque<Url> = urls(3).into();
        let first = d.front().unwrap().0.clone();
        d = urls_rotate(d, Url::new("https://front.example"));
        assert_eq!(d.len(), 3);
        assert_eq!(d[0].0, "https://front.example");
        assert_eq!(d[1].0, first);
    });
    assert_eq!(c, Counts { creates: 4, clones: 0, drops: 4 });
    let c = counted(|| {
        let m: HashMap<String, Url> = HashMap::new();
        let m = urls_put(m, "a", Url::new("https://a.example"));
        let m = urls_put(m, "b", Url::new("https://b.example"));
        let m = urls_put(m, "a", Url::new("https://c.example"));
        assert_eq!(m.len(), 2);
        assert_eq!(m["a"].0, "https://c.example");
    });
    assert_eq!(c, Counts { creates: 3, clones: 0, drops: 3 });
}

/// A collection passed by reference is lent: a read clones nothing, and the collection is
/// cloned once only when it comes back out, or when an operation that owns it changes it.
#[test]
fn a_collection_passed_by_reference_is_lent() {
    let v = urls(3);
    let buffer = v.as_ptr();
    let c = counted(|| assert_eq!(urls_size(&v), 3));
    assert_eq!(c, Counts::default(), "read only: nothing cloned");
    // Returned unchanged: cloned on the way out, one clone per element.
    let c = counted(|| {
        let copy = urls_keep(&v);
        assert_eq!(copy, v);
        assert_ne!(copy.as_ptr(), buffer);
    });
    assert_eq!(c, Counts { creates: 3, clones: 3, drops: 3 });
    // Changed by an owning operation: `push` needs a `Vec` of its own.
    let c = counted(|| assert_eq!(urls_push(&v, Url::new("https://new.example")).len(), 4));
    assert_eq!(c, Counts { creates: 4, clones: 3, drops: 4 });
    // Kept and changed: `(v, v.push u)` clones it twice.
    let c = counted(|| {
        let (kept, pushed) = urls_twice(&v, Url::new("https://new.example"));
        assert_eq!((kept.len(), pushed.len()), (3, 4));
    });
    assert_eq!(c, Counts { creates: 7, clones: 6, drops: 7 });
    // The caller's value is untouched.
    assert_eq!(v.as_ptr(), buffer);
    assert_eq!(v, (0..3).map(|i| Url::new(&format!("https://{i}.example"))).collect::<Vec<_>>());
}

#[test]
fn a_read_clones_exactly_the_element_read() {
    let c = counted(|| {
        let got = urls_get(urls(3), 1);
        assert_eq!(got.map(|u| u.0.clone()), Some("https://1.example".to_owned()));
    });
    assert_eq!(c, Counts { creates: 4, clones: 1, drops: 4 });
    let c = counted(|| assert_eq!(urls_get(urls(3), 3), None));
    assert_eq!(c, Counts { creates: 3, clones: 0, drops: 3 });
    let c = counted(|| assert_eq!(urls_get(urls(3), u64::MAX), None));
    assert_eq!(c, Counts { creates: 3, clones: 0, drops: 3 });
    let m: HashMap<String, Url> = [("a".to_owned(), Url::new("https://a.example"))].into_iter().collect();
    let c = counted(|| {
        let found = urls_index(m.clone(), "a");
        assert_eq!(found.map(|u| u.0.clone()), Some("https://a.example".to_owned()));
    });
    // One clone for `m.clone()` here, one for the read.
    assert_eq!(c, Counts { creates: 2, clones: 2, drops: 2 });
    let c = counted(|| assert_eq!(urls_index(m.clone(), "b"), None));
    assert_eq!(c, Counts { creates: 1, clones: 1, drops: 1 });
}

/// `getD` with a fallback: the fallback is lent, and copied only when it is the answer. So one
/// value is cloned either way: the element found, or the fallback.
#[test]
fn a_fallback_is_copied_only_when_it_is_the_answer() {
    let cases: [(&str, Box<dyn Fn() -> Url>, &str); 6] = [
        ("vec, present", Box::new(|| urls_get_or(urls(3), 1, Url::new("https://fallback"))), "https://1.example"),
        ("vec, absent", Box::new(|| urls_get_or(urls(3), 3, Url::new("https://fallback"))), "https://fallback"),
        ("deque, present", Box::new(|| urls_front_or(VecDeque::from(urls(2)), 0, Url::new("https://fallback"))), "https://0.example"),
        ("deque, absent", Box::new(|| urls_front_or(VecDeque::from(urls(2)), u64::MAX, Url::new("https://fallback"))), "https://fallback"),
        (
            "map, present",
            Box::new(|| urls_index_or([("a".to_owned(), Url::new("https://a"))].into_iter().collect::<HashMap<_, _>>(), "a", Url::new("https://fallback"))),
            "https://a",
        ),
        (
            "map, absent",
            Box::new(|| urls_index_or([("a".to_owned(), Url::new("https://a"))].into_iter().collect::<HashMap<_, _>>(), "b", Url::new("https://fallback"))),
            "https://fallback",
        ),
    ];
    for (what, call, expected) in cases {
        let c = counted(|| assert_eq!(call().0, expected, "{what}"));
        assert_eq!(c.clones, 1, "{what}: {c:?}");
        assert_eq!(c.creates, c.drops, "{what}: {c:?}");
    }
}

/// `(v, v.push u)`: Lean holds `v` twice, so the push gets a copy, and both are right.
#[test]
fn a_collection_used_after_a_change() {
    let c = counted(|| {
        let v = urls(2);
        let (kept, pushed) = urls_twice(v, Url::new("https://3.example"));
        assert_eq!(kept, urls_expected(&["https://0.example", "https://1.example"]));
        assert_eq!(pushed, urls_expected(&["https://0.example", "https://1.example", "https://3.example"]));
    });
    // The copy of the two elements, and the values the comparisons made.
    assert_eq!(c.clones, 2);
    assert_eq!(c.creates, c.drops);
    let (kept, changed) = vec_changed_and_kept(vec![1u64, 2, 3]);
    assert_eq!((kept, changed), (vec![1, 2, 3], vec![99, 2, 3]));
    let (kept, changed) = vec_changed_and_kept(Vec::<u64>::new());
    assert_eq!((kept, changed), (vec![], vec![]));
    let m: HashMap<String, u64> = (0..50).map(|i| (format!("k{i}"), i)).collect();
    let (kept, changed) = map_changed_and_kept(m.clone(), "new", 7);
    assert_eq!(kept, m);
    assert!(kept.iter().eq(m.iter()), "the kept map is the map given, in its order");
    let mut expected = m.clone();
    expected.insert("new".to_owned(), 7);
    assert_eq!(changed, expected);
    assert!(changed.iter().eq(expected.iter()), "the changed one is a clone of it, changed the same way");
}

fn urls_expected(texts: &[&str]) -> Vec<Url> {
    texts.iter().map(|t| Url::new(t)).collect()
}

//! A collection the caller passes by reference is lent to the call: the Lean value stands for
//! the caller's own collection, an operation or a Rust function that only reads it is given the
//! caller's collection itself, and a clone is made only where Lean needs a collection of its
//! own: for an operation that changes it, and when it comes back out, alone or inside what is
//! returned. The elements are `Url`s, which count their clones, so a clone of a collection of
//! `n` of them shows as `n` clones.

use inlean_collections::lean::*;
use inlean_collections::{counts, since, Counts, Url};
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::Arc;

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

fn clones(n: usize) -> Counts {
    Counts { creates: n, clones: n, drops: n }
}

/// A large collection read through a lent parameter is not cloned, and a Rust function bound
/// to a lent parameter sees the caller's own buffer, whichever reference the caller holds.
#[test]
fn a_large_lent_collection_is_read_in_place() {
    let v = urls(10_000);
    let buffer = v.as_ptr() as usize as u64;
    let c = counted(|| {
        assert_eq!(urls_size(&v), 10_000);
        assert_eq!(urls_address(&v), buffer);
        assert_eq!(urls_size_times(&v, 50u8), 500_000, "a recursive function over the lent collection");
        assert!(urls_same_size(&v, &v), "the same collection lent twice");
    });
    assert_eq!(c, Counts::default());
    let boxed = Box::new(urls(100));
    let rc = Rc::new(urls(100));
    let arc = Arc::new(urls(100));
    let c = counted(|| {
        assert_eq!(urls_address(&boxed), boxed.as_ptr() as usize as u64);
        assert_eq!(urls_address(&rc), rc.as_ptr() as usize as u64);
        assert_eq!(urls_address(&arc), arc.as_ptr() as usize as u64);
        assert_eq!(urls_size(&rc), 100);
    });
    assert_eq!(c, Counts::default());
    let map: HashMap<String, u64> = (0..5000).map(|i| (format!("k{i}"), i)).collect();
    let keys: Vec<String> = (0..5000).step_by(7).map(|i| format!("k{i}")).collect();
    assert_eq!(map_address(&map), std::ptr::from_ref(&map) as usize as u64);
    let boxed = Box::new(map.clone());
    assert_eq!(map_address(&boxed), std::ptr::from_ref(&*boxed) as usize as u64);
    assert!(map_all_in(&map, &keys));
    assert!(!map_all_in(&map, vec!["absent".to_owned()]));
    let c = counted(|| assert_eq!(urls_index(&map_of_urls(), "k1").map(|u| u.0.clone()), Some("u1".to_owned())));
    // `map_of_urls` makes three; the lookup clones the one element it reads, and no more.
    assert_eq!(c, Counts { creates: 4, clones: 1, drops: 4 });
}

fn map_of_urls() -> HashMap<String, Url> {
    (0..3).map(|i| (format!("k{i}"), Url::new(&format!("u{i}")))).collect()
}

/// An operation that changes a lent collection gets a clone of it; the caller's is untouched.
#[test]
fn changing_a_lent_collection_clones_it() {
    let v = urls(10);
    let buffer = v.as_ptr();
    // `a ++ b` over two lent collections: `append` owns `a`, so `a` is cloned, and it copies
    // the elements of `b`, which it reads in place.
    let c = counted(|| assert_eq!(urls_appended_size(&v, &v), 20));
    assert_eq!(c, clones(20));
    let c = counted(|| assert_eq!(urls_push(&v, Url::new("https://new.example")).len(), 11));
    assert_eq!(c, Counts { creates: 11, clones: 10, drops: 11 });
    assert_eq!(v.as_ptr(), buffer);
    assert_eq!(v, urls(10));
}

/// A lent collection kept in what is returned is cloned on the way out: in an `Option`, a pair,
/// an `Array`, a collection and a structure of the block.
#[test]
fn a_lent_collection_kept_in_the_result() {
    let v = urls(5);
    let buffer = v.as_ptr();
    let c = counted(|| assert_eq!(urls_some(&v).map(|w| w.len()), Some(5)));
    assert_eq!(c, clones(5));
    let c = counted(|| assert_eq!(urls_with_size(&v).1, 5));
    assert_eq!(c, clones(5));
    let c = counted(|| assert_eq!(urls_in_array(&v)[0].len(), 5));
    assert_eq!(c, clones(5));
    // `push` takes the element owned, so the lent collection is cloned for it; the result is
    // then moved out.
    let c = counted(|| assert_eq!(urls_nested(&v)[0].len(), 5));
    assert_eq!(c, clones(5));
    let c = counted(|| {
        let got = urls_some(&v).unwrap();
        assert_ne!(got.as_ptr(), buffer, "a collection of its own");
        assert_eq!(got, v);
    });
    assert_eq!(c.clones, 5);
    // A structure of the block, from a lent `Vec` and a lent `HashMap`.
    let items = vec!["a".to_owned(), "b".to_owned()];
    let stock: HashMap<String, u64> = [("a".to_owned(), 1)].into_iter().collect();
    let inv = inventory_of(&items, &stock);
    assert_eq!(inv, Inventory { name: "lent".to_owned(), items: items.clone(), stock: stock.clone() });
    assert_ne!(inv.items.as_ptr(), items.as_ptr());
    assert_eq!(v.as_ptr(), buffer);
}

/// Threads lend their own collections at once.
#[test]
fn threads_lend_their_own_collections_at_once() {
    std::thread::scope(|scope| {
        for t in 0..8usize {
            scope.spawn(move || {
                let v = urls(100 + t);
                let map: HashMap<String, u64> = (0..100 + t as u64).map(|i| (format!("k{i}"), i)).collect();
                let start = counts();
                let live = inlean::__rt::live_objects();
                for k in 0..200u64 {
                    assert_eq!(urls_address(&v), v.as_ptr() as usize as u64);
                    assert_eq!(urls_size(&v), 100 + t as u64);
                    assert_eq!(map_address(&map), std::ptr::from_ref(&map) as usize as u64);
                    assert_eq!(map_string_get_or(&map, format!("k{}", k % 120), 7), map.get(&format!("k{}", k % 120)).copied().unwrap_or(7));
                }
                assert_eq!(since(start), Counts::default(), "nothing cloned on thread {t}");
                assert_eq!(inlean::__rt::live_objects(), live);
            });
        }
    });
}

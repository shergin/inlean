//! Trusted functions that return Rust's own map or set changed, each against its model: equal in what
//! they hold, and equal in the order in which they list it, which the model fixes too. The maps
//! have sizes around those at which the table grows, come from Rust and from Lean's `{}`, are
//! lent and given up, and have had keys removed. The entries put in overwrite some keys and are new
//! for others.

use inlean_foreign::tables::*;
use std::collections::{HashMap, HashSet};

const SIZES: [u64; 16] = [0, 1, 2, 3, 4, 6, 7, 8, 14, 15, 28, 29, 56, 112, 113, 500];

fn entries(keys: impl IntoIterator<Item = u64>) -> Vec<(String, u64)> {
    keys.into_iter().map(|k| (format!("key {k}"), k * k)).collect()
}

/// Checks that two maps hold the same entries and list them in the same order.
fn same(a: &HashMap<String, u64>, b: &HashMap<String, u64>, what: &str) {
    assert_eq!(a, b, "{what}");
    assert!(a.iter().eq(b.iter()), "{what}: another order\n{:?}\n{:?}", a.keys(), b.keys());
}

/// Runs `f` twice, and checks that the second run left no Lean object behind. The first makes the
/// empty map and set, which are kept.
fn no_leaks(what: &str, f: impl Fn()) {
    f();
    let start = inlean::__rt::live_objects();
    f();
    assert_eq!(inlean::__rt::live_objects() - start, 0, "{what} leaked");
}

/// A map made in Rust, with hash keys of its own, from which every `every`-th key was removed.
fn map(size: u64, every: Option<usize>) -> HashMap<String, u64> {
    let mut m = HashMap::new();
    m.extend(entries(0..size));
    if let Some(every) = every {
        for (key, _) in entries(0..size).iter().step_by(every) {
            m.remove(key);
        }
    }
    m
}

#[test]
fn a_map_from_rust() {
    no_leaks("maps from Rust", || {
        for size in SIZES {
            for every in [None, Some(1), Some(2), Some(5)] {
                for more in [0, 1, 5, 40, 300] {
                    let what = format!("{size} keys, {every:?} removed, {more} put in");
                    let m = map(size, every);
                    let new = entries(size / 2..size / 2 + more);
                    let (rust, model) = (insert_all(&m, &new), insert_all_model(&m, &new));
                    same(&rust, &model, &what);
                    // Given up: changed in place, with the same result.
                    same(&insert_all(m.clone(), &new), &model, &what);
                    same(&insert_all_model(m, &new), &model, &what);
                    // And a second time, with what is there overwritten.
                    same(&insert_all(rust, &new), &insert_all_model(model, &new), &what);
                }
            }
        }
    });
}

#[test]
fn a_new_map() {
    no_leaks("new maps", || {
        for size in SIZES {
            let new = entries((0..size).chain(0..size / 3));
            same(&made(&new), &made_model(&new), &format!("{size} keys"));
            same(&made(&new), &made(&new), &format!("{size} keys, twice"));
        }
    });
}

/// `sameListing` is proved to be `true`. A listing of a map made in Rust has another order, which
/// is what the comparison is there to find.
#[test]
fn the_listings_in_one_computation() {
    no_leaks("listings", || {
        for size in SIZES {
            let first = entries(0..size);
            for every in [1, 2, 5] {
                let gone: Vec<String> = first.iter().step_by(every).map(|(key, _)| key.clone()).collect();
                assert!(same_listing(&first, &gone, entries(size / 2..size + 20)), "{size} keys, one in {every} removed");
            }
        }
    });
    let new = entries(0..500);
    let collected: HashMap<String, u64> = new.iter().cloned().collect();
    assert_eq!(collected, made_model(&new));
    assert!(!collected.keys().eq(made_model(&new).keys()));
}

#[test]
fn a_set() {
    no_leaks("sets", || {
        for size in SIZES {
            let mut s: HashSet<u64> = (0..size).map(|k| k * 8).collect();
            for k in (0..size).step_by(3) {
                s.remove(&(k * 8));
            }
            let keys: Vec<u64> = (0..size + 10).map(|k| k * 6).collect();
            let (rust, model) = (add_all(&s, &keys), add_all_model(&s, &keys));
            assert_eq!(rust, model);
            assert!(rust.iter().eq(model.iter()), "{size} keys");
            assert!(set_made(&keys).iter().eq(set_made_model(&keys).iter()), "{size} keys");
            assert!(same_set_listing(&s, &keys), "{size} keys");
        }
    });
}

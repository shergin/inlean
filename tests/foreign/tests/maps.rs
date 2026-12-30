//! Trusted functions that take a `Std.HashMap` or a `Std.HashSet`, each against its model. The keys
//! 0, 8 and 16 share a bucket of Lean's table while it is small, so that maps with these entries
//! list them in different orders. The Rust maps are made anew for each call, since each lists its
//! entries in an order of its own.

use inlean::Nat;
use inlean_foreign::maps::*;
use std::collections::{HashMap, HashSet};

fn map(keys: impl IntoIterator<Item = u32>) -> HashMap<Nat, String> {
    keys.into_iter().map(|k| (Nat::from(k), "x".repeat(k as usize % 7) + "日")).collect()
}

fn key_sets() -> Vec<Vec<u32>> {
    vec![vec![], vec![0], vec![1, 2, 3], vec![0, 8, 16], vec![16, 8, 0, 24, 5], (0..100).map(|k| k * 8).collect()]
}

/// Runs `f` twice, and checks that the second run left no Lean object behind.
fn no_leaks(what: &str, f: impl Fn()) {
    f();
    let start = inlean::__rt::live_objects();
    f();
    assert_eq!(inlean::__rt::live_objects() - start, 0, "{what} leaked");
}

#[test]
fn a_map_given_to_a_trusted_function() {
    no_leaks("a map", || {
        for keys in key_sets() {
            for _ in 0..20 {
                let m = map(keys.iter().copied());
                assert_eq!(text_length(&m), text_length_model(&m), "{keys:?}");
                assert_eq!(sorted_keys(&m), sorted_keys_model(&m), "{keys:?}");
                assert_eq!(sorted_entries(m.clone()), sorted_entries_model(m), "{keys:?}");
            }
        }
        assert_eq!(text_length(map([1, 2])), Nat::from(5u8));
        assert_eq!(sorted_keys(map([16, 0, 8])), [0u8, 8, 16].map(Nat::from));
    });
}

/// Lent and used again, and changed in Lean before it is given up.
#[test]
fn a_map_that_lean_keeps_and_changes() {
    no_leaks("a kept map", || {
        assert_eq!(longer_by(map([0, 8, 16]), 24u8, "four"), Nat::from(4u8));
        // In place of "x日" and of "日".
        assert_eq!(longer_by(&map([0, 8, 16]), 8u8, "four"), Nat::from(2u8));
        assert_eq!(longer_by(map([]), 0u8, ""), Nat::from(0u8));
    });
}

#[test]
fn a_map_and_a_set_in_a_structure() {
    no_leaks("a structure", || {
        for keys in key_sets() {
            for wanted in key_sets() {
                let page = Page { entries: map(keys.iter().copied()), wanted: wanted.iter().map(|&k| Nat::from(k)).collect::<HashSet<_>>() };
                assert_eq!(all_in(&page), wanted.iter().all(|k| keys.contains(k)), "{keys:?} {wanted:?}");
                assert_eq!(all_in(&page), all_in_model(page), "{keys:?} {wanted:?}");
            }
        }
    });
}

/// What to write where a trusted function would return a map: it returns the entries as an array,
/// in an order it fixes, and Lean builds the map.
#[test]
fn a_map_built_in_lean_from_an_array() {
    no_leaks("a rebuilt map", || {
        for keys in key_sets() {
            assert!((0..20).all(|_| rebuilt_same(map(keys.iter().copied()))), "{keys:?}");
        }
    });
}

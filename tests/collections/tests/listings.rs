//! The order a block sees is the Rust table's own: `toArray` of a map passed in is
//! `map.into_iter().collect()`, and `keys` and `values` are in that order. A table changed in
//! Lean lists as the Rust table does after the same changes to a clone of it. Tables born in Lean
//! start as clones of the one empty table Lean keeps for the instantiation, so two exports that
//! make a table by the same insertions make tables that list alike; that empty table is made
//! once, and a second round of calls leaves no Lean object behind.

use inlean_collections::lean::*;
use std::collections::{HashMap, HashSet};

fn words(n: usize) -> Vec<String> {
    (0..n).map(|i| format!("w{}", i * 7919 % 1000)).collect()
}

fn maps() -> Vec<HashMap<String, u64>> {
    [0, 1, 2, 17, 200].iter().map(|&n| words(n).into_iter().enumerate().map(|(i, w)| (w, i as u64)).collect()).collect()
}

#[test]
fn a_listing_is_in_the_order_of_the_rust_map() {
    for map in maps() {
        let listed = map.clone().into_iter().collect::<Vec<_>>();
        assert_eq!(map_list(map.clone()), listed);
        assert_eq!(map_list(&map), listed, "a clone lists as the original");
        assert_eq!(map_keys(&map), listed.iter().map(|e| e.0.clone()).collect::<Vec<_>>());
        assert_eq!(map_values(&map), listed.iter().map(|e| e.1).collect::<Vec<_>>());
        assert_eq!(map_keys(map.clone()), map.keys().cloned().collect::<Vec<_>>());
        assert_eq!(map_values(map.clone()), map.values().copied().collect::<Vec<_>>());
        let set: HashSet<String> = map.keys().cloned().collect();
        assert_eq!(set_list(&set), set.clone().into_iter().collect::<Vec<_>>());
        assert_eq!(set_list(set.clone()), set.iter().cloned().collect::<Vec<_>>());
    }
}

#[test]
fn a_map_changed_in_lean_lists_as_the_rust_map_changed_the_same_way() {
    for map in maps() {
        let put: Vec<String> = (0..60).map(|i| format!("p{i}")).collect();
        let drop: Vec<String> = map.keys().take(map.len() / 2).cloned().chain(["absent".to_owned()]).collect();
        let mut expected = map.clone();
        for k in &put {
            expected.insert(k.clone(), k.len() as u64);
        }
        for k in &drop {
            expected.remove(k);
        }
        for changed in [map_change(&map, &put, &drop), map_change(map.clone(), &put, &drop)] {
            assert_eq!(changed, expected);
            assert!(changed.iter().eq(expected.iter()), "the order of `iter`");
            assert_eq!(changed.into_iter().collect::<Vec<_>>(), expected.clone().into_iter().collect::<Vec<_>>());
        }
        let set: HashSet<String> = map.keys().cloned().collect();
        let mut expected: HashSet<String> = set.clone();
        // One by one: `extend` would reserve room first, and the order depends on the capacity.
        for k in &put {
            expected.insert(k.clone());
        }
        for k in &drop {
            expected.remove(k);
        }
        let changed = set_change(&set, &put, &drop);
        assert_eq!(changed, expected);
        assert!(changed.iter().eq(expected.iter()), "the order of a set");
    }
}

/// Three exports make a map by the same insertions from `{}`, `HashMap.empty` and `ofArray`; two
/// make a set. Each lists like the others.
#[test]
fn tables_born_in_lean_list_alike() {
    for n in [0, 1, 5, 64, 300] {
        let ks = words(n);
        let folded = build_folded(&ks);
        let expected: HashMap<String, u64> = ks.iter().map(|k| (k.clone(), k.len() as u64)).collect();
        assert_eq!(folded, expected);
        let order: Vec<_> = folded.iter().collect();
        assert_eq!(build_looped(&ks).iter().collect::<Vec<_>>(), order);
        assert_eq!(build_of_array(&ks).iter().collect::<Vec<_>>(), order);
        assert_eq!(build_folded(&ks).iter().collect::<Vec<_>>(), order);
        // And as a clone of the kept empty map, given the same insertions in Rust.
        let mut made = map_string_empty(0);
        for k in &ks {
            made.insert(k.clone(), k.len() as u64);
        }
        assert_eq!(made.iter().collect::<Vec<_>>(), order);
        let numbers: Vec<u64> = (0..n as u64).map(|i| i * 2654435761 % 1000).collect();
        let set = build_set_folded(&numbers);
        assert_eq!(set, numbers.iter().copied().collect::<HashSet<_>>());
        assert!(build_set_of_array(&numbers).iter().eq(set.iter()));
    }
}

/// The empty table of each instantiation is made once: after a first round, which may make
/// them, a second round of the same calls leaves the number of live Lean objects where it was.
#[test]
fn the_empty_tables_are_made_once() {
    let round = || {
        let ks = words(30);
        build_folded(&ks);
        build_looped(&ks);
        build_of_array(&ks);
        build_set_folded(vec![1u64, 2, 3]);
        build_set_of_array(vec![1u64, 2, 3]);
        map_string_empty(0);
        map_u64_empty(0);
        set_u64_empty(0);
        set_string_empty(0);
        map_change(HashMap::new(), &ks, &ks);
        vec_points(3);
        inventory_new("x");
        map_flags(vec![1u32]);
    };
    round();
    let live = inlean::__rt::live_objects();
    round();
    round();
    assert_eq!(inlean::__rt::live_objects(), live);
}

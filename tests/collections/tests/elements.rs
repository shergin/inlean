//! Collections at many element types: fixed-width integers, `Bool`, `Option String`, pairs, a
//! structure of the block (also as a key), nested collections, a structure that holds
//! collections, and keys that are pairs and options. Then the operations of a `Vec` that take an
//! index, at indexes that no `usize`, or no pointer's bits, hold. Each export is checked against the
//! same thing done with Rust's collection directly, and the theorems of the block are checked on
//! the Rust values.

use inlean::Nat;
use inlean_collections::lean::*;
use std::collections::{HashMap, HashSet, VecDeque};

fn strings(words: &[&str]) -> Vec<String> {
    words.iter().map(|w| w.to_string()).collect()
}

/// Runs `f` twice, and checks that the second run leaves the number of live Lean objects where
/// it was. The first may make the empty collections Lean keeps.
fn balanced(what: &str, f: impl Fn()) {
    f();
    let live = inlean::__rt::live_objects();
    f();
    assert_eq!(inlean::__rt::live_objects(), live, "{what}: Lean objects left");
}

#[test]
fn integers_and_bools() {
    balanced("integers", || {
        assert_eq!(vec_u8_push(vec![1u8, 2], 254), vec![1, 2, 254, 255]);
        assert_eq!(vec_u8_push(Vec::<u8>::new(), 255), vec![255, 0], "`x + 1` wraps as `UInt8` does");
        assert_eq!(vec_i32_sum(vec![i32::MAX, 1, -5]), i32::MAX.wrapping_add(1).wrapping_sub(5));
        assert_eq!(vec_i32_sum(Vec::<i32>::new()), 0);
        assert_eq!(vec_i32_negate(vec![1, -2, i32::MIN]), vec![-1, 2, i32::MIN]);
        assert_eq!(vec_bool_count(vec![true, false, true, true]), 3);
        assert_eq!(vec_bool_count(Vec::<bool>::new()), 0);
    });
}

#[test]
fn options_and_pairs() {
    balanced("options and pairs", || {
        let v = vec![Some("a".to_owned()), None];
        assert_eq!(vec_option_push(v.clone(), "b"), vec![Some("a".to_owned()), None, None, Some("b".to_owned())]);
        assert_eq!(vec_option_somes(&v), strings(&["a"]));
        assert_eq!(vec_option_get(&v, 0), Some(Some("a".to_owned())));
        assert_eq!(vec_option_get(&v, 1), Some(None));
        assert_eq!(vec_option_get(&v, 2), None);
        assert_eq!(vec_option_get(&v, u64::MAX), None);
        let pairs = vec![(1u32, "one".to_owned()), (2, "two".to_owned())];
        assert_eq!(vec_pair_swap(pairs), vec![("one".to_owned(), 1u32), ("two".to_owned(), 2)]);
        let d: VecDeque<Option<String>> = [Some("a".to_owned()), None, Some("c".to_owned())].into_iter().collect();
        let mut rotated = d.clone();
        rotated.rotate_left(1);
        assert_eq!(deque_option_rotate(d.clone()), rotated);
        let empty = VecDeque::<Option<String>>::new();
        assert_eq!(deque_option_rotate(&empty), empty);
    });
}

#[test]
fn a_structure_of_the_block() {
    balanced("points", || {
        let points = vec_points(4);
        assert_eq!(points, (0..4u32).map(|i| Point { x: i, y: 2 * i }).collect::<Vec<_>>());
        assert_eq!(vec_point_last(&points), Some(Point { x: 3, y: 6 }));
        assert_eq!(vec_point_last(Vec::<Point>::new()), None);
        // As a key.
        let p = Point { x: 1, y: 2 };
        let q = Point { x: 2, y: 1 };
        let m = map_point_put(HashMap::new(), &p, "p");
        let m = map_point_put(m, &q, "q");
        let m = map_point_put(m, &p, "p again");
        let mut expected = HashMap::new();
        expected.insert(p.clone(), "p again".to_owned());
        expected.insert(q.clone(), "q".to_owned());
        assert_eq!(m, expected);
        assert_eq!(map_point_get(&m, &q), Some("q".to_owned()));
        assert_eq!(map_point_get(&m, Point { x: 9, y: 9 }), None);
        let (s, had) = set_points(HashSet::new(), &p);
        assert!(!had);
        let (s, had) = set_points(s, &p);
        assert!(had);
        assert_eq!(s, [p].into_iter().collect::<HashSet<_>>());
    });
}

#[test]
fn keys_that_are_pairs_options_and_numbers() {
    balanced("keys", || {
        let m = map_pair_put(HashMap::new(), (1u8, 7u16), "a");
        // `mapPairPut` erases the key one above in its first part.
        let m = map_pair_put(m, (0, 7), "b");
        assert_eq!(m, [((0u8, 7u16), "b".to_owned())].into_iter().collect::<HashMap<_, _>>());
        let m = map_pair_put(m, (255, 7), "c");
        assert_eq!(m.len(), 1, "`255 + 1` wraps to 0 and erases `(0, 7)`");
        assert_eq!(map_pair_get(&m, (255, 7)), "c");
        assert_eq!(map_pair_get(&m, (0, 7)), "?");
        let flags = map_flags(vec![1u32, 2, 1, 3, 1]);
        assert_eq!(flags, [(1u32, true), (2, true), (3, true)].into_iter().collect::<HashMap<_, _>>());
        assert_eq!(map_flags(vec![4u32, 4]), [(4u32, false)].into_iter().collect::<HashMap<_, _>>());
        let words = vec![Some("a".to_owned()), None, Some("a".to_owned()), Some(String::new())];
        let set = set_options(&words);
        assert_eq!(set, words.iter().cloned().collect::<HashSet<_>>());
        assert!(set_options_has(&set, None::<String>));
        assert!(set_options_has(&set, Some(String::new())));
        assert!(!set_options_has(&set, Some("b".to_owned())));
    });
}

#[test]
fn nested_collections() {
    balanced("nested", || {
        let v = vec![strings(&["a", "b"]), strings(&[])];
        let pushed = vec_nested_push(v.clone(), "c");
        assert_eq!(pushed, vec![strings(&["c"]), strings(&[]), strings(&["a", "b"])]);
        assert_eq!(vec_nested_sizes(&pushed), vec![1, 0, 2]);
        assert_eq!(vec_nested_flatten(&pushed), strings(&["c", "a", "b"]));
        assert_eq!(vec_nested_flatten(Vec::<Vec<String>>::new()), Vec::<String>::new());
        let m = map_nested_add(HashMap::new(), "x", 1);
        let m = map_nested_add(m, "x", 2);
        let m = map_nested_add(m, "y", u64::MAX);
        let mut expected: HashMap<String, Vec<u64>> = HashMap::new();
        expected.insert("x".to_owned(), vec![1, 2]);
        expected.insert("y".to_owned(), vec![u64::MAX]);
        assert_eq!(m, expected);
        assert_eq!(map_nested_total(&m, "x"), 3);
        assert_eq!(map_nested_total(&m, "y"), u64::MAX);
        assert_eq!(map_nested_total(&m, "z"), 0);
    });
}

/// `inventoryAdd_count`: what `inventoryAdd` adds is counted.
#[test]
fn a_structure_that_holds_collections() {
    balanced("inventory", || {
        let inv = inventory_new("shop");
        assert_eq!(inv, Inventory { name: "shop".to_owned(), items: vec![], stock: HashMap::new() });
        let inv = inventory_add(inv, "tea", 3);
        let inv = inventory_add(inv, "milk", 1);
        let inv = inventory_add(inv, "tea", 4);
        assert_eq!(inv.items, strings(&["tea", "milk", "tea"]));
        assert_eq!(inv.stock, [("tea".to_owned(), 7u64), ("milk".to_owned(), 1)].into_iter().collect::<HashMap<_, _>>());
        assert_eq!(inventory_count(&inv, "tea"), 7);
        assert_eq!(inventory_count(&inv, "salt"), 0);
        // One made in Rust.
        let made = Inventory { name: "n".to_owned(), items: strings(&["a"]), stock: [("a".to_owned(), 1)].into_iter().collect() };
        let before = inventory_count(&made, "a");
        assert_eq!(inventory_count(inventory_add(made, "a", 5), "a"), before + 5);
    });
}

#[test]
fn generic_and_recursive_functions() {
    balanced("generic", || {
        assert_eq!(last_two_u64(vec![1u64, 2, 3]), (Some(3), Some(2)));
        assert_eq!(last_two_u64(vec![1u64]), (Some(1), None));
        assert_eq!(last_two_u64(Vec::<u64>::new()), (None, None));
        assert_eq!(last_two_string(strings(&["a", "b"])), (Some("b".to_owned()), Some("a".to_owned())));
        let d: VecDeque<u64> = [5, 6, 7].into_iter().collect();
        assert_eq!(deque_drain(&d), vec![5, 6, 7]);
        assert_eq!(deque_drain(VecDeque::<u64>::new()), Vec::<u64>::new());
        let big: VecDeque<u64> = (0..1000).collect();
        assert_eq!(deque_drain(big), (0..1000).collect::<Vec<u64>>());
    });
}

/// The theorems of the block, on the Rust values.
#[test]
fn what_the_theorems_say() {
    // `vecPushU64_size`
    for v in [vec![], vec![1u64], vec![1, 2, 3]] {
        assert_eq!(vec_push_u64(v.clone(), 9).len(), v.len() + 1);
    }
    // `insert_erase_get`, through `mapChange`: insert `k`, then erase another key.
    let m: HashMap<String, u64> = [("j".to_owned(), 1)].into_iter().collect();
    let changed = map_change(&m, vec!["k".to_owned()], vec!["j".to_owned()]);
    assert_eq!(changed.get("k"), Some(&1));
    assert_eq!(changed.get("j"), None, "`erase_get`");
    // `mapChangedAndKept_new`
    let (kept, changed) = map_changed_and_kept(&m, "k", 5);
    assert_eq!(kept, m);
    assert_eq!(changed.get("k"), Some(&5));
    // `mapList_size` and `mem_setList`
    assert_eq!(map_list(&m).len(), m.len());
    let s: HashSet<String> = strings(&["a", "b"]).into_iter().collect();
    let listed = set_list(&s);
    assert!(listed.iter().all(|k| s.contains(k)) && listed.len() == s.len());
    // `setPoints_contains`
    let p = Point { x: 3, y: 4 };
    assert!(set_points(HashSet::new(), &p).0.contains(&p));
}

/// `getD`: the element or the value, or the fallback when there is none, at any index.
#[test]
fn get_or_a_fallback() {
    balanced("getD", || {
        let v = strings(&["a", "b"]);
        assert_eq!(vec_string_get_or(&v, 1, "z"), "b");
        assert_eq!(vec_string_get_or(&v, 2, "z"), "z");
        assert_eq!(vec_string_get_or(&v, u64::MAX, "z"), "z");
        assert_eq!(vec_string_get_or(&v, 1 << 63, "z"), "z", "an index past every `usize`");
        assert_eq!(vec_string_get_or(Vec::<String>::new(), 0, ""), "");
        let d: VecDeque<String> = v.iter().cloned().collect();
        assert_eq!(deque_string_get_or(&d, 0, "z"), "a");
        assert_eq!(deque_string_get_or(&d, 2, "z"), "z");
        assert_eq!(deque_string_get_or(d, (1 << 63) + 1, "z"), "z");
        let m: HashMap<String, u64> = [("a".to_owned(), 1)].into_iter().collect();
        assert_eq!(map_string_get_or(&m, "a", 9), 1);
        assert_eq!(map_string_get_or(&m, "b", 9), 9);
        assert_eq!(map_string_get_or(HashMap::<String, u64>::new(), "a", u64::MAX), u64::MAX);
    });
}

/// `get?`, `getD`, `v[i]`, `set` and `truncate` at one index: inside, at the end and past it, at the
/// last number that Lean keeps in the pointer bits and those above it (from 2^63 on), and from 2^64
/// on, at numbers whose low 64 bits would be a place in the `Vec`. Against Lean's array and Rust's
/// `Vec`, lent and given up.
#[test]
fn an_index_that_is_past_every_vec() {
    let far = [1u128 << 32, (1 << 63) - 1, 1 << 63, (1 << 63) + 1, u64::MAX as u128, 1 << 64, (1 << 64) + 1, (1 << 65) + 2, u128::MAX];
    balanced("at an index", || {
        for len in [0usize, 1, 3] {
            let numbers: Vec<u64> = (0..len as u64).map(|i| i + 10).collect();
            let words: Vec<String> = numbers.iter().map(|x| format!("w{x}")).collect();
            for i in (0..=len as u128 + 1).chain(far) {
                let place = usize::try_from(i).ok();
                let at = Nat::from(i);

                let found = place.and_then(|i| numbers.get(i)).copied();
                let (mut set, mut truncated) = (numbers.clone(), numbers.clone());
                if let Some(slot) = place.and_then(|i| set.get_mut(i)) {
                    *slot = 7;
                }
                truncated.truncate(place.unwrap_or(usize::MAX));
                let expected = (found, (found.unwrap_or(7), (found, (set, truncated))));
                assert_eq!(vec_u64_at(&numbers, &at, 7), expected, "{i} of {len}");
                assert_eq!(vec_u64_at(numbers.clone(), &at, 7), expected, "{i} of {len}");
                assert_eq!(vec_u64_at_model(&numbers, &at, 7), expected, "{i} of {len}");

                let found = place.and_then(|i| words.get(i)).cloned();
                let (mut set, mut truncated) = (words.clone(), words.clone());
                if let Some(slot) = place.and_then(|i| set.get_mut(i)) {
                    *slot = "x".to_owned();
                }
                truncated.truncate(place.unwrap_or(usize::MAX));
                let expected = (found.clone(), (found.clone().unwrap_or("x".to_owned()), (found, (set, truncated))));
                assert_eq!(vec_string_at(&words, &at, "x"), expected, "{i} of {len}");
                assert_eq!(vec_string_at(words.clone(), &at, "x"), expected, "{i} of {len}");
                assert_eq!(vec_string_at_model(&words, &at, "x"), expected, "{i} of {len}");
            }
        }
    });
}

/// A `Vec Unit` takes no memory for its elements, so it can have more of them than the pointer bits
/// count, up to the largest `usize`. An index is then a place in it also from 2^63 on.
#[test]
fn a_vec_of_units_has_places_past_the_pointer_bits() {
    balanced("units", || {
        for len in [0usize, 3, (1 << 63) - 1, 1 << 63, (1 << 63) + 1, usize::MAX] {
            let v = vec![(); len];
            for i in [0u128, 2, 3, (1 << 63) - 2, (1 << 63) - 1, 1 << 63, (1 << 63) + 1, u64::MAX as u128 - 1, u64::MAX as u128, 1 << 64, (1 << 64) + 1] {
                let there = (i < len as u128).then_some(());
                let size = Nat::from(len as u64);
                let truncated = Nat::from(i.min(len as u128));
                let expected = (there, (there, (size.clone(), (size, truncated))));
                assert_eq!(vec_unit_at(&v, Nat::from(i)), expected, "{i} of {len}");
                assert_eq!(vec_unit_at(vec![(); len], Nat::from(i)), expected, "{i} of {len}");
            }
        }
    });
}

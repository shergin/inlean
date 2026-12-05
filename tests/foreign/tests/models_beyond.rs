//! Foreign types whose models hold what cannot cross into Rust: a function and another
//! structure, a map of functions and a list, a recursive inductive type held as a Rust tree of
//! shared subtrees, and a map keyed by another foreign type through instances that only the
//! models use. Nothing of the models is built at run time; the Rust values stand for them.

use inlean::Nat;
use inlean_foreign::models::*;
use inlean_foreign::{Memo, Registry, Tree};

fn balanced(what: &str, f: impl Fn()) {
    f();
    let live = inlean::__rt::live_objects();
    f();
    assert_eq!(inlean::__rt::live_objects() - live, 0, "{what}: Lean objects left");
}

fn names(list: &[&str]) -> Vec<String> {
    list.iter().map(|s| s.to_string()).collect()
}

#[test]
fn a_model_with_a_function_and_a_structure() {
    balanced("memo", || {
        // `memo_at_eq`: `memoAt seed k = seed + k`, wrapping.
        for (seed, k) in [(40, 2), (0, 0), (u64::MAX, 1), (u64::MAX, u64::MAX)] {
            assert_eq!(memo_at(seed, k), seed.wrapping_add(k));
        }
        assert_eq!(memo_make(7), Memo(7));
        assert_eq!(memo_get(Memo(7), 3), 10);
    });
}

#[test]
fn a_model_with_a_map_of_functions_and_a_list() {
    balanced("registry", || {
        assert_eq!(registry_count_names(names(&["a", "b", "a"])), Nat::from(2u8));
        let r = registry_of(names(&["x", "y"]));
        assert_eq!(r, Registry([("x".to_owned(), 2), ("y".to_owned(), 2)].into_iter().collect()));
    });
}

#[test]
fn a_recursive_model_held_as_a_shared_tree() {
    balanced("tree", || {
        assert_eq!(tree_leaf(5), Tree::Leaf(5));
        let big = tree_grow(Tree::Leaf(1), Nat::from(10u8));
        // `join_size`: the size of a join is the sum of the sizes.
        assert_eq!(tree_size(&big), Nat::from(1024u32));
        assert_eq!(tree_size(tree_grow(Tree::Leaf(1), Nat::from(0u8))), Nat::from(1u8));
    });
}

#[test]
fn a_map_keyed_by_a_foreign_type_inside_a_model() {
    balanced("index", || {
        let ids = vec![1, 2, 1, 3, 1];
        assert_eq!(index_count(&ids, 1), Nat::from(3u8));
        assert_eq!(index_count(&ids, 2), Nat::from(1u8));
        assert_eq!(index_count(&ids, 9), Nat::from(0u8));
        assert_eq!(index_count(Vec::new(), 0), Nat::from(0u8));
    });
}

//! The Rust functions behind the collections of inlean's Lean library: the standard
//! library's `Vec`, `VecDeque`, `HashMap` and `HashSet`.
//!
//! In a block such a collection is the Rust collection itself, held in a Lean object, and
//! each of its operations is a declaration that one of these functions runs for. The function
//! is trusted to compute what the operation's model in `Inlean.lean` says; the two are tested
//! against each other and against Lean's own collections.
//!
//! The functions are generic and name no element type. Generated code calls each with the
//! Rust values of the arguments, and rustc finds the types from the collection. A collection
//! or an index that Lean lends arrives as a reference. An element that Lean lends arrives as
//! `impl Borrow<T>`: a reference where the element is an object, and the value itself where
//! it is a number, which Lean never lends.

use crate::Nat;
use std::borrow::Borrow;
use std::collections::hash_map::RandomState;
use std::sync::OnceLock;

/// The place that `index` names in a collection, if a collection can have one.
fn place(index: &Nat) -> Option<usize> {
    u64::try_from(index).ok().and_then(|index| usize::try_from(index).ok())
}

/// A number of elements as Lean counts it.
fn count(elements: usize) -> Nat {
    Nat::from(elements as u64)
}

/// The hash keys of every map and set that is born in Lean.
///
/// Lean takes any two empty maps of one type for one value, so they have to behave as one:
/// after the same insertions, list the same entries in the same order. The standard library
/// gives every new map hash keys of its own, and the order of a listing depends on them, so
/// two maps it made would not. Every empty map and set is therefore made with these keys,
/// which are drawn once for the process. A map that comes in from Rust keeps the keys it has;
/// it is an argument, of which Lean assumes nothing.
fn hash_keys() -> RandomState {
    static KEYS: OnceLock<RandomState> = OnceLock::new();
    KEYS.get_or_init(RandomState::new).clone()
}

/// `Vec<T>`, whose model is the array of its elements.
pub mod vec {
    use super::{count, place, Borrow, Nat};

    pub fn empty<T>() -> Vec<T> {
        Vec::new()
    }

    pub fn push<T>(mut vec: Vec<T>, element: T) -> Vec<T> {
        vec.push(element);
        vec
    }

    pub fn pop<T>(mut vec: Vec<T>) -> Vec<T> {
        vec.pop();
        vec
    }

    pub fn back<T: Clone>(vec: &Vec<T>) -> Option<T> {
        vec.last().cloned()
    }

    pub fn size<T>(vec: &Vec<T>) -> Nat {
        count(vec.len())
    }

    pub fn get<T: Clone>(vec: &Vec<T>, index: &Nat) -> Option<T> {
        vec.get(place(index)?).cloned()
    }

    /// The element at `index`, or `fallback`, which is copied only if it is the answer.
    pub fn get_or<T: Clone>(vec: &Vec<T>, index: &Nat, fallback: impl Borrow<T>) -> T {
        match place(index).and_then(|index| vec.get(index)) {
            Some(element) => element.clone(),
            None => fallback.borrow().clone(),
        }
    }

    /// The element at `index`, which Lean has a proof is there.
    pub fn index<T: Clone>(vec: &Vec<T>, index: &Nat) -> T {
        place(index).and_then(|index| vec.get(index)).expect("inlean: an index Lean proved to be in range is not").clone()
    }

    pub fn set<T>(mut vec: Vec<T>, index: &Nat, element: T) -> Vec<T> {
        if let Some(slot) = place(index).and_then(|index| vec.get_mut(index)) {
            *slot = element;
        }
        vec
    }

    pub fn truncate<T>(mut vec: Vec<T>, length: &Nat) -> Vec<T> {
        // A length that is not a `usize` is more than any `Vec` holds.
        if let Some(length) = place(length) {
            vec.truncate(length);
        }
        vec
    }

    pub fn append<T: Clone>(mut vec: Vec<T>, other: &Vec<T>) -> Vec<T> {
        vec.extend_from_slice(other);
        vec
    }

    pub fn reverse<T>(mut vec: Vec<T>) -> Vec<T> {
        vec.reverse();
        vec
    }

    /// A Lean array crosses as a `Vec`, so both directions are the value itself: what
    /// converts each element is the conversion of the array.
    pub fn to_array<T>(vec: Vec<T>) -> Vec<T> {
        vec
    }

    pub fn of_array<T>(array: Vec<T>) -> Vec<T> {
        array
    }
}

/// `VecDeque<T>`, whose model is the array of its elements from front to back.
pub mod vec_deque {
    use super::{count, place, Borrow, Nat};
    use std::collections::VecDeque;

    pub fn empty<T>() -> VecDeque<T> {
        VecDeque::new()
    }

    pub fn push_back<T>(mut deque: VecDeque<T>, element: T) -> VecDeque<T> {
        deque.push_back(element);
        deque
    }

    pub fn push_front<T>(mut deque: VecDeque<T>, element: T) -> VecDeque<T> {
        deque.push_front(element);
        deque
    }

    pub fn pop_back<T>(mut deque: VecDeque<T>) -> VecDeque<T> {
        deque.pop_back();
        deque
    }

    pub fn pop_front<T>(mut deque: VecDeque<T>) -> VecDeque<T> {
        deque.pop_front();
        deque
    }

    pub fn front<T: Clone>(deque: &VecDeque<T>) -> Option<T> {
        deque.front().cloned()
    }

    pub fn back<T: Clone>(deque: &VecDeque<T>) -> Option<T> {
        deque.back().cloned()
    }

    pub fn size<T>(deque: &VecDeque<T>) -> Nat {
        count(deque.len())
    }

    pub fn get<T: Clone>(deque: &VecDeque<T>, index: &Nat) -> Option<T> {
        deque.get(place(index)?).cloned()
    }

    pub fn get_or<T: Clone>(deque: &VecDeque<T>, index: &Nat, fallback: impl Borrow<T>) -> T {
        match place(index).and_then(|index| deque.get(index)) {
            Some(element) => element.clone(),
            None => fallback.borrow().clone(),
        }
    }

    pub fn to_array<T>(deque: VecDeque<T>) -> Vec<T> {
        deque.into()
    }

    pub fn of_array<T>(array: Vec<T>) -> VecDeque<T> {
        array.into()
    }
}

/// `HashMap<K, V>`, whose model is what it holds and the shape its order depends on.
///
/// Nothing here may let two maps that Lean takes for one value behave differently. So every
/// empty map has the same hash keys, and `to_array`, `keys` and `values` list in the one
/// order the map has, which a clone keeps.
pub mod hash_map {
    use super::{count, hash_keys, Borrow, Nat};
    use std::collections::HashMap;
    use std::hash::Hash;

    pub fn empty<K, V>() -> HashMap<K, V> {
        HashMap::with_hasher(hash_keys())
    }

    pub fn insert<K: Eq + Hash, V>(mut map: HashMap<K, V>, key: K, value: V) -> HashMap<K, V> {
        map.insert(key, value);
        map
    }

    pub fn erase<K: Eq + Hash, V>(mut map: HashMap<K, V>, key: impl Borrow<K>) -> HashMap<K, V> {
        let key: &K = key.borrow();
        map.remove(key);
        map
    }

    pub fn get<K: Eq + Hash, V: Clone>(map: &HashMap<K, V>, key: impl Borrow<K>) -> Option<V> {
        let key: &K = key.borrow();
        map.get(key).cloned()
    }

    /// What `key` is mapped to, or `fallback`, which is copied only if it is the answer.
    pub fn get_or<K: Eq + Hash, V: Clone>(map: &HashMap<K, V>, key: impl Borrow<K>, fallback: impl Borrow<V>) -> V {
        let key: &K = key.borrow();
        match map.get(key) {
            Some(value) => value.clone(),
            None => fallback.borrow().clone(),
        }
    }

    pub fn contains<K: Eq + Hash, V>(map: &HashMap<K, V>, key: impl Borrow<K>) -> bool {
        let key: &K = key.borrow();
        map.contains_key(key)
    }

    pub fn size<K, V>(map: &HashMap<K, V>) -> Nat {
        count(map.len())
    }

    pub fn to_array<K, V>(map: HashMap<K, V>) -> Vec<(K, V)> {
        map.into_iter().collect()
    }

    pub fn keys<K: Clone, V>(map: &HashMap<K, V>) -> Vec<K> {
        map.keys().cloned().collect()
    }

    pub fn values<K, V: Clone>(map: &HashMap<K, V>) -> Vec<V> {
        map.values().cloned().collect()
    }
}

/// `HashSet<K>`, whose model is what it holds and the shape its order depends on. What
/// [`hash_map`] says of maps holds here.
pub mod hash_set {
    use super::{count, hash_keys, Borrow, Nat};
    use std::collections::HashSet;
    use std::hash::Hash;

    pub fn empty<K>() -> HashSet<K> {
        HashSet::with_hasher(hash_keys())
    }

    pub fn insert<K: Eq + Hash>(mut set: HashSet<K>, key: K) -> HashSet<K> {
        set.insert(key);
        set
    }

    pub fn erase<K: Eq + Hash>(mut set: HashSet<K>, key: impl Borrow<K>) -> HashSet<K> {
        let key: &K = key.borrow();
        set.remove(key);
        set
    }

    pub fn contains<K: Eq + Hash>(set: &HashSet<K>, key: impl Borrow<K>) -> bool {
        let key: &K = key.borrow();
        set.contains(key)
    }

    pub fn size<K>(set: &HashSet<K>) -> Nat {
        count(set.len())
    }

    pub fn to_array<K>(set: HashSet<K>) -> Vec<K> {
        set.into_iter().collect()
    }
}

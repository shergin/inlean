//! The Rust functions behind the collections of inlean's Lean library, each against the same
//! operation of the standard collection done directly, with indexes past the end and past what
//! a `usize` holds.
//!
//! And the properties of the standard library that the model of a hash map rests on, which its
//! documentation does not promise: a clone of a `HashMap` or `HashSet` lists its entries in the
//! same order as the original, now and after the same further insertions and removals; and
//! `keys`, `values` and `into_iter` list in one order. The standard library clones a table of
//! `Copy` entries by copying it whole and one of other entries entry by entry, so both kinds are
//! checked. If a release of the standard library broke one of these, these tests would fail.

use inlean_runtime::collections::{hash_map, hash_set, vec, vec_deque};
use inlean_runtime::Nat;
use std::collections::{HashMap, HashSet, VecDeque};
use std::hash::Hash;

/// A small deterministic generator (xorshift), so that every run checks the same cases.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn n(value: u64) -> Nat {
    Nat::from(value)
}

/// Indexes worth trying on a collection of `len` elements: inside, at the end, past it, at the
/// largest `usize`, and above it.
fn indexes(len: usize) -> Vec<Nat> {
    let mut out: Vec<Nat> = (0..len as u64 + 2).map(n).collect();
    out.push(n(usize::MAX as u64));
    out.push(n(u64::MAX));
    out.push(Nat::from_limbs(&[0, 1]));
    out.push(Nat::from_limbs(&[3, 7, 1]));
    out
}

/// The place an index names in a Rust collection, if it can name one.
fn place(index: &Nat) -> Option<usize> {
    u64::try_from(index).ok().and_then(|i| usize::try_from(i).ok())
}

fn strings(words: &[&str]) -> Vec<String> {
    words.iter().map(|w| w.to_string()).collect()
}

#[test]
fn vec_against_the_standard_vec() {
    for items in [strings(&[]), strings(&["a"]), strings(&["a", "b", "c", "b"])] {
        assert_eq!(vec::empty::<String>(), Vec::<String>::new());
        let mut pushed = items.clone();
        pushed.push("z".to_owned());
        assert_eq!(vec::push(items.clone(), "z".to_owned()), pushed);
        let mut popped = items.clone();
        popped.pop();
        assert_eq!(vec::pop(items.clone()), popped);
        assert_eq!(vec::back(&items), items.last().cloned());
        assert_eq!(vec::size(&items), n(items.len() as u64));
        for i in indexes(items.len()) {
            let at = place(&i).and_then(|p| items.get(p)).cloned();
            assert_eq!(vec::get(&items, &i), at, "get {i}");
            if let Some(element) = &at {
                assert_eq!(&vec::index(&items, &i), element, "index {i}");
            }
            let fallback = "fallback".to_owned();
            assert_eq!(vec::get_or(&items, &i, &fallback), at.clone().unwrap_or(fallback.clone()), "get_or {i}");
            let mut set = items.clone();
            if let Some(slot) = place(&i).and_then(|p| set.get_mut(p)) {
                *slot = "set".to_owned();
            }
            assert_eq!(vec::set(items.clone(), &i, "set".to_owned()), set, "set {i}");
            let mut truncated = items.clone();
            truncated.truncate(place(&i).unwrap_or(usize::MAX));
            assert_eq!(vec::truncate(items.clone(), &i), truncated, "truncate {i}");
        }
        let other = strings(&["x", "y"]);
        assert_eq!(vec::append(items.clone(), &other), [items.clone(), other.clone()].concat());
        assert_eq!(vec::append(other.clone(), &items), [other.clone(), items.clone()].concat());
        let mut reversed = items.clone();
        reversed.reverse();
        assert_eq!(vec::reverse(items.clone()), reversed);
        assert_eq!(vec::to_array(items.clone()), items);
        assert_eq!(vec::of_array(items.clone()), items);
    }
}

/// The functions that take a `Vec` by value change it in place: the buffer is the same.
#[test]
fn vec_functions_change_in_place() {
    let mut items: Vec<u64> = Vec::with_capacity(16);
    items.extend([1, 2, 3]);
    let buffer = items.as_ptr();
    let items = vec::push(items, 4);
    let items = vec::set(items, &n(0), 9);
    let items = vec::pop(items);
    let items = vec::reverse(items);
    let items = vec::truncate(items, &n(2));
    let items = vec::append(items, &vec![5, 6]);
    assert_eq!(items, vec![3, 2, 5, 6]);
    assert_eq!(items.as_ptr(), buffer);
    assert_eq!(items.capacity(), 16);
}

#[test]
fn vec_deque_against_the_standard_deque() {
    for items in [vec![], vec![1u64], vec![1, 2, 3, 4]] {
        // A deque whose elements wrap around the end of its buffer.
        let mut deque: VecDeque<u64> = VecDeque::with_capacity(4);
        deque.extend([0, 0]);
        deque.extend(items.iter().copied());
        deque.pop_front();
        deque.pop_front();
        assert_eq!(deque, items.iter().copied().collect::<VecDeque<_>>());
        assert_eq!(vec_deque::empty::<u64>(), VecDeque::<u64>::new());
        let mut expected = deque.clone();
        expected.push_back(7);
        assert_eq!(vec_deque::push_back(deque.clone(), 7), expected);
        let mut expected = deque.clone();
        expected.push_front(7);
        assert_eq!(vec_deque::push_front(deque.clone(), 7), expected);
        let mut expected = deque.clone();
        expected.pop_back();
        assert_eq!(vec_deque::pop_back(deque.clone()), expected);
        let mut expected = deque.clone();
        expected.pop_front();
        assert_eq!(vec_deque::pop_front(deque.clone()), expected);
        assert_eq!(vec_deque::front(&deque), deque.front().copied());
        assert_eq!(vec_deque::back(&deque), deque.back().copied());
        assert_eq!(vec_deque::size(&deque), n(deque.len() as u64));
        for i in indexes(deque.len()) {
            assert_eq!(vec_deque::get(&deque, &i), place(&i).and_then(|p| deque.get(p)).copied(), "get {i}");
            assert_eq!(vec_deque::get_or(&deque, &i, 99), place(&i).and_then(|p| deque.get(p)).copied().unwrap_or(99), "get_or {i}");
        }
        assert_eq!(vec_deque::to_array(deque.clone()), deque.iter().copied().collect::<Vec<_>>());
        assert_eq!(vec_deque::to_array(deque.clone()), items);
        assert_eq!(vec_deque::of_array(items.clone()), deque);
    }
}

#[test]
fn hash_map_against_the_standard_map() {
    let mut rng = Rng(0x2545_f491_4f6c_dd1d);
    let mut map: HashMap<String, u64> = hash_map::empty();
    assert!(map.is_empty());
    let mut reference: HashMap<String, u64> = HashMap::new();
    for _ in 0..2000 {
        let key = format!("k{}", rng.below(64));
        match rng.below(3) {
            0 => {
                reference.remove(&key);
                // A key lent as a reference, as Lean lends a string.
                map = hash_map::erase(map, &key);
            }
            _ => {
                let value = rng.next();
                reference.insert(key.clone(), value);
                map = hash_map::insert(map, key, value);
            }
        }
        let probe = format!("k{}", rng.below(80));
        assert_eq!(hash_map::get(&map, &probe), reference.get(&probe).copied());
        assert_eq!(hash_map::contains(&map, &probe), reference.contains_key(&probe));
        assert_eq!(hash_map::get_or(&map, &probe, 7), reference.get(&probe).copied().unwrap_or(7));
        assert_eq!(hash_map::size(&map), n(reference.len() as u64));
    }
    assert_eq!(map, reference);
    // A key given by value, as Lean gives a number.
    let numbers: HashMap<u32, String> = hash_map::insert(hash_map::empty(), 3, "three".to_owned());
    assert_eq!(hash_map::get(&numbers, 3), Some("three".to_owned()));
    assert_eq!(hash_map::get(&numbers, 4), None);
    let fallback = "none".to_owned();
    assert_eq!(hash_map::get_or(&numbers, 3, &fallback), "three");
    assert_eq!(hash_map::get_or(&numbers, 4, &fallback), "none");
    assert!(hash_map::contains(&numbers, 3));
    assert!(hash_map::erase(numbers, 3).is_empty());
}

#[test]
fn hash_set_against_the_standard_set() {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let mut set: HashSet<u64> = hash_set::empty();
    let mut reference: HashSet<u64> = HashSet::new();
    for _ in 0..2000 {
        let key = rng.below(64);
        if rng.below(3) == 0 {
            reference.remove(&key);
            set = hash_set::erase(set, key);
        } else {
            reference.insert(key);
            set = hash_set::insert(set, key);
        }
        let probe = rng.below(80);
        assert_eq!(hash_set::contains(&set, probe), reference.contains(&probe));
        assert_eq!(hash_set::size(&set), n(reference.len() as u64));
    }
    assert_eq!(set, reference);
    let words: HashSet<String> = hash_set::insert(hash_set::empty(), "a".to_owned());
    assert!(hash_set::contains(&words, &"a".to_owned()));
    assert!(hash_set::erase(words, &"a".to_owned()).is_empty());
}

/// `to_array`, `keys` and `values` list in the one order the map has, which `into_iter` and
/// `iter` give; `to_array` of a set lists as `iter` does.
fn listings_agree<K: Clone + Eq + Hash + std::fmt::Debug, V: Clone + PartialEq + std::fmt::Debug>(map: &HashMap<K, V>) {
    let listed: Vec<(K, V)> = map.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
    let keys = hash_map::keys(map);
    let values = hash_map::values(map);
    assert_eq!(keys, listed.iter().map(|e| e.0.clone()).collect::<Vec<_>>());
    assert_eq!(values, listed.iter().map(|e| e.1.clone()).collect::<Vec<_>>());
    // `to_array` consumes the map; it lists as `keys` and `values` did before.
    let entries = hash_map::to_array(map.clone());
    assert_eq!(entries, listed);
    assert_eq!(entries, map.clone().into_iter().collect::<Vec<_>>());
    assert_eq!(entries.iter().map(|e| e.0.clone()).collect::<Vec<_>>(), keys);
    assert_eq!(entries.into_iter().map(|e| e.1).collect::<Vec<_>>(), values);
}

#[test]
fn listings_are_in_one_order() {
    let mut rng = Rng(7);
    for round in 0..50 {
        let mut words: HashMap<String, u64> = HashMap::new();
        let mut numbers: HashMap<u64, u64> = HashMap::new();
        let mut word_set: HashSet<String> = HashSet::new();
        let mut number_set: HashSet<u64> = HashSet::new();
        for _ in 0..rng.below(200) {
            let k = rng.below(150);
            if rng.below(4) == 0 {
                words.remove(&format!("w{k}"));
                numbers.remove(&k);
                word_set.remove(&format!("w{k}"));
                number_set.remove(&k);
            } else {
                words.insert(format!("w{k}"), round);
                numbers.insert(k, k * 3);
                word_set.insert(format!("w{k}"));
                number_set.insert(k);
            }
        }
        listings_agree(&words);
        listings_agree(&numbers);
        assert_eq!(hash_set::to_array(word_set.clone()), word_set.iter().cloned().collect::<Vec<_>>());
        assert_eq!(hash_set::to_array(number_set.clone()), number_set.iter().copied().collect::<Vec<_>>());
    }
}

/// What the model of a hash table is checked against: a table, built by `insert` and `remove`
/// on keys of `K` and values of `u64`. `HashSet<K>` is a `HashMap<K, ()>` underneath, and is
/// checked through its own type.
trait Table: Clone {
    fn put(&mut self, k: u64, v: u64);
    fn remove(&mut self, k: u64);
    /// The entries in the order the table lists them.
    fn listing(&self) -> Vec<(String, u64)>;
}

impl Table for HashMap<String, u64> {
    fn put(&mut self, k: u64, v: u64) {
        self.insert(format!("k{k}"), v);
    }
    fn remove(&mut self, k: u64) {
        HashMap::remove(self, &format!("k{k}"));
    }
    fn listing(&self) -> Vec<(String, u64)> {
        self.iter().map(|(k, v)| (k.clone(), *v)).collect()
    }
}

impl Table for HashMap<u64, u64> {
    fn put(&mut self, k: u64, v: u64) {
        self.insert(k, v);
    }
    fn remove(&mut self, k: u64) {
        HashMap::remove(self, &k);
    }
    fn listing(&self) -> Vec<(String, u64)> {
        self.iter().map(|(k, v)| (k.to_string(), *v)).collect()
    }
}

impl Table for HashSet<String> {
    fn put(&mut self, k: u64, _v: u64) {
        self.insert(format!("k{k}"));
    }
    fn remove(&mut self, k: u64) {
        HashSet::remove(self, &format!("k{k}"));
    }
    fn listing(&self) -> Vec<(String, u64)> {
        self.iter().map(|k| (k.clone(), 0)).collect()
    }
}

impl Table for HashSet<u64> {
    fn put(&mut self, k: u64, _v: u64) {
        self.insert(k);
    }
    fn remove(&mut self, k: u64) {
        HashSet::remove(self, &k);
    }
    fn listing(&self) -> Vec<(String, u64)> {
        self.iter().map(|k| (k.to_string(), 0)).collect()
    }
}

/// Over many tables built by random insertions and removals (which leave tombstones), a clone
/// lists like the original, and the two stay in step through the same further changes.
fn clones_keep_the_order<T: Table>(empty: impl Fn() -> T, seed: u64) {
    let mut rng = Rng(seed);
    let mut steps = 0;
    for round in 0..300 {
        let mut table = empty();
        for _ in 0..rng.below(300) {
            let (k, remove, v) = (rng.below(200), rng.below(4) == 0, rng.next());
            if remove {
                table.remove(k);
            } else {
                table.put(k, v);
            }
        }
        let mut copy = table.clone();
        assert_eq!(table.listing(), copy.listing(), "round {round}: a clone lists differently");
        for _ in 0..rng.below(300) {
            let (k, remove, v) = (rng.below(400), rng.below(4) == 0, rng.next());
            if remove {
                table.remove(k);
                copy.remove(k);
            } else {
                table.put(k, v);
                copy.put(k, v);
            }
            assert_eq!(table.listing(), copy.listing(), "round {round}: a clone diverges after a change");
            steps += 1;
        }
    }
    assert!(steps > 10_000, "{steps} steps");
}

#[test]
fn a_clone_of_a_map_with_string_keys_keeps_the_order() {
    clones_keep_the_order(HashMap::<String, u64>::new, 0x9e37_79b9_7f4a_7c15);
}

#[test]
fn a_clone_of_a_map_with_integer_keys_keeps_the_order() {
    clones_keep_the_order(HashMap::<u64, u64>::new, 0x0123_4567_89ab_cdef);
}

#[test]
fn a_clone_of_a_set_of_strings_keeps_the_order() {
    clones_keep_the_order(HashSet::<String>::new, 0x5555_aaaa_1234_9876);
}

#[test]
fn a_clone_of_a_set_of_integers_keeps_the_order() {
    clones_keep_the_order(HashSet::<u64>::new, 0xdead_beef_cafe_f00d);
}

/// Every table born in Lean is a clone of one kept empty table. Two clones of one empty table
/// given the same insertions list alike. (Two tables that `HashMap::new` makes apart usually
/// do not, as each draws hash keys of its own; that is not asserted, since it is only usual.)
#[test]
fn clones_of_one_empty_table_list_alike() {
    let empty: HashMap<u64, u64> = hash_map::empty();
    let (mut a, mut b) = (empty.clone(), empty.clone());
    let words: HashSet<String> = hash_set::empty();
    let (mut c, mut d) = (words.clone(), words.clone());
    for i in 0..200u64 {
        a = hash_map::insert(a, i, i);
        b = hash_map::insert(b, i, i);
        c = hash_set::insert(c, format!("w{i}"));
        d = hash_set::insert(d, format!("w{i}"));
        if i % 3 == 0 {
            a = hash_map::erase(a, i / 2);
            b = hash_map::erase(b, i / 2);
            c = hash_set::erase(c, &format!("w{}", i / 2));
            d = hash_set::erase(d, &format!("w{}", i / 2));
        }
        assert_eq!(hash_map::keys(&a), hash_map::keys(&b));
        assert_eq!(c.iter().collect::<Vec<_>>(), d.iter().collect::<Vec<_>>());
    }
    assert_eq!(hash_map::to_array(a), hash_map::to_array(b));
    assert_eq!(hash_set::to_array(c), hash_set::to_array(d));
}

/// Lean takes any two empty tables of one type for one value, so two calls of `empty` give
/// tables that list the same insertions in the same order: they share hash keys drawn once.
#[test]
fn two_empty_tables_list_alike() {
    for n in [8u64, 64, 1000] {
        let (mut a, mut b): (HashMap<u64, u64>, HashMap<u64, u64>) = (hash_map::empty(), hash_map::empty());
        let (mut c, mut d): (HashSet<String>, HashSet<String>) = (hash_set::empty(), hash_set::empty());
        let (mut e, mut f): (HashMap<String, u64>, HashMap<String, u64>) = (hash_map::empty(), hash_map::empty());
        for i in 0..n {
            a = hash_map::insert(a, i, i);
            e = hash_map::insert(e, format!("k{i}"), i);
            c = hash_set::insert(c, format!("w{i}"));
            if i % 5 == 0 {
                a = hash_map::erase(a, i / 2);
            }
        }
        // The other table gets the same insertions, in the same order, later.
        for i in 0..n {
            b = hash_map::insert(b, i, i);
            f = hash_map::insert(f, format!("k{i}"), i);
            d = hash_set::insert(d, format!("w{i}"));
            if i % 5 == 0 {
                b = hash_map::erase(b, i / 2);
            }
        }
        assert_eq!(hash_map::to_array(a), hash_map::to_array(b), "{n}");
        assert_eq!(hash_map::to_array(e), hash_map::to_array(f), "{n}");
        assert_eq!(hash_set::to_array(c), hash_set::to_array(d), "{n}");
    }
}

/// A table born in another thread has the same hash keys.
#[test]
fn an_empty_table_of_another_thread_lists_alike() {
    let fill = || {
        let mut m: HashMap<u64, u64> = hash_map::empty();
        for i in 0..300 {
            m = hash_map::insert(m, i, i);
        }
        hash_map::keys(&m)
    };
    let here = fill();
    let there = std::thread::spawn(fill).join().unwrap();
    assert_eq!(here, there);
}

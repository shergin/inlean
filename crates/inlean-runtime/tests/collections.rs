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
//!
//! Under Miri the random scripts and the tables are shorter (see `count`): at full size the file
//! did not finish in 55 minutes there. Every test and every kind of operation still runs. With
//! Miri's isolation the hash keys come from its seeded generator, the same in every run, but
//! each `RandomState` still gets keys of its own, so the tests of hash keys keep their meaning.

use inlean_runtime::collections::{hash_map, hash_set, vec, vec_deque, Slot};
use inlean_runtime::Nat;
use std::collections::{HashMap, HashSet, VecDeque};
use std::hash::Hash;
use std::sync::Arc;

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

/// How many times a loop runs, or how large a script or table grows: `full` normally, and
/// `miri` under Miri, which runs this code thousands of times slower and checks every access
/// as it goes, so a short script finds there what a long one would.
const fn count(full: u64, miri: u64) -> u64 {
    if cfg!(miri) {
        miri
    } else {
        full
    }
}

fn n(value: u64) -> Nat {
    Nat::from(value)
}

/// Half the numbers a `usize` holds: the first that a `Nat` does not keep in the pointer bits.
const HALF: usize = isize::MAX as usize + 1;

/// Indexes worth trying on a collection of `len` elements: inside, at the end, past it, on both
/// sides of what the pointer bits hold, at the largest `usize`, and above it, where the low limb
/// alone would be a place in the collection.
fn indexes(len: usize) -> Vec<Nat> {
    let mut out: Vec<Nat> = (0..len as u64 + 2).map(n).collect();
    out.extend([HALF - 1, HALF, HALF + 1, usize::MAX].map(|i| n(i as u64)));
    out.push(n(u64::MAX));
    out.push(Nat::from_limbs(&[0, 1]));
    out.push(Nat::from_limbs(&[1, 1]));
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

/// Each function of `vec` against the standard `Vec`, with the collection held as `S`.
fn vec_checks<S: Slot<Vec<String>>>(wrap: impl Fn(Vec<String>) -> S) {
    for items in [strings(&[]), strings(&["a"]), strings(&["a", "b", "c", "b"])] {
        let held = wrap(items.clone());
        assert_eq!(vec::empty::<S, String>().into_inner(), Vec::<String>::new());
        let mut pushed = items.clone();
        pushed.push("z".to_owned());
        assert_eq!(vec::push(wrap(items.clone()), "z".to_owned()).into_inner(), pushed);
        let mut popped = items.clone();
        popped.pop();
        assert_eq!(vec::pop(wrap(items.clone())).into_inner(), popped);
        assert_eq!(vec::back(&held), items.last().cloned());
        assert_eq!(vec::size(&held), n(items.len() as u64));
        for i in indexes(items.len()) {
            let at = place(&i).and_then(|p| items.get(p)).cloned();
            assert_eq!(vec::get(&held, &i), at, "get {i}");
            if let Some(element) = &at {
                assert_eq!(&vec::index(&held, &i), element, "index {i}");
            }
            let fallback = "fallback".to_owned();
            assert_eq!(vec::get_or(&held, &i, &fallback), at.clone().unwrap_or(fallback.clone()), "get_or {i}");
            let mut set = items.clone();
            if let Some(slot) = place(&i).and_then(|p| set.get_mut(p)) {
                *slot = "set".to_owned();
            }
            assert_eq!(vec::set(wrap(items.clone()), &i, "set".to_owned()).into_inner(), set, "set {i}");
            let mut truncated = items.clone();
            truncated.truncate(place(&i).unwrap_or(usize::MAX));
            assert_eq!(vec::truncate(wrap(items.clone()), &i).into_inner(), truncated, "truncate {i}");
        }
        let other = strings(&["x", "y"]);
        assert_eq!(vec::append(wrap(items.clone()), &wrap(other.clone())).into_inner(), [items.clone(), other.clone()].concat());
        assert_eq!(vec::append(wrap(other.clone()), &wrap(items.clone())).into_inner(), [other.clone(), items.clone()].concat());
        let mut reversed = items.clone();
        reversed.reverse();
        assert_eq!(vec::reverse(wrap(items.clone())).into_inner(), reversed);
        assert_eq!(vec::to_array(wrap(items.clone())), items);
        assert_eq!(vec::of_array::<S, String>(items.clone()).into_inner(), items);
    }
}

#[test]
fn vec_against_the_standard_vec() {
    vec_checks(|v| v);
}

#[test]
fn vec_in_an_arc_against_the_standard_vec() {
    vec_checks(Arc::new);
}

/// A `Vec` of elements without a size can have a place for every index below `usize::MAX`, also for
/// those that a `Nat` holds in an object of its own.
fn vec_of_units_checks<S: Slot<Vec<()>>>(wrap: impl Fn(Vec<()>) -> S) {
    for len in [HALF - 1, HALF, HALF + 1, usize::MAX] {
        let held = wrap(vec![(); len]);
        assert_eq!(vec::size(&held), n(len as u64));
        for i in [0, 1, HALF - 2, HALF - 1, HALF, HALF + 1, usize::MAX - 1, usize::MAX] {
            let there = i < len;
            let i = n(i as u64);
            assert_eq!(vec::get(&held, &i), there.then_some(()), "get {i} of {len}");
            assert_eq!(vec::set(wrap(vec![(); len]), &i, ()).into_inner().len(), len, "set {i} of {len}");
            let kept = vec::truncate(wrap(vec![(); len]), &i).into_inner().len();
            assert_eq!(n(kept as u64), if there { i.clone() } else { n(len as u64) }, "truncate {i} of {len}");
            if there {
                vec::index(&held, &i);
            }
        }
        // One more than a `usize` holds: 2^64 on a 64-bit machine, whose low limb is 0.
        let above = Nat::from(usize::MAX as u128 + 1);
        assert_eq!(vec::get(&held, &above), None);
        assert_eq!(vec::set(wrap(vec![(); len]), &above, ()).into_inner().len(), len);
        assert_eq!(vec::truncate(wrap(vec![(); len]), &above).into_inner().len(), len);
    }
}

#[test]
fn a_vec_of_units_with_more_elements_than_pointer_bits() {
    vec_of_units_checks(|v| v);
    vec_of_units_checks(Arc::new);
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

/// Each function of `vec_deque` against the standard `VecDeque`, with the deque held as `S`.
fn vec_deque_checks<S: Slot<VecDeque<u64>>>(wrap: impl Fn(VecDeque<u64>) -> S) {
    for items in [vec![], vec![1u64], vec![1, 2, 3, 4]] {
        // A deque whose elements wrap around the end of its buffer.
        let mut deque: VecDeque<u64> = VecDeque::with_capacity(4);
        deque.extend([0, 0]);
        deque.extend(items.iter().copied());
        deque.pop_front();
        deque.pop_front();
        assert_eq!(deque, items.iter().copied().collect::<VecDeque<_>>());
        let held = wrap(deque.clone());
        assert_eq!(vec_deque::empty::<S, u64>().into_inner(), VecDeque::<u64>::new());
        let mut expected = deque.clone();
        expected.push_back(7);
        assert_eq!(vec_deque::push_back(wrap(deque.clone()), 7).into_inner(), expected);
        let mut expected = deque.clone();
        expected.push_front(7);
        assert_eq!(vec_deque::push_front(wrap(deque.clone()), 7).into_inner(), expected);
        let mut expected = deque.clone();
        expected.pop_back();
        assert_eq!(vec_deque::pop_back(wrap(deque.clone())).into_inner(), expected);
        let mut expected = deque.clone();
        expected.pop_front();
        assert_eq!(vec_deque::pop_front(wrap(deque.clone())).into_inner(), expected);
        assert_eq!(vec_deque::front(&held), deque.front().copied());
        assert_eq!(vec_deque::back(&held), deque.back().copied());
        assert_eq!(vec_deque::size(&held), n(deque.len() as u64));
        for i in indexes(deque.len()) {
            assert_eq!(vec_deque::get(&held, &i), place(&i).and_then(|p| deque.get(p)).copied(), "get {i}");
            assert_eq!(vec_deque::get_or(&held, &i, 99), place(&i).and_then(|p| deque.get(p)).copied().unwrap_or(99), "get_or {i}");
        }
        assert_eq!(vec_deque::to_array(wrap(deque.clone())), deque.iter().copied().collect::<Vec<_>>());
        assert_eq!(vec_deque::to_array(wrap(deque.clone())), items);
        assert_eq!(vec_deque::of_array::<S, u64>(items.clone()).into_inner(), deque);
    }
}

#[test]
fn vec_deque_against_the_standard_deque() {
    vec_deque_checks(|d| d);
}

#[test]
fn vec_deque_in_an_arc_against_the_standard_deque() {
    vec_deque_checks(Arc::new);
}

/// Each function of `hash_map` against the standard `HashMap` over a random script, with the
/// map held as `S`.
fn hash_map_checks<S: Slot<HashMap<String, u64>>, N: Slot<HashMap<u32, String>>>() {
    let mut rng = Rng(0x2545_f491_4f6c_dd1d);
    let mut map: S = hash_map::empty();
    assert!(map.inner().is_empty());
    let mut reference: HashMap<String, u64> = HashMap::new();
    for _ in 0..count(2000, 200) {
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
    let listed: Vec<(String, u64)> = map.inner().iter().map(|(k, v)| (k.clone(), *v)).collect();
    assert_eq!(hash_map::keys(&map), listed.iter().map(|e| e.0.clone()).collect::<Vec<_>>());
    assert_eq!(hash_map::values(&map), listed.iter().map(|e| e.1).collect::<Vec<_>>());
    let map = map.into_inner();
    assert_eq!(map, reference);
    assert_eq!(hash_map::to_array(S::of(map.clone())), listed);
    // A key given by value, as Lean gives a number.
    let numbers: N = hash_map::insert(hash_map::empty(), 3, "three".to_owned());
    assert_eq!(hash_map::get(&numbers, 3), Some("three".to_owned()));
    assert_eq!(hash_map::get(&numbers, 4), None);
    let fallback = "none".to_owned();
    assert_eq!(hash_map::get_or(&numbers, 3, &fallback), "three");
    assert_eq!(hash_map::get_or(&numbers, 4, &fallback), "none");
    assert!(hash_map::contains(&numbers, 3));
    assert!(hash_map::erase(numbers, 3).inner().is_empty());
}

#[test]
fn hash_map_against_the_standard_map() {
    hash_map_checks::<HashMap<String, u64>, HashMap<u32, String>>();
}

#[test]
fn hash_map_in_an_arc_against_the_standard_map() {
    hash_map_checks::<Arc<HashMap<String, u64>>, Arc<HashMap<u32, String>>>();
}

/// Each function of `hash_set` against the standard `HashSet`, with the set held as `S`.
fn hash_set_checks<S: Slot<HashSet<u64>>, W: Slot<HashSet<String>>>() {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let mut set: S = hash_set::empty();
    let mut reference: HashSet<u64> = HashSet::new();
    for _ in 0..count(2000, 200) {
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
    let listed: Vec<u64> = set.inner().iter().copied().collect();
    let set = set.into_inner();
    assert_eq!(set, reference);
    assert_eq!(hash_set::to_array(S::of(set)), listed);
    let words: W = hash_set::insert(hash_set::empty(), "a".to_owned());
    assert!(hash_set::contains(&words, &"a".to_owned()));
    assert!(hash_set::erase(words, &"a".to_owned()).inner().is_empty());
}

#[test]
fn hash_set_against_the_standard_set() {
    hash_set_checks::<HashSet<u64>, HashSet<String>>();
}

#[test]
fn hash_set_in_an_arc_against_the_standard_set() {
    hash_set_checks::<Arc<HashSet<u64>>, Arc<HashSet<String>>>();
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
    for round in 0..count(50, 5) {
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
    // The most keys a table holds, and the most changes a script makes in each of its parts.
    let (keys, changes) = (count(200, 40), count(300, 60));
    let mut steps = 0;
    for round in 0..count(300, 8) {
        let mut table = empty();
        for _ in 0..rng.below(changes) {
            let (k, remove, v) = (rng.below(keys), rng.below(4) == 0, rng.next());
            if remove {
                table.remove(k);
            } else {
                table.put(k, v);
            }
        }
        let mut copy = table.clone();
        assert_eq!(table.listing(), copy.listing(), "round {round}: a clone lists differently");
        for _ in 0..rng.below(changes) {
            let (k, remove, v) = (rng.below(2 * keys), rng.below(4) == 0, rng.next());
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
    assert!(steps > count(10_000, 100), "{steps} steps");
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
    for i in 0..count(200, 60) {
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
    for n in [8, 64, count(1000, 200)] {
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

// A collection held in an `Arc` (`instantiate ... as Arc`): a change is made in place when the
// `Arc` is the only one, and on a copy of the holder's own when another holder shares it.

/// Every changing function on a unique `Arc` changes the collection in place.
#[test]
fn a_unique_arc_is_changed_in_place() {
    let mut v: Vec<u64> = Vec::with_capacity(16);
    v.extend([1, 2, 3]);
    let held = Arc::new(v);
    let at = Arc::as_ptr(&held);
    let buffer = held.as_ptr();
    let held = vec::push(held, 4);
    let held = vec::set(held, &n(0), 9);
    let held = vec::pop(held);
    let held = vec::reverse(held);
    let held = vec::truncate(held, &n(2));
    let held = vec::append(held, &Arc::new(vec![5, 6]));
    assert_eq!(*held, vec![3, 2, 5, 6]);
    assert_eq!((Arc::as_ptr(&held), held.as_ptr(), Arc::strong_count(&held)), (at, buffer, 1));
    let d = Arc::new(VecDeque::from([1u64, 2]));
    let at = Arc::as_ptr(&d);
    let d = vec_deque::pop_front(vec_deque::pop_back(vec_deque::push_front(vec_deque::push_back(d, 3), 0)));
    assert_eq!((*d).clone(), VecDeque::from([1, 2]));
    assert_eq!((Arc::as_ptr(&d), Arc::strong_count(&d)), (at, 1));
    let m: Arc<HashMap<String, u64>> = hash_map::empty();
    let at = Arc::as_ptr(&m);
    let m = hash_map::erase(hash_map::insert(hash_map::insert(m, "a".to_owned(), 1), "b".to_owned(), 2), &"a".to_owned());
    assert_eq!((Arc::as_ptr(&m), Arc::strong_count(&m), m.len()), (at, 1, 1));
    let s: Arc<HashSet<u64>> = hash_set::empty();
    let at = Arc::as_ptr(&s);
    let s = hash_set::erase(hash_set::insert(s, 1), 2);
    assert_eq!((Arc::as_ptr(&s), Arc::strong_count(&s), s.len()), (at, 1, 1));
}

/// A change to a shared `Arc` is made on a copy; the other holder's collection is untouched.
#[test]
fn a_shared_arc_is_copied_for_a_change() {
    let kept = Arc::new(vec![1u64, 2, 3]);
    let changed = vec::push(kept.clone(), 4);
    assert!(!Arc::ptr_eq(&kept, &changed));
    assert_eq!((&*kept, &*changed), (&vec![1, 2, 3], &vec![1, 2, 3, 4]));
    assert_eq!((Arc::strong_count(&kept), Arc::strong_count(&changed)), (1, 1));
    for change in [
        |v: Arc<Vec<u64>>| vec::set(v, &n(1), 9),
        |v: Arc<Vec<u64>>| vec::truncate(v, &n(1)),
        |v: Arc<Vec<u64>>| vec::pop(v),
        |v: Arc<Vec<u64>>| vec::reverse(v),
        |v: Arc<Vec<u64>>| vec::append(v, &Arc::new(vec![7])),
    ] {
        let changed = change(kept.clone());
        assert!(!Arc::ptr_eq(&kept, &changed));
        assert_eq!(*kept, vec![1, 2, 3]);
    }
    let kept = Arc::new(VecDeque::from([1u64, 2]));
    for change in [
        |d: Arc<VecDeque<u64>>| vec_deque::push_back(d, 3),
        |d: Arc<VecDeque<u64>>| vec_deque::push_front(d, 0),
        |d: Arc<VecDeque<u64>>| vec_deque::pop_back(d),
        |d: Arc<VecDeque<u64>>| vec_deque::pop_front(d),
    ] {
        let changed = change(kept.clone());
        assert!(!Arc::ptr_eq(&kept, &changed));
        assert_eq!(*kept, VecDeque::from([1, 2]));
    }
}

/// A change that cannot change anything does not copy a shared `Arc`: the same one comes back.
#[test]
fn a_change_of_nothing_does_not_copy_a_shared_arc() {
    let kept = Arc::new(vec![1u64, 2, 3]);
    for unchanged in [
        vec::set(kept.clone(), &n(3), 9),
        vec::set(kept.clone(), &n(HALF as u64), 9),
        vec::set(kept.clone(), &Nat::from_limbs(&[0, 1]), 9),
        vec::truncate(kept.clone(), &n(3)),
        vec::truncate(kept.clone(), &n(HALF as u64)),
        vec::truncate(kept.clone(), &n(u64::MAX)),
        vec::truncate(kept.clone(), &Nat::from_limbs(&[0, 1])),
        vec::append(kept.clone(), &Arc::new(vec![])),
    ] {
        assert!(Arc::ptr_eq(&kept, &unchanged));
    }
    let empty = Arc::new(VecDeque::<u64>::new());
    assert!(Arc::ptr_eq(&empty, &vec_deque::pop_back(empty.clone())));
    assert!(Arc::ptr_eq(&empty, &vec_deque::pop_front(empty.clone())));
    let empty: Arc<Vec<u64>> = Arc::new(vec![]);
    assert!(Arc::ptr_eq(&empty, &vec::pop(empty.clone())));
}

/// For a hash table every changing function on a shared `Arc` returns a copy, even one that
/// changes no entry: the copy lists in the original's order, and keeps in step with a plain
/// table given the same operations, which is the clone-order property through `Arc::make_mut`.
#[test]
fn a_shared_hash_table_is_always_copied_and_keeps_the_order() {
    let mut rng = Rng(0x1357_9bdf_2468_ace0);
    for _ in 0..count(100, 3) {
        let mut plain: HashMap<String, u64> = hash_map::empty();
        let mut plain_set: HashSet<u64> = hash_set::empty();
        for _ in 0..rng.below(200) {
            let k = rng.below(150);
            if rng.below(4) == 0 {
                plain = hash_map::erase(plain, &format!("k{k}"));
                plain_set = hash_set::erase(plain_set, k);
            } else {
                plain = hash_map::insert(plain, format!("k{k}"), k);
                plain_set = hash_set::insert(plain_set, k);
            }
        }
        let mut held = Arc::new(plain.clone());
        let mut held_set = Arc::new(plain_set.clone());
        assert!(held.iter().eq(plain.iter()) && held_set.iter().eq(plain_set.iter()));
        for _ in 0..count(100, 30) {
            let k = rng.below(300);
            let (other, other_set) = (held.clone(), held_set.clone());
            let before: Vec<(String, u64)> = other.iter().map(|(k, v)| (k.clone(), *v)).collect();
            if rng.below(3) == 0 {
                held = hash_map::erase(held, &format!("k{k}"));
                held_set = hash_set::erase(held_set, k);
                plain = hash_map::erase(plain, &format!("k{k}"));
                plain_set = hash_set::erase(plain_set, k);
            } else {
                held = hash_map::insert(held, format!("k{k}"), k);
                held_set = hash_set::insert(held_set, k);
                plain = hash_map::insert(plain, format!("k{k}"), k);
                plain_set = hash_set::insert(plain_set, k);
            }
            assert!(!Arc::ptr_eq(&held, &other) && !Arc::ptr_eq(&held_set, &other_set), "a copy, also for an absent key");
            assert!(other.iter().map(|(k, v)| (k.clone(), *v)).eq(before), "the other holder's map is untouched");
            assert!(held.iter().eq(plain.iter()), "the copy keeps in step with the plain map");
            assert!(held_set.iter().eq(plain_set.iter()));
            assert_eq!(hash_map::keys(&held), hash_map::keys(&plain));
        }
    }
}

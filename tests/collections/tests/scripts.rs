//! Every operation of every collection, by scripts of random steps. The block plays a script
//! over the Rust collection (`*_run`) and over Lean's own collection (`*_model`), and this file
//! plays it over Rust's collection directly. Each writes down what it saw; the three logs must
//! be equal, and so must the collections at the end: element for element for a `Vec` and a
//! `VecDeque`, and for a hash table the same entries and, against the Rust table the test kept,
//! the same order of listing.
//!
//! The steps mirror `vecStep`, `dequeStep`, `mapStep` and `setStep` in `lean/collections.lean`.

use inlean_collections::lean::*;
use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt::Display;
use std::hash::Hash;

/// A step of a script, as Lean nests `UInt8 × UInt64 × UInt64`.
type Step = (u8, (u64, u64));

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

    /// An argument of a step: mostly a small index, sometimes one past every collection, one
    /// past every `usize` (from 2^63 on the block multiplies it by 2^64), or the largest.
    fn argument(&mut self) -> u64 {
        match self.below(20) {
            0 => 1 << 40,
            1 => (1 << 63) + self.below(1000),
            2 => u64::MAX,
            3 => self.next(),
            _ => self.below(12),
        }
    }

    fn script(&mut self, len: usize) -> Vec<Step> {
        (0..len).map(|_| (self.next() as u8, (self.argument(), self.argument()))).collect()
    }
}

/// The place an argument names, as `index` in the block computes it.
fn index(a: u64) -> Option<usize> {
    if a >= 1 << 63 {
        None
    } else {
        usize::try_from(a).ok()
    }
}

fn show_opt<T: Display>(x: Option<T>) -> String {
    match x {
        Some(x) => format!("s{x}"),
        None => "n".to_owned(),
    }
}

fn joined<'a, T: Display + 'a>(xs: impl IntoIterator<Item = &'a T>) -> String {
    xs.into_iter().map(ToString::to_string).collect::<Vec<_>>().join(",")
}

/// `vecStep` over Rust's `Vec`.
fn vec_reference<T: Clone + Display>(mk: impl Fn(u64) -> T, mut v: Vec<T>, steps: &[Step]) -> (Vec<T>, Vec<String>) {
    let mut log = Vec::new();
    for &(code, (a, b)) in steps {
        match code % 17 {
            16 => log.push(index(a).and_then(|i| v.get(i)).cloned().unwrap_or_else(|| mk(b)).to_string()),
            0 => v.push(mk(b)),
            1 => {
                v.pop();
            }
            2 => log.push(show_opt(v.last())),
            3 => log.push(v.len().to_string()),
            4 | 5 => log.push(show_opt(index(a).and_then(|i| v.get(i)))),
            6 => {
                if let Some(slot) = index(a).and_then(|i| v.get_mut(i)) {
                    *slot = mk(b);
                }
            }
            7 => v.truncate(index(a).unwrap_or(usize::MAX)),
            8 => v.extend([mk(b), mk(b.wrapping_add(1))]),
            9 => v.reverse(),
            10 => log.push(v.is_empty().to_string()),
            11 | 14 | 15 => log.push(joined(&v)),
            12 => {
                if v.len() < 64 {
                    v.extend_from_within(..);
                }
            }
            _ => v = Vec::new(),
        }
    }
    (v, log)
}

/// `dequeStep` over Rust's `VecDeque`.
fn deque_reference<T: Clone + Display>(
    mk: impl Fn(u64) -> T,
    mut d: VecDeque<T>,
    steps: &[Step],
) -> (VecDeque<T>, Vec<String>) {
    let mut log = Vec::new();
    for &(code, (a, b)) in steps {
        match code % 14 {
            13 => log.push(index(a).and_then(|i| d.get(i)).cloned().unwrap_or_else(|| mk(b)).to_string()),
            0 => d.push_back(mk(b)),
            1 => d.push_front(mk(b)),
            2 => {
                d.pop_back();
            }
            3 => {
                d.pop_front();
            }
            4 => log.push(show_opt(d.front())),
            5 => log.push(show_opt(d.back())),
            6 => log.push(format!("{} {}", d.len(), d.is_empty())),
            7 => log.push(show_opt(index(a).and_then(|i| d.get(i)))),
            8 | 11 => log.push(joined(&d)),
            9 => d = VecDeque::from([mk(a), mk(b)]),
            10 => d = VecDeque::new(),
            _ => {
                let before = d.len();
                d.push_front(mk(a));
                log.push(format!("{before} {}", d.len()));
            }
        }
    }
    (d, log)
}

/// `mapStep` over Rust's `HashMap`. A map that the block makes from nothing is a clone of the
/// one empty map it keeps, which `empty` gives.
fn map_reference<K: Clone + Display + Eq + Hash>(
    mk: impl Fn(u64) -> K,
    empty: impl Fn() -> HashMap<K, u64>,
    mut m: HashMap<K, u64>,
    steps: &[Step],
) -> (HashMap<K, u64>, Vec<String>) {
    let mut log = Vec::new();
    for &(code, (a, b)) in steps {
        let k = mk(a % 64);
        match code % 14 {
            13 => log.push(m.get(&k).copied().unwrap_or(b).to_string()),
            0..=2 => {
                m.insert(k, b);
            }
            3 => {
                m.remove(&k);
            }
            4 | 5 => log.push(show_opt(m.get(&k))),
            6 => log.push(m.get(&k).copied().unwrap_or(7).to_string()),
            7 => log.push(m.contains_key(&k).to_string()),
            8 => log.push(format!("{} {}", m.len(), m.is_empty())),
            9 => {
                let total = m.values().fold(0u64, |s, v| s.wrapping_add(*v));
                log.push(format!("{0} {0} {0} {total} true true", m.len()));
            }
            10 => m = empty(),
            11 => {
                m = empty();
                m.insert(k.clone(), b);
                m.insert(mk(b % 64), a);
                m.insert(k, a.wrapping_add(b));
            }
            _ => {
                let (had, before) = (m.contains_key(&k), m.len());
                m.insert(k, b);
                log.push(format!("{had} {before} {}", m.len()));
            }
        }
    }
    (m, log)
}

/// `setStep` over Rust's `HashSet`.
fn set_reference<K: Clone + Display + Eq + Hash>(
    mk: impl Fn(u64) -> K,
    empty: impl Fn() -> HashSet<K>,
    mut s: HashSet<K>,
    steps: &[Step],
) -> (HashSet<K>, Vec<String>) {
    let mut log = Vec::new();
    for &(code, (a, b)) in steps {
        let k = mk(a % 64);
        match code % 9 {
            0 | 1 => {
                s.insert(k);
            }
            2 => {
                s.remove(&k);
            }
            3 => log.push(s.contains(&k).to_string()),
            4 => log.push(format!("{} {}", s.len(), s.is_empty())),
            5 => log.push(format!("{0} {0}", s.len())),
            6 => s = empty(),
            7 => {
                s = empty();
                s.insert(k.clone());
                s.insert(mk(b % 64));
                s.insert(k);
            }
            _ => {
                let (had, before) = (s.contains(&k), s.len());
                s.insert(k);
                log.push(format!("{had} {before} {}", s.len()));
            }
        }
    }
    (s, log)
}

/// Scripts of a few lengths, from a few starting collections: empty, one element, several.
fn scripts(seed: u64) -> Vec<(Vec<u64>, Vec<Step>)> {
    let mut rng = Rng(seed);
    let mut out = Vec::new();
    for round in 0..40 {
        let start = match round % 3 {
            0 => vec![],
            1 => vec![rng.below(64)],
            _ => (0..rng.below(20)).map(|_| rng.below(64)).collect(),
        };
        let len = [0, 1, 2, 30, 100, 150][round % 6];
        out.push((start, rng.script(len)));
    }
    // Every step on its own, on an empty and a full collection.
    for code in 0..=255u8 {
        for &(a, b) in &[(0, 0), (1, 5), (1 << 63, 3), (u64::MAX, u64::MAX)] {
            out.push((vec![], vec![(code, (a, b))]));
            out.push((vec![3, 1, 4, 1, 5], vec![(code, (a, b))]));
        }
    }
    out
}

fn total_steps(scripts: &[(Vec<u64>, Vec<Step>)]) -> usize {
    scripts.iter().map(|s| s.1.len()).sum()
}

#[test]
fn vec_of_u64() {
    let scripts = scripts(1);
    assert!(total_steps(&scripts) > 3000);
    let mut seen = 0;
    for (start, steps) in scripts {
        let reference = vec_reference(|b| b, start.clone(), &steps);
        seen += reference.1.len();
        assert_eq!(vec_u64_run(start.clone(), &steps), reference, "{start:?} {steps:?}");
        assert_eq!(vec_u64_run(&start, steps.clone()), reference, "{start:?} {steps:?}");
        assert_eq!(vec_u64_model(&start, &steps), reference, "the model: {start:?} {steps:?}");
    }
    assert!(seen > 1000, "the scripts saw {seen} things");
}

#[test]
fn vec_of_strings() {
    for (start, steps) in scripts(2) {
        let start: Vec<String> = start.iter().map(u64::to_string).collect();
        let reference = vec_reference(|b| b.to_string(), start.clone(), &steps);
        assert_eq!(vec_string_run(start.clone(), &steps), reference, "{start:?} {steps:?}");
        assert_eq!(vec_string_model(&start, &steps), reference, "the model: {start:?} {steps:?}");
    }
}

#[test]
fn vec_of_bools() {
    for (start, steps) in scripts(3) {
        let start: Vec<bool> = start.iter().map(|x| x % 2 == 0).collect();
        let reference = vec_reference(|b| b % 2 == 0, start.clone(), &steps);
        assert_eq!(vec_bool_run(&start, &steps), reference, "{start:?} {steps:?}");
        assert_eq!(vec_bool_model(&start, &steps), reference, "the model: {start:?} {steps:?}");
    }
}

#[test]
fn vec_deque_of_u64() {
    for (start, steps) in scripts(4) {
        let deque: VecDeque<u64> = start.iter().copied().collect();
        let (d, log) = deque_reference(|b| b, deque.clone(), &steps);
        assert_eq!(deque_u64_run(deque.clone(), &steps), (d.clone(), log.clone()), "{start:?} {steps:?}");
        assert_eq!(deque_u64_model(&start, &steps), (Vec::from(d), log), "the model: {start:?} {steps:?}");
    }
}

#[test]
fn vec_deque_of_strings() {
    for (start, steps) in scripts(5) {
        let start: Vec<String> = start.iter().map(u64::to_string).collect();
        let deque: VecDeque<String> = start.iter().cloned().collect();
        let (d, log) = deque_reference(|b| b.to_string(), deque.clone(), &steps);
        assert_eq!(deque_string_run(&deque, &steps), (d.clone(), log.clone()), "{start:?} {steps:?}");
        assert_eq!(deque_string_model(&start, &steps), (Vec::from(d), log), "the model: {start:?} {steps:?}");
    }
}

/// The entries of a map in the order it lists them.
fn listing<K: Clone, V: Clone>(m: &HashMap<K, V>) -> Vec<(K, V)> {
    m.iter().map(|(k, v)| (k.clone(), v.clone())).collect()
}

fn sorted<T: Ord>(mut xs: Vec<T>) -> Vec<T> {
    xs.sort();
    xs
}

#[test]
fn hash_map_of_u64() {
    for (start, steps) in scripts(6) {
        let map: HashMap<u64, u64> = start.iter().map(|&k| (k, k * 10)).collect();
        let (m, log) = map_reference(|a| a, || map_u64_empty(0), map.clone(), &steps);
        let (got, got_log) = map_u64_run(map.clone(), &steps);
        assert_eq!(got_log, log, "{start:?} {steps:?}");
        assert_eq!(got, m, "{start:?} {steps:?}");
        assert_eq!(listing(&got), listing(&m), "the order: {start:?} {steps:?}");
        let (entries, model_log) = map_u64_model(listing(&map), &steps);
        assert_eq!(model_log, log, "the model: {start:?} {steps:?}");
        assert_eq!(entries, sorted(listing(&m)), "the model: {start:?} {steps:?}");
    }
}

#[test]
fn hash_map_of_strings() {
    for (start, steps) in scripts(7) {
        let map: HashMap<String, u64> = start.iter().map(|&k| (k.to_string(), k)).collect();
        let (m, log) = map_reference(|a| a.to_string(), || map_string_empty(0), map.clone(), &steps);
        // Lent: the map is cloned on the way in, and the clone lists as the original does.
        let (got, got_log) = map_string_run(&map, &steps);
        assert_eq!(got_log, log, "{start:?} {steps:?}");
        assert_eq!(got, m, "{start:?} {steps:?}");
        assert_eq!(listing(&got), listing(&m), "the order: {start:?} {steps:?}");
        let (entries, model_log) = map_string_model(listing(&map), &steps);
        assert_eq!(model_log, log, "the model: {start:?} {steps:?}");
        assert_eq!(entries, sorted(listing(&m)), "the model: {start:?} {steps:?}");
    }
}

#[test]
fn hash_set_of_u64() {
    for (start, steps) in scripts(8) {
        let set: HashSet<u64> = start.iter().copied().collect();
        let (s, log) = set_reference(|a| a, || set_u64_empty(0), set.clone(), &steps);
        let (got, got_log) = set_u64_run(set.clone(), &steps);
        assert_eq!(got_log, log, "{start:?} {steps:?}");
        assert_eq!(got, s, "{start:?} {steps:?}");
        assert!(got.iter().eq(s.iter()), "the order: {start:?} {steps:?}");
        let (elements, model_log) = set_u64_model(set.iter().copied().collect::<Vec<_>>(), &steps);
        assert_eq!(model_log, log, "the model: {start:?} {steps:?}");
        assert_eq!(elements, sorted(s.iter().copied().collect()), "the model: {start:?} {steps:?}");
    }
}

#[test]
fn hash_set_of_strings() {
    for (start, steps) in scripts(9) {
        let set: HashSet<String> = start.iter().map(u64::to_string).collect();
        let (s, log) = set_reference(|a| a.to_string(), || set_string_empty(0), set.clone(), &steps);
        let (got, got_log) = set_string_run(&set, &steps);
        assert_eq!(got_log, log, "{start:?} {steps:?}");
        assert_eq!(got, s, "{start:?} {steps:?}");
        assert!(got.iter().eq(s.iter()), "the order: {start:?} {steps:?}");
        let (elements, model_log) = set_string_model(set.iter().cloned().collect::<Vec<_>>(), &steps);
        assert_eq!(model_log, log, "the model: {start:?} {steps:?}");
        assert_eq!(elements, sorted(s.iter().cloned().collect()), "the model: {start:?} {steps:?}");
    }
}

// The same scripts over collections held in `Arc`s (`lean/arc.lean`), against the same models
// and the same Rust references.

mod held_in_arc {
    use super::*;
    use inlean_collections::arc;
    use std::sync::Arc;

    #[test]
    fn vecs() {
        for (start, steps) in scripts(11) {
            let reference = vec_reference(|b| b, start.clone(), &steps);
            let (got, log) = arc::arc_vec_u64_run(Arc::new(start.clone()), &steps);
            assert_eq!((Arc::unwrap_or_clone(got), log), reference, "{start:?} {steps:?}");
            assert_eq!(vec_u64_model(&start, &steps), reference, "the model: {start:?} {steps:?}");
            let strings: Vec<String> = start.iter().map(u64::to_string).collect();
            let reference = vec_reference(|b| b.to_string(), strings.clone(), &steps);
            let (got, log) = arc::arc_vec_string_run(&Arc::new(strings.clone()), &steps);
            assert_eq!(((*got).clone(), log), reference, "{start:?} {steps:?}");
            let bools: Vec<bool> = start.iter().map(|x| x % 2 == 0).collect();
            let reference = vec_reference(|b| b % 2 == 0, bools.clone(), &steps);
            let (got, log) = arc::arc_vec_bool_run(Arc::new(bools.clone()), &steps);
            assert_eq!(((*got).clone(), log), reference, "{start:?} {steps:?}");
            assert_eq!(vec_bool_model(&bools, &steps), reference);
        }
    }

    #[test]
    fn deques() {
        for (start, steps) in scripts(12) {
            let deque: VecDeque<u64> = start.iter().copied().collect();
            let (d, log) = deque_reference(|b| b, deque.clone(), &steps);
            let (got, got_log) = arc::arc_deque_u64_run(Arc::new(deque.clone()), &steps);
            assert_eq!(((*got).clone(), got_log), (d.clone(), log.clone()), "{start:?} {steps:?}");
            assert_eq!(deque_u64_model(&start, &steps), (Vec::from(d), log));
            let words: VecDeque<String> = start.iter().map(u64::to_string).collect();
            let (d, log) = deque_reference(|b| b.to_string(), words.clone(), &steps);
            let (got, got_log) = arc::arc_deque_string_run(&Arc::new(words), &steps);
            assert_eq!(((*got).clone(), got_log), (d, log), "{start:?} {steps:?}");
        }
    }

    #[test]
    fn maps() {
        for (start, steps) in scripts(13) {
            let map: HashMap<u64, u64> = start.iter().map(|&k| (k, k * 10)).collect();
            let empty = || Arc::unwrap_or_clone(arc::arc_map_u64_empty(0));
            let (m, log) = map_reference(|a| a, empty, map.clone(), &steps);
            let (got, got_log) = arc::arc_map_u64_run(Arc::new(map.clone()), &steps);
            assert_eq!(got_log, log, "{start:?} {steps:?}");
            assert_eq!(*got, m);
            assert_eq!(listing(&got), listing(&m), "the order: {start:?} {steps:?}");
            let (entries, model_log) = map_u64_model(listing(&map), &steps);
            assert_eq!((entries, model_log), (sorted(listing(&m)), log), "the model: {start:?} {steps:?}");
            let words: HashMap<String, u64> = start.iter().map(|&k| (k.to_string(), k)).collect();
            let empty = || Arc::unwrap_or_clone(arc::arc_map_string_empty(0));
            let (m, log) = map_reference(|a| a.to_string(), empty, words.clone(), &steps);
            // Lent, and kept by the caller: Lean's changes are made on a copy.
            let held = Arc::new(words.clone());
            let (got, got_log) = arc::arc_map_string_run(&held, &steps);
            assert_eq!(got_log, log, "{start:?} {steps:?}");
            assert_eq!(listing(&got), listing(&m), "the order: {start:?} {steps:?}");
            assert_eq!(*held, words, "the caller's map is as it was");
            assert_eq!(map_string_model(listing(&words), &steps), (sorted(listing(&m)), log));
        }
    }

    #[test]
    fn sets() {
        for (start, steps) in scripts(14) {
            let set: HashSet<u64> = start.iter().copied().collect();
            let empty = || Arc::unwrap_or_clone(arc::arc_set_u64_empty(0));
            let (s, log) = set_reference(|a| a, empty, set.clone(), &steps);
            let (got, got_log) = arc::arc_set_u64_run(Arc::new(set.clone()), &steps);
            assert_eq!(got_log, log, "{start:?} {steps:?}");
            assert!(got.iter().eq(s.iter()), "the order: {start:?} {steps:?}");
            assert_eq!(set_u64_model(set.iter().copied().collect::<Vec<_>>(), &steps), (sorted(s.iter().copied().collect()), log));
            let words: HashSet<String> = start.iter().map(u64::to_string).collect();
            let empty = || Arc::unwrap_or_clone(arc::arc_set_string_empty(0));
            let (s, log) = set_reference(|a| a.to_string(), empty, words.clone(), &steps);
            let (got, got_log) = arc::arc_set_string_run(&Arc::new(words.clone()), &steps);
            assert_eq!(got_log, log, "{start:?} {steps:?}");
            assert!(got.iter().eq(s.iter()), "the order: {start:?} {steps:?}");
        }
    }
}

// The same scripts over collections of `Nat` and `Int` (`lean/numbers.lean`), with numbers on
// both sides of 2^63 and 2^64.

mod numbers {
    use super::*;
    use inlean::{Int, Nat};
    use inlean_collections::numbers as block;

    /// `mkNat` of the block: `b` when it is even, and `b * 2^64 + b` otherwise.
    fn mk_nat(b: u64) -> Nat {
        if b % 2 == 0 {
            Nat::from(b)
        } else {
            Nat::from_limbs(&[b, b])
        }
    }

    /// `mkInt` of the block: `-b` when `b` is even, and `mkNat b` otherwise.
    fn mk_int(b: u64) -> Int {
        if b % 2 == 0 {
            Int::from(-(b as i128))
        } else {
            Int::from(mk_nat(b))
        }
    }

    #[test]
    fn a_vec_of_nats() {
        for (start, steps) in scripts(21) {
            let start: Vec<Nat> = start.iter().map(|&b| mk_nat(b.wrapping_mul(0x9e37_79b9_7f4a_7c15))).collect();
            let reference = vec_reference(mk_nat, start.clone(), &steps);
            assert_eq!(block::num_vec_run(start.clone(), &steps), reference, "{steps:?}");
            assert_eq!(block::num_vec_run(&start, &steps), reference, "{steps:?}");
            assert_eq!(block::num_vec_model(&start, &steps), reference, "the model: {steps:?}");
        }
    }

    #[test]
    fn a_map_with_nat_keys() {
        for (start, steps) in scripts(22) {
            let map: HashMap<Nat, u64> = start.iter().map(|&k| (mk_nat(k), k)).collect();
            let empty = || block::num_map_empty(0);
            let (m, log) = map_reference(mk_nat, empty, map.clone(), &steps);
            let (got, got_log) = block::num_map_run(map.clone(), &steps);
            assert_eq!(got_log, log, "{steps:?}");
            assert_eq!(listing(&got), listing(&m), "the order: {steps:?}");
            assert_eq!(block::num_map_model(listing(&map), &steps), (sorted(listing(&m)), log), "the model: {steps:?}");
        }
    }

    #[test]
    fn a_set_of_ints() {
        for (start, steps) in scripts(23) {
            let set: HashSet<Int> = start.iter().map(|&k| mk_int(k)).collect();
            let empty = || block::num_set_empty(0);
            let (s, log) = set_reference(mk_int, empty, set.clone(), &steps);
            let (got, got_log) = block::num_set_run(&set, &steps);
            assert_eq!(got_log, log, "{steps:?}");
            assert!(got.iter().eq(s.iter()), "the order: {steps:?}");
            let model = block::num_set_model(set.iter().cloned().collect::<Vec<_>>(), &steps);
            assert_eq!(model, (sorted(s.iter().cloned().collect()), log), "the model: {steps:?}");
        }
    }
}

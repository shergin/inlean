//! The operations that take a function, over every collection, against Rust's own collection
//! doing the same and against Lean's: `*_run` does them over the collection of `import Inlean`
//! and `*_model` over Lean's `Array`, `Std.HashMap` or `Std.HashSet` (see `lean/functions.lean`).
//! Elements are numbers, strings, big `Nat`s, a structure, collections, and collections held in
//! an `Arc`. Then `Vec.foldl` with accumulators of many types, what a function costs in copies, a
//! function that panics, a collection Lean keeps as a constant read by many threads, and that no
//! call leaves a Lean object behind.

use inlean::Nat;
use inlean_collections::functions::*;
use inlean_collections::{counts, since, Url, BOOM};
use std::collections::{HashMap, HashSet, VecDeque};
use std::hash::Hash;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::Arc;

/// `f`'s result, after checking that a second call left no Lean object behind. The first call
/// makes the constants of the block, which are kept.
fn balanced<T>(mut f: impl FnMut() -> T) -> T {
    drop(f());
    let live = inlean::__rt::live_objects();
    drop(f());
    assert_eq!(inlean::__rt::live_objects(), live, "Lean objects left");
    f()
}

/// `picked` in the block.
fn picked(key: u64, r: u64) -> bool {
    key % 3 == r % 3
}

/// The low 64 bits of a `Nat`, as `Nat.toUInt64`.
fn low(n: &Nat) -> u64 {
    n.to_limbs().first().copied().unwrap_or(0)
}

/// What `vecRun` gives, computed over a Rust slice.
type VecResult<T> = (Vec<T>, (Vec<T>, (Option<T>, (bool, (bool, (Vec<u64>, u64))))));

fn vec_reference<T: Clone>(key: impl Fn(&T) -> u64, change: impl Fn(&T) -> T, v: &[T], r: u64) -> VecResult<T> {
    let test = |a: &T| picked(key(a), r);
    (
        v.iter().filter(|a| test(a)).cloned().collect(),
        (
            v.iter().map(&change).collect(),
            (
                v.iter().find(|a| test(a)).cloned(),
                (
                    v.iter().any(test),
                    (v.iter().all(test), (v.iter().map(&key).collect(), v.iter().fold(r, |acc, a| acc.wrapping_mul(31).wrapping_add(key(a))))),
                ),
            ),
        ),
    )
}

fn texts(n: usize) -> Vec<String> {
    (0..n).map(|i| ["", "a", "ß", "日本", "abc", "tea"][i % 6].repeat(i % 4 + 1)).collect()
}

fn numbers(n: usize) -> Vec<u64> {
    (0..n as u64).map(|i| i.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (i % 64)).collect()
}

fn nats(n: usize) -> Vec<Nat> {
    (0..n as u64).map(|i| Nat::from_limbs(&[i * 7 + 1, i % 3, if i % 5 == 0 { 1 } else { 0 }])).collect()
}

const SIZES: [usize; 5] = [0, 1, 2, 7, 1000];

#[test]
fn a_vec_of_numbers_strings_and_big_numbers() {
    for size in SIZES {
        for r in 0..3u64 {
            let v = numbers(size);
            let run = balanced(|| vec_u64_run(&v, r));
            assert_eq!(run, vec_u64_model(&v, r), "{size} {r}");
            assert_eq!(run, vec_reference(|x| *x, |x| x.wrapping_mul(2).wrapping_add(r), &v, r));
            // Given up rather than lent.
            assert_eq!(vec_u64_run(v.clone(), r), run);

            let v = texts(size);
            let run = balanced(|| vec_string_run(&v, r));
            assert_eq!(run, vec_string_model(&v, r), "{size} {r}");
            assert_eq!(run, vec_reference(|s| s.chars().count() as u64, |s| format!("{s}{r}"), &v, r));

            let v = nats(size);
            let run = balanced(|| vec_nat_run(&v, r));
            assert_eq!(run, vec_nat_model(&v, r), "{size} {r}");
            let (filtered, (_, rest)) = vec_reference(low, Nat::clone, &v, r);
            assert_eq!((run.0, run.1 .1), (filtered, rest));
        }
    }
}

#[test]
fn a_vec_of_structures_and_of_vecs() {
    for size in SIZES {
        for r in 0..3u64 {
            let v: Vec<Pt> = numbers(size).into_iter().zip(texts(size)).map(|(x, label)| Pt { x, label }).collect();
            let run = balanced(|| vec_pt_run(&v, r));
            assert_eq!(run, vec_pt_model(&v, r), "{size} {r}");
            let change = |p: &Pt| Pt { x: p.x.wrapping_mul(2).wrapping_add(r), label: format!("{}'", p.label) };
            assert_eq!(run, vec_reference(|p| p.x, change, &v, r));

            let v: Vec<Vec<u64>> = (0..size).map(|i| numbers(i % 5)).collect();
            let run = balanced(|| vec_rows_run(&v, r));
            assert_eq!(run, vec_rows_model(&v, r), "{size} {r}");
            let push = |row: &Vec<u64>| [row.as_slice(), &[r]].concat();
            assert_eq!(run, vec_reference(|row| row.len() as u64, push, &v, r));
        }
    }
}

/// Held in an `Arc`: `filter` and `map` change a collection that something else holds on a
/// copy, so the caller's `Arc` keeps its value.
#[test]
fn a_vec_held_in_an_arc() {
    for size in SIZES {
        for r in 0..3u64 {
            let v: Vec<u32> = numbers(size).into_iter().map(|x| x as u32).collect();
            let shared = Arc::new(v.clone());
            let run = balanced(|| vec_arc_run(Arc::clone(&shared), r));
            assert_eq!(*shared, v);
            let model = vec_arc_model(&v, r);
            let flat = |(f, (m, (find, rest))): VecResult<u32>| (Arc::new(f), (Arc::new(m), (find, rest)));
            assert_eq!(run, flat(model));
            assert_eq!(run, flat(vec_reference(|x| *x as u64, |x| x.wrapping_add(r as u32), &v, r)));
        }
    }
}

/// What `foldRun` gives, computed over the keys of the elements.
fn fold_reference(keys: &[u64], r: u64) -> (Nat, (String, (Seen, (VecDeque<u64>, (HashMap<u64, u64>, u64))))) {
    let mut big = vec![r];
    for &k in keys {
        let mut carry = k as u128;
        for limb in &mut big {
            carry += *limb as u128 * 1_000_003;
            *limb = carry as u64;
            carry >>= 64;
        }
        big.push(carry as u64);
    }
    let text = keys.iter().fold(r.to_string(), |acc, k| format!("{acc}{k};"));
    let bumped: Vec<u64> = keys.iter().map(|k| k.wrapping_add(r)).collect();
    let seen = Seen {
        count: Nat::from(keys.len() as u64),
        text: bumped.iter().rev().map(|k| format!("{k},")).collect(),
        last: bumped.last().copied(),
    };
    let mut ends = VecDeque::new();
    for &k in keys {
        if k % 2 == 0 {
            ends.push_back(k);
        } else {
            ends.push_front(k);
        }
    }
    let last_of_class = keys.iter().map(|k| (k % 7, *k)).collect();
    // The function that the fold makes applies the last element first.
    let applied = keys.iter().rev().fold(r, |x, k| x.wrapping_mul(31).wrapping_add(*k));
    (Nat::from_limbs(&big), (text, (seen, (ends, (last_of_class, applied)))))
}

/// `Vec.foldl` with accumulators of many types, over a `Vec` that is lent and one that is given up,
/// against Lean's `Array.foldl` and Rust's own loop.
#[test]
fn folds_over_a_vec_with_many_accumulators() {
    for size in SIZES.into_iter().filter(|&size| size < 1000).chain([64]) {
        for r in [0u64, 1, 5, u64::MAX] {
            let v = numbers(size);
            let run = balanced(|| fold_u64_run(&v, r));
            assert_eq!(run, fold_u64_model(&v, r), "{size} {r}");
            assert_eq!(run, fold_reference(&v, r), "{size} {r}");
            assert_eq!(balanced(|| fold_u64_run(v.clone(), r)), run);

            let v = texts(size);
            let run = balanced(|| fold_string_run(&v, r));
            assert_eq!(run, fold_string_model(&v, r), "{size} {r}");
            assert_eq!(run, fold_reference(&v.iter().map(|s| s.chars().count() as u64).collect::<Vec<_>>(), r));
            assert_eq!(balanced(|| fold_string_run(v.clone(), r)), run);

            let v: Vec<Pt> = numbers(size).into_iter().zip(texts(size)).map(|(x, label)| Pt { x, label }).collect();
            let run = balanced(|| fold_pt_run(&v, r));
            assert_eq!(run, fold_pt_model(&v, r), "{size} {r}");
            assert_eq!(run, fold_reference(&numbers(size), r));

            // Held in an `Arc`, lent or given up: only read, and no clone of the `Arc` is left.
            let v = Arc::new(numbers(size).into_iter().map(|x| x as u32).collect::<Vec<_>>());
            let run = balanced(|| fold_arc_run(&v, r));
            assert_eq!(run, balanced(|| fold_arc_run(Arc::clone(&v), r)));
            assert_eq!(run, fold_arc_model(&*v, r), "{size} {r}");
            assert_eq!(run, fold_reference(&v.iter().map(|x| *x as u64).collect::<Vec<_>>(), r));
            assert_eq!(Arc::strong_count(&v), 1);

            let rows: Vec<Vec<u64>> = (0..size).map(|i| numbers(i % 5)).collect();
            let expected = rows.iter().fold(r, |acc, row| row.iter().fold(acc.wrapping_add(r), |acc, x| acc.wrapping_mul(31).wrapping_add(*x)));
            assert_eq!(balanced(|| fold_rows(&rows, r)), expected, "{size} {r}");
        }
    }
}

/// The operation `foldl`, whose loop is Rust's, which a block reaches only by its name.
#[test]
fn the_operation_foldl_by_name() {
    for size in SIZES {
        for r in 0..3u64 {
            let v = numbers(size);
            let expected = (v.clone(), v.iter().fold(r, |acc, x| acc.wrapping_mul(31).wrapping_add(*x)));
            assert_eq!(balanced(|| fold_by_callback(&v, r)), expected, "{size} {r}");
            assert_eq!(balanced(|| fold_by_callback(v.clone(), r)), expected, "{size} {r}");
        }
    }
}

#[test]
fn a_vec_deque() {
    for size in SIZES {
        for r in 0..3u64 {
            let v = numbers(size);
            // Turned around its buffer, so that the front is not at the start.
            let mut d: VecDeque<u64> = VecDeque::with_capacity(size + 1);
            d.extend(v.iter().copied());
            d.rotate_left(size / 2);
            let order: Vec<u64> = d.iter().copied().collect();
            let run = balanced(|| deque_u64_run(&d, r));
            let deques = |(f, (m, rest)): VecResult<u64>| {
                (f.into_iter().collect::<VecDeque<_>>(), (m.into_iter().collect::<VecDeque<_>>(), rest))
            };
            assert_eq!(run, deques(deque_u64_model(&order, r)), "{size} {r}");
            assert_eq!(run, deques(vec_reference(|x| *x, |x| x.wrapping_mul(2).wrapping_add(r), &order, r)));

            let t = texts(size);
            let d: VecDeque<String> = t.iter().cloned().collect();
            let (f, (m, rest)) = balanced(|| deque_string_run(&d, r));
            let (mf, (mm, mrest)) = deque_string_model(&t, r);
            assert_eq!((Vec::from(f), (Vec::from(m), rest)), (mf, (mm, mrest)), "{size} {r}");

            let small: VecDeque<u32> = v.iter().map(|x| *x as u32).collect();
            let shared = Arc::new(small.clone());
            let (f, (m, rest)) = balanced(|| deque_arc_run(Arc::clone(&shared), r));
            assert_eq!(*shared, small);
            let (mf, (mm, mrest)) = deque_arc_model(&small.iter().copied().collect::<Vec<_>>(), r);
            assert_eq!((Vec::from((*f).clone()), (Vec::from((*m).clone()), rest)), (mf, (mm, mrest)));
        }
    }
}

/// What `mapRun` gives over a Rust map, which the export was lent so that the order is the
/// map's own: the filtered map, `any`, `all`, the keys in the order the fold saw them, the
/// sum, and whether a fold that lists the entries gave what `toArray` gives.
fn map_reference<K: Clone + Eq + Hash, V: Clone>(
    kk: impl Fn(&K) -> u64,
    kv: impl Fn(&V) -> u64,
    m: &HashMap<K, V>,
    r: u64,
) -> (HashMap<K, V>, (bool, (bool, (Vec<K>, (u64, bool))))) {
    let test = |k: &K, v: &V| picked(kk(k).wrapping_add(kv(v)), r);
    let mut kept = m.clone();
    kept.retain(|k, v| test(k, v));
    (
        kept,
        (
            m.iter().any(|(k, v)| test(k, v)),
            (m.iter().all(|(k, v)| test(k, v)), (m.keys().cloned().collect(), (m.iter().fold(r, |acc, (k, v)| acc.wrapping_add(kk(k).wrapping_mul(kv(v)))), true))),
        ),
    )
}

/// The filtered map lists in the order of the map it came from, less what was removed.
fn same_order<K: Clone + Eq + Hash + std::fmt::Debug, V>(kept: &HashMap<K, V>, from: &HashMap<K, V>) {
    let listed: Vec<&K> = kept.keys().collect();
    let expected: Vec<&K> = from.keys().filter(|k| kept.contains_key(k)).collect();
    assert_eq!(listed, expected);
}

#[test]
fn a_hash_map() {
    for size in SIZES {
        for r in 0..3u64 {
            let m: HashMap<String, u64> = texts(size).into_iter().enumerate().map(|(i, s)| (format!("{s}{i}"), numbers(size)[i])).collect();
            let run = balanced(|| map_su_run(&m, r));
            let chars = |s: &String| s.chars().count() as u64;
            assert_eq!(run, map_reference(chars, |v| *v, &m, r), "{size} {r}");
            same_order(&run.0, &m);
            let (kept, (any, (all, sum))) = map_su_model(&m, r);
            assert_eq!((kept, (any, (all, sum))), (run.0.clone(), (run.1 .0, (run.1 .1 .0, run.1 .1 .1 .1 .0))));

            let m: HashMap<u64, String> = numbers(size).into_iter().zip(texts(size)).collect();
            let run = balanced(|| map_us_run(&m, r));
            assert_eq!(run, map_reference(|k| *k, chars, &m, r), "{size} {r}");
            same_order(&run.0, &m);
            let (kept, (any, (all, sum))) = map_us_model(&m, r);
            assert_eq!((kept, (any, (all, sum))), (run.0.clone(), (run.1 .0, (run.1 .1 .0, run.1 .1 .1 .1 .0))));

            let m: HashMap<Nat, Nat> = nats(size).into_iter().zip(nats(size).into_iter().rev()).collect();
            let run = balanced(|| map_nn_run(&m, r));
            assert_eq!(run, map_reference(low, low, &m, r), "{size} {r}");
            let (kept, (any, (all, sum))) = map_nn_model(&m, r);
            assert_eq!((kept, (any, (all, sum))), (run.0.clone(), (run.1 .0, (run.1 .1 .0, run.1 .1 .1 .1 .0))));

            // Held in an `Arc` that the caller keeps: filtered on a copy.
            let m: HashMap<u32, u32> = numbers(size).into_iter().map(|x| (x as u32, (x >> 32) as u32)).collect();
            let shared = Arc::new(m.clone());
            let (kept, rest) = balanced(|| map_arc_run(Arc::clone(&shared), r));
            assert_eq!(*shared, m);
            let (expected, expected_rest) = map_reference(|k| *k as u64, |v| *v as u64, &shared, r);
            assert_eq!((&*kept, &rest), (&expected, &expected_rest));
            let (model, (any, (all, sum))) = map_arc_model(&m, r);
            assert_eq!((model, (any, (all, sum))), ((*kept).clone(), (rest.0, (rest.1 .0, rest.1 .1 .1 .0))));
        }
    }
}

fn set_reference<K: Clone + Eq + Hash>(kk: impl Fn(&K) -> u64, s: &HashSet<K>, r: u64) -> (HashSet<K>, (bool, (bool, (Vec<K>, (u64, bool))))) {
    let test = |k: &K| picked(kk(k), r);
    let mut kept = s.clone();
    kept.retain(test);
    (kept, (s.iter().any(test), (s.iter().all(test), (s.iter().cloned().collect(), (s.iter().fold(r, |acc, k| acc.wrapping_add(kk(k))), true)))))
}

#[test]
fn a_hash_set() {
    for size in SIZES {
        for r in 0..3u64 {
            let s: HashSet<u64> = numbers(size).into_iter().collect();
            let run = balanced(|| set_u64_run(&s, r));
            assert_eq!(run, set_reference(|k| *k, &s, r), "{size} {r}");
            assert_eq!(run.0.iter().collect::<Vec<_>>(), s.iter().filter(|k| run.0.contains(k)).collect::<Vec<_>>());
            let (kept, (any, (all, sum))) = set_u64_model(&s, r);
            assert_eq!((kept, (any, (all, sum))), (run.0.clone(), (run.1 .0, (run.1 .1 .0, run.1 .1 .1 .1 .0))));

            let s: HashSet<String> = texts(size).into_iter().enumerate().map(|(i, t)| format!("{t}{i}")).collect();
            let run = balanced(|| set_string_run(&s, r));
            assert_eq!(run, set_reference(|k| k.chars().count() as u64, &s, r), "{size} {r}");
            let (kept, (any, (all, sum))) = set_string_model(&s, r);
            assert_eq!((kept, (any, (all, sum))), (run.0.clone(), (run.1 .0, (run.1 .1 .0, run.1 .1 .1 .1 .0))));

            let s: HashSet<Nat> = nats(size).into_iter().collect();
            let run = balanced(|| set_nat_run(&s, r));
            assert_eq!(run, set_reference(low, &s, r), "{size} {r}");
            let (kept, (any, (all, sum))) = set_nat_model(&s, r);
            assert_eq!((kept, (any, (all, sum))), (run.0.clone(), (run.1 .0, (run.1 .1 .0, run.1 .1 .1 .1 .0))));

            let s: HashSet<u32> = numbers(size).into_iter().map(|x| x as u32).collect();
            let shared = Arc::new(s.clone());
            let (kept, rest) = balanced(|| set_arc_run(Arc::clone(&shared), r));
            assert_eq!(*shared, s);
            let (expected, expected_rest) = set_reference(|k| *k as u64, &shared, r);
            assert_eq!((&*kept, &rest), (&expected, &expected_rest));
            let (model, (any, (all, sum))) = set_arc_model(&s, r);
            assert_eq!((model, (any, (all, sum))), ((*kept).clone(), (rest.0, (rest.1 .0, rest.1 .1 .1 .0))));
        }
    }
}

fn urls(n: usize) -> Vec<Url> {
    (0..n).map(|i| Url::new(&format!("https://{i}.example"))).collect()
}

/// Each call of a function gets values of its own, so an element of a collection that is not a
/// number is copied for every call: `any` over a lent `Vec<Url>` clones each `Url` once, and
/// does not clone the `Vec`. `filter` takes the collection, so a lent one is cloned first, and
/// then each element once more for its call. `Vec.foldl` is a loop in Lean and not a call for each
/// element: it copies an element where it reads it, which it does not do for one that its function
/// ignores.
#[test]
fn what_a_function_costs_in_copies() {
    let v = urls(10);
    let counted = |f: &dyn Fn()| {
        f();
        let live = inlean::__rt::live_objects();
        let start = counts();
        f();
        assert_eq!(inlean::__rt::live_objects(), live, "Lean objects left");
        since(start)
    };
    let fold = counted(&|| assert_eq!(urls_count(&v), Nat::from(10u8)));
    assert_eq!((fold.clones, fold.drops), (0, 0));
    let fold = counted(&|| assert_eq!(urls_count_by_callback(&v), Nat::from(10u8)));
    assert_eq!((fold.clones, fold.drops), (10, 10));
    // Each element is read once, and goes from the `Vec` to the result without another copy.
    let fold = counted(&|| assert!(urls_reversed(&v).iter().rev().eq(&v)));
    assert_eq!((fold.clones, fold.drops), (10, 10));
    let any = counted(&|| assert!(!urls_none(&v)));
    assert_eq!((any.clones, any.drops), (10, 10));
    let filter = counted(&|| assert_eq!(urls_kept(&v, true).len(), 10));
    assert_eq!((filter.clones, filter.drops), (20, 20));
    let none = counted(&|| assert!(urls_kept(&v, false).is_empty()));
    assert_eq!((none.clones, none.drops), (20, 20));
    // Given up, the `Vec` is not cloned: only each element, for its call.
    let start = counts();
    assert_eq!(urls_kept(urls(10), true).len(), 10);
    assert_eq!(since(start).clones, 10);
    let empty = counted(&|| assert_eq!(urls_count(Vec::<Url>::new()), Nat::from(0u8)));
    assert_eq!(empty.clones, 0);
}

/// The message of the panic of `f`, which must panic.
fn panic_message(f: impl FnOnce()) -> String {
    let payload = catch_unwind(AssertUnwindSafe(f)).expect_err("no panic");
    payload.downcast_ref::<String>().cloned().or_else(|| payload.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default()
}

/// A panic in a Rust function that the Lean function calls unwinds through the Lean function,
/// the closure, the collection's Rust function and the generated code to the caller. A lent
/// collection and one in an `Arc` the caller keeps are as they were, later calls work, and what
/// is lost is the Lean objects that the code in flight held, which are counted.
#[test]
fn a_function_that_panics() {
    // Each export once without a panic, for the constants of the block.
    boom_filter(vec![1]);
    boom_fold(&vec![1]);
    boom_map(HashMap::from([("a".to_owned(), 1)]));
    boom_deque(Arc::new(VecDeque::from([1])));
    /// The Lean objects that `f`, which panics, left behind.
    fn lost(f: impl FnOnce()) -> isize {
        let live = inlean::__rt::live_objects();
        assert!(panic_message(f).contains(BOOM));
        inlean::__rt::live_objects() - live
    }
    let v: Vec<u64> = vec![1, 2, 13, 4];
    let m: HashMap<String, u64> = [("a".to_owned(), 13), ("b".to_owned(), 1)].into_iter().collect();
    let d: Arc<VecDeque<u32>> = Arc::new([1, 13, 2].into_iter().collect());
    let lost = [
        lost(|| drop(boom_filter(&v))),
        lost(|| drop(boom_filter(v.clone()))),
        lost(|| {
            boom_fold(&v);
        }),
        lost(|| drop(boom_map(&m))),
        lost(|| drop(boom_deque(Arc::clone(&d)))),
    ];
    // The fold, which does not take the `Vec`, had its object to release after the loop, and the
    // map's step held the key it was given and did not use: each is one object that the unwinding
    // skipped. The other operations have taken the collection, and their steps had given everything
    // they held to `boom`. Objects are only counted in debug builds.
    if cfg!(debug_assertions) {
        assert_eq!(lost, [0, 0, 1, 1, 0]);
    }
    assert_eq!(v, vec![1, 2, 13, 4]);
    assert_eq!(*d, [1, 13, 2].into_iter().collect::<VecDeque<_>>());
    // Later calls work and leave nothing.
    assert_eq!(balanced(|| boom_filter(vec![1, 2, 3])), vec![1, 2, 3]);
    assert_eq!(balanced(|| boom_fold(&vec![1, 2, 3])), 6);
    assert_eq!(*balanced(|| boom_deque(Arc::new([1, 2].into_iter().collect()))), [2, 3].into_iter().collect::<VecDeque<_>>());
}

/// A `Vec` and a `HashMap` that Lean keeps as constants, folded and filtered by many threads
/// at once with functions that capture the thread's own argument.
#[test]
fn constants_folded_by_threads() {
    let squares: u64 = (0..1000u64).map(|k| k * k).sum();
    std::thread::scope(|scope| {
        for t in 0..8u64 {
            scope.spawn(move || {
                for k in 0..50u64 {
                    let r = t * 50 + k;
                    assert_eq!(table_sum(r), 499_500u64.wrapping_mul(r));
                    assert_eq!(table_picked(r), Nat::from((0..1000u64).filter(|x| picked(*x, r)).count() as u64));
                    assert_eq!(squares_sum(r), 499_500u64.wrapping_mul(r).wrapping_add(squares));
                }
                assert_eq!(balanced(|| table_sum(t)), 499_500u64.wrapping_mul(t));
            });
        }
    });
}

/// Many threads fold and filter one map held in an `Arc`: each filter copies it, and none
/// changes what the others read.
#[test]
fn an_arc_shared_by_threads() {
    let m: HashMap<u32, u32> = (0..500u32).map(|k| (k, k * 3)).collect();
    let shared = Arc::new(m.clone());
    std::thread::scope(|scope| {
        for t in 0..8u64 {
            let shared = Arc::clone(&shared);
            scope.spawn(move || {
                for r in 0..20u64 {
                    let (kept, rest) = map_arc_run(Arc::clone(&shared), r + t);
                    assert_eq!((&*kept, &rest), {
                        let (k, rest) = map_reference(|k| *k as u64, |v| *v as u64, &shared, r + t);
                        (&k.clone(), &rest.clone())
                    });
                }
            });
        }
    });
    assert_eq!(*shared, m);
}

/// A `HashSet` of pairs and a `HashMap` with the same entries, made in one block: the sizes and
/// membership agree, and each lists what it holds, in an order of its own.
#[test]
fn a_set_of_pairs_beside_a_map() {
    let sorted = |mut v: Vec<(u8, u8)>| {
        v.sort();
        v
    };
    for n in [0u8, 1, 2, 7, 64, 200] {
        let entries: Vec<(u8, u8)> = (0..n).map(|i| (i, i.wrapping_mul(7))).collect();
        let ((set_size, map_size), ((in_set, in_map), (set_listed, map_listed))) =
            balanced(|| pairs_and_table(&entries, (1u8, 7u8)));
        assert_eq!((set_size, map_size), (Nat::from(n), Nat::from(n)));
        assert_eq!((in_set, in_map), (n > 1, n > 1));
        assert_eq!(sorted(set_listed), entries);
        assert_eq!(sorted(map_listed), entries);
        let set: HashSet<(u8, u8)> = entries.iter().copied().collect();
        let map: HashMap<u8, u8> = entries.iter().copied().collect();
        let (from_set, from_map) = balanced(|| pairs_given(&set, &map));
        let even: Vec<(u8, u8)> = entries.iter().copied().filter(|(k, _)| k % 2 == 0).collect();
        assert_eq!(from_set, set.iter().copied().filter(|(k, _)| k % 2 == 0).collect::<Vec<_>>());
        assert_eq!(from_map, map.iter().map(|(k, v)| (*k, *v)).filter(|(k, _)| k % 2 == 0).collect::<Vec<_>>());
        assert_eq!(sorted(from_set), even);
        assert_eq!(sorted(from_map), even);
    }
}

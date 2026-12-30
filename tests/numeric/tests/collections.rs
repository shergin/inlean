//! Collections of `import Inlean` that hold the types of `num-bigint` and `ruint`: a number that Lean
//! puts in is the number it reads out, as the block proves, on both sides of the scalar boundary and
//! at every width, without leaks. The operations that have a `Nat` of their own are used beside
//! elements that are `Nat`s: with numbers above 2^64 as elements, and as indices, where no
//! collection has an element.

mod common;

use common::*;
use inlean_numeric_tests::collections::*;
use std::collections::{HashMap, HashSet, VecDeque};

#[test]
fn naturals_and_integers() {
    let (naturals, integers) = (naturals(), integers());
    let deque: VecDeque<BigInt> = integers.iter().cloned().collect();
    for a in &naturals {
        for b in [BigUint::from(1u8), pow2(64) + 1u8, pow2(200) - 1u8] {
            assert!(coll_nat_same(&naturals, a, &b), "{a} * {b}");
        }
    }
    for a in &integers {
        for b in [BigInt::from(-1), BigInt::from(pow2(64)), -BigInt::from(pow2(200))] {
            assert!(coll_int_same(&deque, a, &b), "{a} * {b}");
        }
    }
    let pushed = coll_nat_push(naturals.clone(), pow2(300));
    let expected: Vec<BigUint> = naturals.iter().cloned().chain([pow2(300)]).map(|n| n + 1u8).collect();
    assert_eq!(pushed, expected);
    no_leaks("numbers in collections", || {
        coll_nat_same(&naturals, pow2(100), pow2(100));
        coll_int_same(&deque, BigInt::from(pow2(100)), BigInt::from(-3));
        coll_nat_push(naturals.clone(), pow2(300));
    });
}

#[test]
fn bit_vectors_as_values_of_a_map() {
    let words = words();
    let held: HashMap<String, U256> = words.iter().enumerate().map(|(i, x)| (i.to_string(), *x)).collect();
    let wide: HashMap<u64, Vec<U512>> = HashMap::from([(1, vec![U512::MAX, U512::ZERO])]);
    for a in &words {
        for b in &words {
            assert!(coll_bv256_same(&held, "1", a, b), "{a} * {b}");
            assert!(coll_bv512_same(&wide, 1, a, b), "{a} ++ {b}");
        }
    }
    no_leaks("bit vectors in maps", || {
        coll_bv256_same(&held, "new", U256::MAX, U256::MAX);
        coll_bv512_same(&wide, 2, U256::MAX, U256::MAX);
    });
}

/// Places in a `Vec` of `len` elements and past its end, up to numbers that no `usize` is. The last
/// but one is `2^64`, whose low limb is a place that exists.
fn places(len: usize) -> Vec<(BigUint, Option<usize>)> {
    let mut out: Vec<_> = (0..len).map(|i| (BigUint::from(i), Some(i))).collect();
    out.extend([BigUint::from(len), pow2(63), pow2(64) - 1u8, pow2(64), pow2(200) + 1u8].map(|i| (i, None)));
    out
}

#[test]
fn sizes() {
    let big = |n: usize| BigUint::from(n);
    let (v, d) = (naturals(), integers().into_iter().collect::<VecDeque<BigInt>>());
    let words = vec!["a".to_owned(), "b".to_owned()];
    let map: HashMap<String, U256> = HashMap::from([("k".to_owned(), U256::MAX)]);
    let set: HashSet<String> = words.iter().cloned().collect();
    let expected = [big(v.len()), big(2), big(d.len()), big(1), big(2), pow2(64) + v.len()];
    assert_eq!(coll_sizes(&v, &words, &d, &map, &set), expected);
    let none = coll_sizes(Vec::new(), Vec::<String>::new(), VecDeque::new(), HashMap::new(), HashSet::new());
    assert_eq!(none, vec![BigUint::default(); 6]);
    no_leaks("sizes", || coll_sizes(&v, &words, &d, &map, &set));
}

#[test]
fn reads_by_index() {
    let v = naturals();
    let integers: VecDeque<BigInt> = integers().into();
    let deque: VecDeque<BigUint> = v.iter().cloned().collect();
    let fallback = pow2(300);
    for (i, at) in places(v.len()) {
        let expected = at.map(|at| v[at].clone());
        assert_eq!(coll_get(&v, &i), expected, "{i}");
        assert_eq!(coll_get_d(&v, &i, &fallback), expected.clone().unwrap_or(fallback.clone()), "{i}");
        assert_eq!(coll_deque_get_d(&deque, &i, &fallback), expected.clone().unwrap_or(fallback.clone()), "{i}");
        assert_eq!(coll_index(&v, &i), expected.unwrap_or(pow2(100)), "{i}");
    }
    for (i, at) in places(integers.len()) {
        assert_eq!(coll_deque_get(&integers, &i), at.map(|at| integers[at].clone()), "{i}");
    }
    assert_eq!(coll_sum(&v), v.iter().sum::<BigUint>());
    no_leaks("reads by index", || {
        coll_get(&v, pow2(200));
        coll_get(&v, BigUint::from(20u8));
        coll_get_d(&v, pow2(200), &fallback);
        coll_index(&v, BigUint::from(20u8));
        coll_sum(&v);
        coll_deque_get(&integers, pow2(64));
    });
}

#[test]
fn changes_by_index() {
    let v = naturals();
    let n = pow2(150) + 3u8;
    for (i, at) in places(v.len()) {
        let mut expected = v.clone();
        if let Some(at) = at {
            expected[at] = n.clone();
        }
        assert_eq!(coll_set(&v, &i, &n), expected, "{i}");
        assert_eq!(coll_set(v.clone(), &i, &n), expected, "{i}");
        assert_eq!(coll_truncate(&v, &i), v[..at.unwrap_or(v.len())], "{i}");
    }
    no_leaks("changes by index", || {
        coll_set(&v, BigUint::from(3u8), &n);
        coll_set(v.clone(), pow2(64), &n);
        coll_truncate(v.clone(), BigUint::from(3u8));
        coll_truncate(v.clone(), pow2(64));
    });
}

/// The tests that Lean functions make of the elements return Lean's `Bool`.
#[test]
fn tested_by_a_lean_function() {
    let v = naturals();
    for n in [BigUint::default(), pow2(64), pow2(511), pow2(600)] {
        let above: Vec<BigUint> = v.iter().filter(|x| **x > n).cloned().collect();
        let (kept, (found, (any, all))) = coll_above(&v, &n);
        assert_eq!((found, any, all), (above.first().cloned(), !above.is_empty(), above.len() == v.len()), "{n}");
        assert_eq!(kept, above, "{n}");
    }
    no_leaks("tests", || coll_above(&v, pow2(64)));
}

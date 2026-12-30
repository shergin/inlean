//! Collections of `import Inlean` that hold the types of `num-bigint` and `ruint`: a number that Lean
//! puts in is the number it reads out, as the block proves, on both sides of the scalar boundary and
//! at every width, without leaks.

mod common;

use common::*;
use inlean_numeric_tests::collections::*;
use std::collections::{HashMap, VecDeque};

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

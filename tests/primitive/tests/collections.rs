//! Collections of `import Inlean` over types whose Rust types the crate chose. The block proves
//! that what is read out of a collection is what was put in; these tests run the same functions,
//! at numbers of one to four limbs, from Rust and computed in Lean. A conversion that has no
//! Rust value for a Lean value panics, and the program stops where a wrong answer would be.

use inlean_primitive::collections::*;
use inlean_primitive::{Big, TOO_WIDE, U256};
use std::collections::{HashMap, VecDeque};
use std::panic::catch_unwind;

/// Runs `f` twice, and checks that the second run left no Lean object behind. The first makes the
/// empty collections of the block, which are made once and kept.
fn no_leaks(what: &str, f: impl Fn()) {
    f();
    let start = inlean::__rt::live_objects();
    f();
    assert_eq!(inlean::__rt::live_objects() - start, 0, "{what} leaked");
}

/// Numbers of one to four limbs, most of them above 2^128.
fn values() -> Vec<U256> {
    vec![
        U256([0; 4]),
        U256([1, 0, 0, 0]),
        U256([0, 0, 1, 0]),
        U256([1, 0, 1, 0]),
        U256([u64::MAX, u64::MAX, u64::MAX, 0]),
        U256([0, 0, 0, 1 << 63]),
        U256([0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210, 7, 0x8000_0000_0000_0001]),
        U256([u64::MAX; 4]),
    ]
}

#[test]
fn pushed_and_read_back() {
    no_leaks("a pushed value", || {
        for x in values() {
            assert_eq!(coll_pushed(Vec::<U256>::new(), x), Some(x));
            // Onto a `Vec` that is lent, which is copied.
            let v = values();
            assert_eq!(coll_pushed(&v, &x), Some(x));
            assert!(coll_pushed_same(&v, x), "{x:?}");
            assert_eq!(v, values());
        }
    });
}

#[test]
fn computed_in_lean_pushed_and_read_back() {
    no_leaks("a computed value", || {
        for a in values() {
            for b in values() {
                assert!(coll_computed_same(a, b), "{a:?} {b:?}");
            }
        }
        for k in [0, 1, 62, 63, 64, 127, 128, 200, 256, 1000] {
            assert!(coll_power_same(k), "2^{k} + 1");
        }
    });
}

#[test]
fn stored_in_a_map() {
    no_leaks("a stored value", || {
        let held: HashMap<String, U256> = values().into_iter().enumerate().map(|(i, x)| (i.to_string(), x)).collect();
        for x in values() {
            assert_eq!(coll_stored(&held, "2", x), Some(x));
            assert!(coll_stored_same(&held, "new", x), "{x:?}");
            assert!(coll_stored_same(HashMap::new(), "", x), "{x:?}");
        }
        // (2^64)^2 and (2^128)^2, given up and changed in place.
        let naturals = HashMap::from([("a".to_owned(), Big(vec![0, 1])), ("b".to_owned(), Big(vec![5]))]);
        let naturals = coll_square(coll_square(naturals, "a"), "a");
        assert_eq!(naturals["a"], Big(vec![0, 0, 0, 0, 1]));
        assert_eq!(naturals["b"], Big(vec![5]));
    });
}

#[test]
fn compared_by_a_lean_function() {
    no_leaks("a fold", || {
        let mut v = values();
        assert_eq!(coll_largest(&v), (U256([u64::MAX; 4]), Big::from_u64(1)));
        v.pop();
        v.push(v[v.len() - 1]);
        assert_eq!(coll_largest(&v), (v[v.len() - 1], Big::from_u64(2)));
    });
}

/// An index is the operation's own `Nat`, whatever the crate has for one: as an index it may be a
/// number that no place is, and as an element it is the crate's.
#[test]
fn sizes_and_indices() {
    no_leaks("indices", || {
        let v = values();
        let seven = U256([7, 0, 0, 0]);
        for (i, x) in v.iter().enumerate() {
            assert_eq!(coll_at(&v, Big::from_u64(i as u64)), (Some(*x), *x));
        }
        // 2^64 and 2^64 + 1: the low limb is a place that exists.
        for i in [Big::from_u64(v.len() as u64), Big(vec![0, 1]), Big(vec![1, 1]), Big(vec![u64::MAX])] {
            assert_eq!(coll_at(&v, &i), (None, seven), "{i:?}");
        }
        let d = VecDeque::from([Big(vec![0, 0, 5])]);
        assert_eq!(coll_replaced(&d, Big::from_u64(0)), (Big(vec![0, 0, 5]), false));
        assert_eq!(coll_replaced(&d, Big(vec![0, 1])), (Big(vec![0, 0, 1]), false));
        assert_eq!(coll_replaced(VecDeque::new(), Big::from_u64(3)), (Big::from_u64(9), true));
    });
}

#[test]
fn a_trusted_function_has_the_crates_nat() {
    no_leaks("a trusted function", || {
        let m = HashMap::from([("a".to_owned(), Big::from_u64(1))]);
        assert_eq!(coll_added(values(), &m, Big::from_u64(10)), Big::from_u64(values().len() as u64 + 11));
        assert_eq!(coll_added(values(), &m, Big(vec![u64::MAX, u64::MAX])), Big(vec![values().len() as u64, 0, 1]));
    });
}

/// `narrowSame` is proved to be `true` for every `k`. Where the number fits the Rust type it is
/// `true`; where it does not, the call panics and returns nothing.
#[test]
fn a_value_that_the_rust_type_does_not_have() {
    no_leaks("a number that fits", || {
        for k in 0..64 {
            assert!(coll_narrow_same(k), "2^{k} + 1");
        }
    });
    for k in [64u8, 100, 127] {
        let payload = catch_unwind(|| coll_narrow_same(k)).expect_err("no panic");
        let message = payload.downcast_ref::<String>().expect("a formatted message");
        assert!(message.contains(TOO_WIDE), "{message}");
    }
    // Later calls work.
    assert!(coll_narrow_same(63));
}

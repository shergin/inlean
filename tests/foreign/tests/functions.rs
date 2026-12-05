//! Trusted functions of this crate that take Lean functions, each against its model: the export
//! that runs the Rust function and the one that runs the model, with the same Lean function,
//! must agree. The Lean functions capture arguments of the export; the Rust functions call them
//! no times, once, twice and many times; `iterate` is generic in what it accumulates. Then a
//! panic inside a Lean function, many threads at once, a lent value accumulated, and that no
//! call leaves a Lean object behind.

use inlean::Nat;
use inlean_foreign::functions::*;
use inlean_foreign::{callbacks, Counter, OVERFLOW};
use std::panic::{catch_unwind, AssertUnwindSafe};

fn nat(text: &str) -> Nat {
    text.parse().unwrap()
}

/// What `f` returns, how many times the Rust functions called back in it, and that it left no
/// Lean object behind. A call is made once before, so that the constants of the block, which
/// are made once and kept, are not counted; a big `Nat` the call returns holds an object of its
/// own, so the count is taken with the result dropped.
fn balanced<T>(mut f: impl FnMut() -> T) -> (T, usize) {
    drop(f());
    let live = inlean::__rt::live_objects();
    let start = callbacks();
    drop(f());
    let calls = callbacks() - start;
    assert_eq!(inlean::__rt::live_objects(), live, "a Lean object was left behind");
    (f(), calls)
}

#[test]
fn a_function_called_twice() {
    for x in [0, 1, 7, u64::MAX - 1, u64::MAX] {
        for k in [0, 1, 1 << 40, u64::MAX] {
            let (result, calls) = balanced(|| twice_add(x, k));
            assert_eq!(result, twice_add_model(x, k), "{x} {k}");
            assert_eq!(result, x.wrapping_add(k).wrapping_add(k));
            assert_eq!(calls, 2);
            assert_eq!(twice_pick(x, k), twice_pick_model(x, k), "{x} {k}");
        }
        // A function that is a constant of the block.
        assert_eq!(twice_square(x), x.wrapping_mul(x).wrapping_mul(x.wrapping_mul(x)));
    }
}

/// A function Lean lends, over an array Lean lends: called once per element, and no times for
/// an empty array.
#[test]
fn a_lent_function_called_per_element() {
    let words: Vec<String> = ["", "a", "bb", "日本", "ccc", "ß", "dd"].iter().map(|s| s.to_string()).collect();
    for n in 0..4u8 {
        let (count, calls) = balanced(|| count_length(&words, n));
        assert_eq!(count, count_length_model(&words, n), "{n}");
        assert_eq!(count, Nat::from(words.iter().filter(|w| w.chars().count() == n as usize).count() as u64));
        assert_eq!(calls, words.len());
    }
    let (count, calls) = balanced(|| count_length(Vec::<String>::new(), 1u8));
    assert_eq!((count, calls), (Nat::from(0u8), 0));
    let many: Vec<String> = (0..10_000).map(|i| "x".repeat(i % 5)).collect();
    let (count, calls) = balanced(|| count_length(&many, 3u8));
    assert_eq!(count, Nat::from(2000u16));
    assert_eq!(calls, 10_000);
}

/// A declaration generic in what it accumulates, at several types.
#[test]
fn a_generic_accumulator() {
    // A string, zero to many steps.
    for n in [0u32, 1, 2, 10, 1000] {
        let (text, calls) = balanced(|| joined(n, ", "));
        assert_eq!(text, joined_model(n, ", "));
        assert_eq!(text, (0..n).map(|i| format!(", {i}")).collect::<String>());
        assert_eq!(calls, n as usize);
    }
    assert_eq!(joined(3u8, "日本"), "日本0日本1日本2");
    // A big number.
    for (n, x) in [(0u8, "7"), (5, "1"), (40, "18446744073709551617"), (64, "340282366920938463463374607431768211456")] {
        let (value, calls) = balanced(|| poly(n, nat(x)));
        assert_eq!(value, poly_model(n, nat(x)), "{n} {x}");
        assert_eq!(calls, n as usize);
    }
    assert_eq!(poly(3u8, 10u8), Nat::from(12u8));
    // A structure of the block.
    for n in [0u8, 1, 30, 100] {
        let start = Pt { x: 1, label: "s".into() };
        let (point, _) = balanced(|| walk(n, start.clone()));
        assert_eq!(point, walk_model(n, start.clone()), "{n}");
    }
    // Arrays of arrays.
    let (table, calls) = balanced(|| rows(5u8, 3));
    assert_eq!(table, rows_model(5u8, 3));
    assert_eq!(table[4], vec![0, 4, 8]);
    assert_eq!(calls, 5);
    assert_eq!(rows(0u8, 3), Vec::<Vec<u64>>::new());
    // Two types, each its own.
    assert_eq!(swapped("s", 9u8), (Nat::from(9u8), "s".to_owned()));
    assert_eq!(swapped("", nat("18446744073709551616")), (nat("18446744073709551616"), String::new()));
}

/// A foreign value accumulated: the Lean function calls another trusted function for each step.
/// Passed by reference, the caller's value is lent, and the first step that changes it changes a
/// copy.
#[test]
fn a_foreign_value_accumulated() {
    let (counter, calls) = balanced(|| bump(Counter::new(5), 10u8));
    assert_eq!(counter, Counter::new(15));
    assert_eq!(calls, 10);
    let mine = Counter::new(1);
    let (counter, _) = balanced(|| bump(&mine, 3u8));
    assert_eq!(counter, Counter::new(4));
    assert_eq!(mine, Counter::new(1), "the caller's value is untouched");
    let (counter, calls) = balanced(|| bump(&mine, 0u8));
    assert_eq!((counter, calls), (Counter::new(1), 0));
    assert_eq!(bump_value(Counter::new(0), 1000u16), Nat::from(1000u16));
}

/// Results of other types: a pair of strings, and an `Except` that ends at the first error.
#[test]
fn results_of_other_types() {
    for (a, b) in [(0u8, 1u8), (9, 200)] {
        assert_eq!(both_show(a, b, "#"), both_show_model(a, b, "#"));
    }
    assert_eq!(both_show(nat("18446744073709551616"), 0u8, ""), ("18446744073709551616".to_owned(), "0".to_owned()));
    let cases: [(&[u64], u64); 5] = [(&[], 0), (&[2, 4, 6], 0), (&[2, 3, 4], 0), (&[2, 3, 4], 3), (&[8, 9, 10, 11], 9)];
    for (xs, limit) in cases {
        let (result, calls) = balanced(|| halves(xs.to_vec(), limit));
        assert_eq!(result, halves_model(xs.to_vec(), limit), "{xs:?} {limit}");
        let expected = xs.iter().position(|x| x % 2 == 1 && *x > limit).map_or(xs.len(), |i| i + 1);
        assert_eq!(calls, expected, "{xs:?} {limit}: calls up to the first error");
    }
    assert_eq!(halves(vec![2, 3], 0), Err("odd 3".to_owned()));
}

/// A panic in a trusted function that a Lean function calls, inside a trusted function that
/// called the Lean function: it reaches the caller of the export as a Rust panic, through both
/// Rust functions and the code between them. The caller's lent value is untouched, and later
/// calls work.
///
/// What can be lost is what the Lean code in flight owned when it unwound. Here nothing is: the
/// step that panicked had given its `Counter` to `Counter.incr`, whose shim took the Rust value
/// out of its object before the Rust function ran, so the unwinding drops it; the step's number
/// is small and is no object; and the Lean function is lent, so its object stays the caller's.
#[test]
fn a_panic_inside_a_lean_function() {
    let message = |f: &mut dyn FnMut()| {
        let payload = catch_unwind(AssertUnwindSafe(f)).expect_err("no panic");
        payload.downcast_ref::<String>().cloned().or_else(|| payload.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default()
    };
    let max = u64::MAX;
    let start = callbacks();
    assert!(message(&mut || drop(bump(Counter::new(max - 2), 5u8))).contains(OVERFLOW));
    assert_eq!(callbacks() - start, 3, "the third step panicked, and there was no fourth");
    let mine = Counter::new(max);
    let live = inlean::__rt::live_objects();
    assert!(message(&mut || drop(bump(&mine, 1u8))).contains(OVERFLOW));
    let lost = inlean::__rt::live_objects() - live;
    assert_eq!(mine, Counter::new(max));
    assert_eq!(lost, 0, "Lean objects were lost");
    // Later calls work, and leave nothing.
    let (counter, _) = balanced(|| bump(Counter::new(1), 2u8));
    assert_eq!(counter, Counter::new(3));
    assert_eq!(twice_add(1, 1), 3);
}

/// Many threads call the exports at once, each with Lean functions of its own and with the
/// one the block keeps as a constant.
#[test]
fn threads_at_once() {
    std::thread::scope(|scope| {
        for t in 0..8u64 {
            scope.spawn(move || {
                for k in 0..200u64 {
                    assert_eq!(twice_add(k, t), k + 2 * t);
                    assert_eq!(twice_square(k), k.pow(4));
                    assert_eq!(joined((k % 7) as u8, "-"), joined_model((k % 7) as u8, "-"));
                    assert_eq!(bump(Counter::new(t), k as u16), Counter::new(t + k));
                }
                let (_, calls) = balanced(|| poly(20u8, nat("12345678901234567890")));
                assert_eq!(calls, 20);
            });
        }
    });
}

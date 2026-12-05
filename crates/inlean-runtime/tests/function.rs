//! A Lean function that a declaration bound to Rust takes, as the Rust function sees it: a
//! [`Function`] that the generated code wraps in a Rust closure, and a [`Generic`] for a value
//! of a type the declaration is generic in. Then the operations of the collections that take
//! a function, each against the same work done by the standard collection directly.
//!
//! The Lean functions here are closures of the runtime around Rust functions written the way
//! Lean's compiled code is: they own their arguments and return an object. The Rust closures
//! are written the way the generator writes them (`callback` in `emit.rs`), so the whole path
//! runs, under Miri too, without Lean.

use inlean_runtime::codec::{self, Codec, Value};
use inlean_runtime::collections::{hash_map, hash_set, vec, vec_deque};
use inlean_runtime::*;
use std::cell::Cell;
use std::collections::{HashMap, HashSet, VecDeque};
use std::mem::ManuallyDrop;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::Arc;

fn assert_balanced(f: impl FnOnce()) {
    let start = live_objects();
    f();
    assert_eq!(live_objects(), start, "objects leaked");
}

thread_local! {
    /// How many times a Lean function below ran on this thread.
    static CALLS: Cell<usize> = const { Cell::new(0) };
}

fn calls() -> usize {
    CALLS.with(Cell::get)
}

fn called() {
    CALLS.with(|c| c.set(c.get() + 1));
}

/// `fun (k : Nat) (x : Nat) => x + k`, compiled: `k` is stored in the closure.
unsafe fn add_stored(k: Obj, x: Obj) -> Obj {
    called();
    let sum = nat::nat_add(x, k);
    dec(k);
    dec(x);
    sum
}

/// The closure `(· + k)` over a `Nat`, with one reference.
fn adder(k: Nat) -> Obj {
    unsafe {
        let f = alloc_closure(add_stored as unsafe fn(Obj, Obj) -> Obj as *const (), 2, 1);
        closure_set(f, 0, k.into_raw());
        f
    }
}

/// `fun (x : UInt64) => x % 3 == 0`, which Lean's closure takes boxed and answers boxed.
unsafe fn by_three(x: Obj) -> Obj {
    called();
    let n = unbox_uint64(x);
    dec(x);
    box_((n % 3 == 0) as usize)
}

/// `fun (x : UInt64) => x * 2 + 1`.
unsafe fn twice_plus_one(x: Obj) -> Obj {
    called();
    let n = unbox_uint64(x);
    dec(x);
    box_uint64(n.wrapping_mul(2).wrapping_add(1))
}

/// `fun (acc : β) (x : UInt64) => (x, acc)`, generic in `β`: the accumulator is a pair of the
/// element and what came before, so the order of the calls shows in the result.
unsafe fn cons(acc: Obj, x: Obj) -> Obj {
    called();
    let pair = alloc_ctor(0, 2, 0, 0);
    ctor_set(pair, 0, x);
    ctor_set(pair, 1, acc);
    pair
}

/// `fun (s : String) => s.length % 2 == 0`.
unsafe fn even_length(s: Obj) -> Obj {
    called();
    let text = <codec::String as Codec>::from_lean(Value::<codec::String>::from_raw(s));
    box_((text.chars().count() % 2 == 0) as usize)
}

/// `fun (k : String) (v : UInt64) => k.length < v`, over a map's entries.
unsafe fn shorter_than(k: Obj, v: Obj) -> Obj {
    called();
    let key = <codec::String as Codec>::from_lean(Value::<codec::String>::from_raw(k));
    let value = unbox_uint64(v);
    dec(v);
    box_(((key.chars().count() as u64) < value) as usize)
}

/// A function that panics on `0`, as Lean code does when it calls a trusted function that panics.
unsafe fn panics_at_zero(x: Obj) -> Obj {
    called();
    let n = unbox_uint64(x);
    dec(x);
    assert!(n != 0, "zero");
    box_(1)
}

fn closure(function: unsafe fn(Obj) -> Obj) -> Obj {
    unsafe { alloc_closure(function as *const (), 1, 0) }
}

fn closure2(function: unsafe fn(Obj, Obj) -> Obj) -> Obj {
    unsafe { alloc_closure(function as *const (), 2, 0) }
}

/// The Rust closure for a `UInt64 → Bool`, as the generator writes it.
fn predicate(f: &Function) -> impl FnMut(&u64) -> bool + '_ {
    move |p0: &u64| unsafe {
        <codec::Bool as Codec>::from_lean(Value::<codec::Bool>::take(
            f.call(&[<codec::UInt64 as Codec>::to_lean(p0).into_object()]),
        ))
    }
}

/// The Rust closure for a `UInt64 → UInt64`.
fn change(f: &Function) -> impl FnMut(&u64) -> u64 + '_ {
    move |p0: &u64| unsafe {
        <codec::UInt64 as Codec>::from_lean(Value::<codec::UInt64>::take(
            f.call(&[<codec::UInt64 as Codec>::to_lean(p0).into_object()]),
        ))
    }
}

/// The Rust closure for a `String → UInt64 → Bool`, over a map's entries.
fn entry_test(f: &Function) -> impl FnMut(&String, &u64) -> bool + '_ {
    move |p0: &String, p1: &u64| unsafe {
        <codec::Bool as Codec>::from_lean(Value::<codec::Bool>::take(f.call(&[
            <codec::String as Codec>::to_lean(p0).into_object(),
            <codec::UInt64 as Codec>::to_lean(p1).into_object(),
        ])))
    }
}

/// The Rust closure for a `String → Bool`.
fn key_test(f: &Function) -> impl FnMut(&String) -> bool + '_ {
    move |p0: &String| unsafe {
        <codec::Bool as Codec>::from_lean(Value::<codec::Bool>::take(
            f.call(&[<codec::String as Codec>::to_lean(p0).into_object()]),
        ))
    }
}

/// The Rust closure for a `β → UInt64 → β`, `β` a type the declaration is generic in.
fn step<'a>(f: &'a Function) -> impl FnMut(Generic<'a, 0>, &u64) -> Generic<'a, 0> + 'a {
    move |p0: Generic<'a, 0>, p1: &u64| unsafe {
        <codec::Generic<'a, 0> as Codec>::from_lean(Value::<codec::Generic<'a, 0>>::take(
            f.call(&[p0.into_raw(), <codec::UInt64 as Codec>::to_lean(p1).into_object()]),
        ))
    }
}

/// The elements of a list of pairs that `cons` made, last call first.
fn conses(mut list: Obj) -> Vec<u64> {
    let mut out = Vec::new();
    unsafe {
        while !is_scalar(list) {
            out.push(unbox_uint64(ctor_get(list, 0)));
            list = ctor_get(list, 1);
        }
    }
    out
}

/// A function Lean gives up is released with its last reference; one it lends is not touched.
/// A function called many times keeps what it stores.
#[test]
fn a_function_is_called_and_kept() {
    assert_balanced(|| {
        let big = Nat::from(u128::MAX);
        // Given up: the `Function` owns the reference and releases it.
        let f = unsafe { Function::from_raw(adder(Nat::from(u64::MAX))) };
        let start = calls();
        for i in 0..100u64 {
            let sum = unsafe { Nat::from_raw(f.call(&[Nat::from(i).into_raw()])) };
            assert_eq!(sum, Nat::from(u64::MAX as u128 + i as u128));
        }
        assert_eq!(calls() - start, 100);
        drop(f);
        // Lent: Lean keeps its reference, which outlives the call.
        let raw = adder(big);
        let lent = ManuallyDrop::new(unsafe { Function::from_raw(raw) });
        let sum = unsafe { Nat::from_raw(lent.call(&[box_(1)])) };
        assert_eq!(sum.to_string(), "340282366920938463463374607431768211456");
        unsafe { assert!(is_exclusive(raw), "the call gave back the reference it took") };
        unsafe { dec(raw) };
        // Never called.
        let f = unsafe { Function::from_raw(closure(by_three)) };
        drop(f);
    });
}

/// More arguments than the closure still takes: the function's result is applied to the rest,
/// as Lean does with a function that returns a function.
#[test]
fn a_function_that_returns_a_function() {
    unsafe fn returns_adder(k: Obj) -> Obj {
        called();
        let f = alloc_closure(add_stored as unsafe fn(Obj, Obj) -> Obj as *const (), 2, 1);
        closure_set(f, 0, k);
        f
    }
    assert_balanced(|| {
        let f = unsafe { Function::from_raw(alloc_closure(returns_adder as unsafe fn(Obj) -> Obj as *const (), 1, 0)) };
        let sum = unsafe { Nat::from_raw(f.call(&[box_(40), box_(2)])) };
        assert_eq!(sum, Nat::from(42u8));
    });
}

/// A value of a type the declaration is generic in: the Lean object, passed on, cloned and
/// dropped by reference counting, and handed back as it is.
#[test]
fn a_generic_value_is_the_lean_object() {
    assert_balanced(|| unsafe {
        let raw = Nat::from(u128::MAX).into_raw();
        let value = Generic::<0>::from_raw(raw);
        let copy = value.clone();
        assert!(!is_exclusive(raw), "a clone is a second reference");
        drop(copy);
        assert!(is_exclusive(raw));
        // Through the codec: the object is the same, in both directions.
        let lean = <codec::Generic<'_, 0> as Codec>::into_lean(value);
        assert_eq!(lean.as_raw(), raw);
        let back = <codec::Generic<'_, 0> as Codec>::from_lean(lean);
        let copied = <codec::Generic<'_, 0> as Codec>::to_lean(&back);
        assert_eq!(copied.as_raw(), raw);
        drop(copied);
        // Lent: the function sees a reference, and the lender's reference stays.
        let lent = ManuallyDrop::new(Value::<codec::Generic<'_, 0>>::from_raw(raw));
        let seen = <codec::Generic<'_, 0> as Codec>::lend(&lent, |g| g.clone().into_raw());
        assert_eq!(seen, raw);
        dec(seen);
        assert_eq!(Nat::from_raw(back.into_raw()), Nat::from(u128::MAX));
        // A number in the pointer bits is a value too, and counting it does nothing.
        let small = Generic::<0>::from_raw(box_(7));
        let small_copy = small.clone();
        assert_eq!(unbox(small_copy.into_raw()), 7);
        drop(small);
    });
}

/// A fold generic in its accumulator, with the closure the generator writes: the elements come
/// front to back, each call gets what the one before returned, and nothing is left over.
#[test]
fn a_fold_by_callback() {
    assert_balanced(|| {
        let f = unsafe { Function::from_raw(closure2(cons)) };
        let elements: Vec<u64> = vec![3, 1 << 40, u64::MAX, 0, 7];
        let start = calls();
        let list = vec::foldl(step(&f), unsafe { Generic::from_raw(box_(0)) }, &elements);
        assert_eq!(calls() - start, elements.len());
        let raw = list.into_raw();
        assert_eq!(conses(raw), elements.iter().rev().copied().collect::<Vec<_>>());
        unsafe { dec(raw) };
        // Zero calls: the accumulator comes back as it went in.
        let init = Nat::from(u128::MAX).into_raw();
        let start = calls();
        let same = vec::foldl(step(&f), unsafe { Generic::from_raw(init) }, &Vec::<u64>::new());
        assert_eq!(calls(), start);
        assert_eq!(same.into_raw(), init);
        unsafe { dec(init) };
        // The same over a deque, a map and a set, in the order each lists.
        let deque: VecDeque<u64> = elements.iter().copied().collect();
        let list = vec_deque::foldl(step(&f), unsafe { Generic::from_raw(box_(0)) }, &deque).into_raw();
        assert_eq!(conses(list), elements.iter().rev().copied().collect::<Vec<_>>());
        unsafe { dec(list) };
        let set: HashSet<u64> = elements.iter().copied().collect();
        let list = hash_set::fold(step(&f), unsafe { Generic::from_raw(box_(0)) }, &set).into_raw();
        let mut listed = conses(list);
        listed.reverse();
        assert_eq!(listed, set.iter().copied().collect::<Vec<_>>());
        unsafe { dec(list) };
    });
}

/// `any`, `all`, `filter`, `map` and `find` over a `Vec<u64>`, each with the closure the
/// generator writes, against the standard library's own. `any` and `all` stop where the
/// standard library stops.
#[test]
fn the_operations_of_a_vec() {
    assert_balanced(|| {
        let test = unsafe { Function::from_raw(closure(by_three)) };
        let double = unsafe { Function::from_raw(closure(twice_plus_one)) };
        let by_three = |x: &u64| x % 3 == 0;
        let cases: Vec<Vec<u64>> = vec![vec![], vec![3], vec![1, 2, 4], (0..200).collect(), vec![u64::MAX, 6, 1 << 63]];
        for elements in cases {
            assert_eq!(vec::any(&elements, predicate(&test)), elements.iter().any(by_three));
            assert_eq!(vec::all(&elements, predicate(&test)), elements.iter().all(by_three));
            assert_eq!(vec::find(&elements, predicate(&test)), elements.iter().copied().find(by_three));
            let start = calls();
            let kept = vec::filter(elements.clone(), predicate(&test));
            assert_eq!(calls() - start, elements.len(), "filter calls once per element");
            assert_eq!(kept, elements.iter().copied().filter(by_three).collect::<Vec<_>>());
            let changed = vec::map(elements.clone(), change(&double));
            assert_eq!(changed, elements.iter().map(|x| x.wrapping_mul(2).wrapping_add(1)).collect::<Vec<_>>());
            // Held in an `Arc` that something else holds: the change is made on a copy.
            let shared = Arc::new(elements.clone());
            let kept = vec::filter(Arc::clone(&shared), predicate(&test));
            assert_eq!(*shared, elements);
            assert_eq!(*kept, elements.iter().copied().filter(by_three).collect::<Vec<_>>());
            let changed = vec::map(Arc::clone(&shared), change(&double));
            assert_eq!(*shared, elements);
            assert_eq!(changed.len(), elements.len());
            // And one that nothing else holds is changed where it is.
            let alone = Arc::new(elements.clone());
            let address = Arc::as_ptr(&alone);
            assert_eq!(Arc::as_ptr(&vec::filter(alone, predicate(&test))), address);
        }
        // `any` stops at the first element that passes, `all` at the first that fails.
        let start = calls();
        assert!(vec::any(&vec![1u64, 3, 4, 6], predicate(&test)));
        assert_eq!(calls() - start, 2);
        let start = calls();
        assert!(!vec::all(&vec![3u64, 6, 7, 9], predicate(&test)));
        assert_eq!(calls() - start, 3);
    });
}

#[test]
fn the_operations_of_a_vec_deque() {
    assert_balanced(|| {
        let test = unsafe { Function::from_raw(closure(by_three)) };
        let double = unsafe { Function::from_raw(closure(twice_plus_one)) };
        let by_three = |x: &u64| x % 3 == 0;
        // Wrapped around inside its buffer, so that the front is not at the start.
        let mut deque: VecDeque<u64> = VecDeque::with_capacity(8);
        for x in 0..6 {
            deque.push_back(x);
        }
        for _ in 0..4 {
            let x = deque.pop_front().unwrap();
            deque.push_back(x + 10);
        }
        assert_eq!(vec_deque::any(&deque, predicate(&test)), deque.iter().any(by_three));
        assert_eq!(vec_deque::all(&deque, predicate(&test)), deque.iter().all(by_three));
        assert_eq!(vec_deque::find(&deque, predicate(&test)), deque.iter().copied().find(by_three));
        assert_eq!(vec_deque::find(&Arc::new(deque.clone()), predicate(&test)), deque.iter().copied().find(by_three));
        let kept = vec_deque::filter(deque.clone(), predicate(&test));
        assert_eq!(kept, deque.iter().copied().filter(by_three).collect::<VecDeque<_>>());
        let changed = vec_deque::map(deque.clone(), change(&double));
        assert_eq!(changed, deque.iter().map(|x| x * 2 + 1).collect::<VecDeque<_>>());
        let empty = VecDeque::<u64>::new();
        assert!(!vec_deque::any(&empty, predicate(&test)));
        assert!(vec_deque::all(&empty, predicate(&test)));
        assert_eq!(vec_deque::find(&empty, predicate(&test)), None);
    });
}

/// A map's entries reach the function as a key and a value; `filter` keeps the order the map
/// lists in, less what it removes, and the fold sees the entries in the order `to_array` gives.
#[test]
fn the_operations_of_a_map_and_a_set() {
    assert_balanced(|| {
        let test = unsafe { Function::from_raw(closure2(shorter_than)) };
        let shorter = |k: &String, v: &u64| (k.chars().count() as u64) < *v;
        let mut map: HashMap<String, u64> = HashMap::new();
        for i in 0..64u64 {
            map.insert("ß".repeat((i % 9) as usize) + &i.to_string(), i % 7);
        }
        assert_eq!(hash_map::any(&map, entry_test(&test)), map.iter().any(|(k, v)| shorter(k, v)));
        assert_eq!(hash_map::all(&map, entry_test(&test)), map.iter().all(|(k, v)| shorter(k, v)));
        let listed: Vec<(String, u64)> = hash_map::to_array(map.clone());
        let kept = hash_map::filter(map.clone(), entry_test(&test));
        let expected: Vec<(String, u64)> = listed.iter().filter(|(k, v)| shorter(k, v)).cloned().collect();
        assert_eq!(hash_map::to_array(kept.clone()), expected, "the order of the rest is kept");
        let mut reference = map.clone();
        reference.retain(|k, v| shorter(k, v));
        assert_eq!(kept, reference);
        // A fold with a step whose result depends on the order.
        let folded = hash_map::fold(|acc: Vec<String>, k: &String, _: &u64| [acc, vec![k.clone()]].concat(), Vec::new(), &map);
        assert_eq!(folded, listed.iter().map(|(k, _)| k.clone()).collect::<Vec<_>>());

        let even = unsafe { Function::from_raw(closure(even_length)) };
        let set: HashSet<String> = map.keys().cloned().collect();
        let even_length = |k: &String| k.chars().count() % 2 == 0;
        assert_eq!(hash_set::any(&set, key_test(&even)), set.iter().any(even_length));
        assert_eq!(hash_set::all(&set, key_test(&even)), set.iter().all(even_length));
        let listed = hash_set::to_array(set.clone());
        let kept = hash_set::filter(set.clone(), key_test(&even));
        let expected: Vec<String> = listed.iter().filter(|k| even_length(k)).cloned().collect();
        assert_eq!(hash_set::to_array(kept), expected);
        let folded = hash_set::fold(|n: usize, k: &String| n.wrapping_mul(31).wrapping_add(k.len()), 0, &set);
        assert_eq!(folded, listed.iter().fold(0, |n: usize, k| n.wrapping_mul(31).wrapping_add(k.len())));
        // Held in an `Arc`.
        let shared = Arc::new(map.clone());
        let kept = hash_map::filter(Arc::clone(&shared), |k: &String, v: &u64| shorter(k, v));
        assert_eq!(*shared, map);
        assert_eq!(*kept, reference);
    });
}

/// A panic in the function unwinds through the closure and the collection's code. Each call
/// took its own reference to the closure, and the closure gave it up before the function ran,
/// so the closure is released as usual; what the panicking function owned is what is lost.
#[test]
fn a_panic_in_the_function() {
    let start = live_objects();
    let f = unsafe { Function::from_raw(closure(panics_at_zero)) };
    let elements: Vec<u64> = vec![5, 4, 0, 3];
    let before = calls();
    let result = catch_unwind(AssertUnwindSafe(|| vec::filter(elements.clone(), predicate(&f))));
    assert!(result.is_err());
    assert_eq!(calls() - before, 3, "the third call panicked and there was no fourth");
    // The same function works afterwards, and a lent one too.
    assert!(vec::all(&vec![1u64, 2], predicate(&f)));
    let shared = Arc::new(elements.clone());
    let result = catch_unwind(AssertUnwindSafe(|| vec::map(Arc::clone(&shared), |x: &u64| {
        assert!(*x != 0, "zero");
        *x
    })));
    assert!(result.is_err());
    assert_eq!(*shared, elements, "the shared collection is untouched");
    drop(f);
    // The argument the panicking function took was a boxed `UInt64`, which it released
    // before it panicked: nothing is left.
    assert_eq!(live_objects(), start);
}

//! `Codec::lend`: the Rust form of a Lean value that is only lent, as a function bound to a Lean
//! declaration receives an argument Lean passes with `@&`. The lender keeps its reference: after
//! the call the value is still there, unchanged, and it is released exactly once, by its owner.
//! The codecs whose objects hold the Rust value lend it without a copy; the default copies.

use inlean_runtime::codec::{self, Array, ByteArray, FloatArray, Opaque};
use inlean_runtime::array::{array_push, mk_empty_array_with_capacity};
use inlean_runtime::nat::usize_to_nat;
use inlean_runtime::{alloc_ctor, ctor_set, inc, is_exclusive, live_objects, Codec, Int, Nat, Value};
use std::cell::Cell;

/// Runs `f` and checks that it leaves the number of live objects unchanged.
fn balanced<T>(f: impl FnOnce() -> T) -> T {
    let start = live_objects();
    let out = f();
    assert_eq!(live_objects(), start, "objects leaked or freed twice");
    out
}

/// Lends `value` to `f`, checks that the value keeps its reference and is unchanged after the
/// call (by reading it back out with `from_lean`), and returns what `f` returned.
fn lend_and_keep<C: Codec, R>(value: Value<C>, f: impl FnOnce(&C::Rust) -> R) -> (R, C::Rust) {
    let out = C::lend(&value, f);
    (out, C::from_lean(value))
}

#[test]
fn a_small_and_a_big_nat() {
    balanced(|| {
        let (out, back) = lend_and_keep(codec::Nat::into_lean(Nat::from(42u8)), |n: &Nat| n.to_string());
        assert_eq!((out.as_str(), back), ("42", Nat::from(42u8)));
        let big = Nat::from_limbs(&[1, 2, 3]);
        let value = codec::Nat::into_lean(big.clone());
        let raw = value.as_raw();
        let (same, back) = lend_and_keep(value, |n: &Nat| n.as_raw() == raw && n.to_limbs() == [1, 2, 3]);
        assert!(same, "the lent `Nat` is the object itself");
        assert_eq!(back, big);
        // A clone made inside the call is a reference of its own, released by its own drop.
        let value = codec::Nat::into_lean(Nat::from_limbs(&[7, 7]));
        let kept = codec::Nat::lend(&value, Nat::clone);
        drop(value);
        assert_eq!(kept.to_limbs(), [7, 7]);
    });
}

#[test]
fn an_int() {
    balanced(|| {
        for i in [0i128, -1, i64::MIN as i128 - 1, i128::MAX] {
            let (out, back) = lend_and_keep(codec::Int::into_lean(Int::from(i)), |n: &Int| i128::try_from(n).unwrap());
            assert_eq!(out, i);
            assert_eq!(back, Int::from(i));
        }
    });
}

#[test]
fn a_string_is_lent_in_place() {
    balanced(|| {
        let s = "lent".repeat(10);
        let p = s.as_ptr();
        let value = codec::String::into_lean(s);
        let (seen, back) = lend_and_keep(value, |t: &String| (t.as_ptr(), t.clone()));
        assert_eq!(seen.0, p, "the reference points into the object");
        assert_eq!(seen.1, "lent".repeat(10));
        assert_eq!(back.as_ptr(), p, "and the value is still the one moved in");
        // `&String` gives a `&str` parameter.
        fn takes_str(s: &str) -> usize {
            s.len()
        }
        let value = codec::String::into_lean("abc".to_owned());
        assert_eq!(codec::String::lend(&value, |s| takes_str(s)), 3);
    });
}

#[test]
fn byte_and_float_arrays_are_lent_in_place() {
    balanced(|| {
        let bytes = vec![1u8, 2, 3];
        let p = bytes.as_ptr();
        let (seen, back) = lend_and_keep(ByteArray::into_lean(bytes), |b: &Vec<u8>| (b.as_ptr(), b.iter().map(|x| *x as u32).sum::<u32>()));
        assert_eq!(seen, (p, 6));
        assert_eq!(back, [1, 2, 3]);
        // `&Vec<u8>` gives a `&[u8]` parameter.
        fn takes_slice(b: &[u8]) -> usize {
            b.len()
        }
        let value = ByteArray::into_lean(Vec::new());
        assert_eq!(ByteArray::lend(&value, |b| takes_slice(b)), 0);
        let floats = vec![0.5f64, -1.0];
        let p = floats.as_ptr();
        let (seen, back) = lend_and_keep(FloatArray::into_lean(floats), |f: &Vec<f64>| (f.as_ptr(), f.iter().sum::<f64>()));
        assert_eq!(seen, (p, -0.5));
        assert_eq!(back, [0.5, -1.0]);
    });
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Counts {
    clones: usize,
    drops: usize,
}

thread_local! {
    static COUNTS: Cell<Counts> = const { Cell::new(Counts { clones: 0, drops: 0 }) };
}

fn counts() -> Counts {
    COUNTS.with(Cell::get)
}

fn since(start: Counts) -> Counts {
    let now = counts();
    Counts { clones: now.clones - start.clones, drops: now.drops - start.drops }
}

/// A value that counts its clones and drops.
#[derive(Debug, PartialEq)]
struct Held(String);

impl Clone for Held {
    fn clone(&self) -> Held {
        COUNTS.with(|c| c.set(Counts { clones: c.get().clones + 1, ..c.get() }));
        Held(self.0.clone())
    }
}

impl Drop for Held {
    fn drop(&mut self) {
        COUNTS.with(|c| c.set(Counts { drops: c.get().drops + 1, ..c.get() }));
    }
}

#[test]
fn an_opaque_value_is_lent_without_a_clone() {
    balanced(|| {
        let start = counts();
        let held = Held("x".repeat(30));
        let p = held.0.as_ptr();
        let value = Opaque::<Held>::into_lean(held);
        let (seen, back) = lend_and_keep(value, |h: &Held| h.0.as_ptr());
        assert_eq!(seen, p, "the reference points into the object");
        assert_eq!(back.0.as_ptr(), p);
        assert_eq!(since(start), Counts::default(), "no clone, no drop");
        drop(back);
        assert_eq!(since(start), Counts { clones: 0, drops: 1 }, "dropped once, by its owner");
    });
}

/// Lending a value whose object has other references: nothing is cloned or taken, and each
/// holder still has it.
#[test]
fn a_shared_value_is_lent() {
    balanced(|| {
        let start = counts();
        let value = Opaque::<Held>::into_lean(Held("s".into()));
        let other = value.retain();
        assert!(!unsafe { is_exclusive(value.as_raw()) });
        let seen = Opaque::<Held>::lend(&value, |h| h.0.clone());
        assert_eq!(seen, "s");
        assert_eq!(since(start), Counts::default());
        drop(value);
        assert_eq!(since(start), Counts::default(), "the other holder keeps it");
        assert!(unsafe { is_exclusive(other.as_raw()) });
        let back = Opaque::<Held>::from_lean(other);
        assert_eq!(back.0, "s");
        assert_eq!(since(start), Counts::default(), "taken out without a clone");
        drop(back);
        assert_eq!(since(start).drops, 1);
        // The same for a string the lender shares.
        let value = codec::String::into_lean("shared".to_owned());
        let other = value.retain();
        assert_eq!(codec::String::lend(&value, |s| s.len()), 6);
        drop(value);
        assert_eq!(codec::String::from_lean(other), "shared");
    });
}

/// The default copies the value out for the call: the copy is gone after it, and the lender's
/// value is intact. For an array of held values, each element is cloned for the copy.
#[test]
fn the_default_copies() {
    balanced(|| {
        let names = vec!["a".to_owned(), "b".to_owned()];
        let value = Array::<codec::String>::into_lean(names.clone());
        let (seen, back) = lend_and_keep(value, |v: &Vec<String>| v.join("+"));
        assert_eq!(seen, "a+b");
        assert_eq!(back, names);

        let start = counts();
        let value = Array::<Opaque<Held>>::into_lean(vec![Held("p".into()), Held("q".into())]);
        let lens = Array::<Opaque<Held>>::lend(&value, |v| v.iter().map(|h| h.0.len()).sum::<usize>());
        assert_eq!(lens, 2);
        assert_eq!(since(start), Counts { clones: 2, drops: 2 }, "two clones for the copy, dropped after the call");
        let back = Array::<Opaque<Held>>::from_lean(value);
        assert_eq!(since(start), Counts { clones: 2, drops: 2 }, "the lender's values moved out");
        assert_eq!(back.iter().map(|h| h.0.as_str()).collect::<Vec<_>>(), ["p", "q"]);

        let value = codec::Option::<codec::String>::into_lean(Some("o".to_owned()));
        let (seen, back) = lend_and_keep(value, |o: &Option<String>| o.clone());
        assert_eq!((seen, back), (Some("o".to_owned()), Some("o".to_owned())));
        let value = codec::Option::<codec::String>::into_lean(None);
        let (seen, back) = lend_and_keep(value, |o: &Option<String>| o.is_none());
        assert!(seen);
        assert_eq!(back, None);

        // A scalar.
        let value = codec::UInt64::into_lean(u64::MAX);
        assert_eq!(codec::UInt64::lend(&value, |x| *x), u64::MAX);
        let value = codec::Bool::into_lean(true);
        assert!(codec::Bool::lend(&value, |b| *b));
    });
}

/// `Value::retain` is the same value with a reference of its own; for a scalar it is the value.
#[test]
fn retain() {
    balanced(|| {
        let value = codec::String::into_lean("r".to_owned());
        let start = live_objects();
        let other = value.retain();
        assert_eq!(other.as_raw(), value.as_raw());
        assert_eq!(live_objects(), start, "no new object");
        assert!(!unsafe { is_exclusive(value.as_raw()) });
        drop(other);
        assert!(unsafe { is_exclusive(value.as_raw()) });
        unsafe { inc(value.as_raw()) };
        let third = unsafe { Value::<codec::String>::from_raw(value.as_raw()) };
        drop(third);
        let scalar = codec::UInt32::into_lean(7);
        let copy = scalar.retain();
        assert_eq!(copy.as_raw(), 7);
    });
}

/// The assertion the shims emit for a held type a trusted function returns: it compiles for a
/// `Sync` type.
#[test]
fn returned_by_a_trusted_function_compiles_for_sync_types() {
    codec::returned_by_a_trusted_function::<String>();
    codec::returned_by_a_trusted_function::<std::sync::Arc<Vec<u8>>>();
    codec::returned_by_a_trusted_function::<Held>();
}

// `Codec::lent`: the Lean value of a Rust value that the caller of an exported function lends
// for the call. For a codec whose object holds the Rust value, the object stands for the
// caller's value without holding it; any other codec converts, as `to_lean` does.

/// The lent object stands for the caller's value: `Codec::lend` gives the caller's own address,
/// and freeing the object leaves the value alone.
#[test]
fn a_lent_opaque_value_is_the_callers() {
    balanced(|| {
        let start = counts();
        let held = Held("lent".repeat(10));
        let value = unsafe { Opaque::<Held>::lent(&held) };
        let seen = Opaque::<Held>::lend(&value, |h: &Held| std::ptr::from_ref(h));
        assert_eq!(seen, std::ptr::from_ref(&held), "the caller's own value");
        assert!(unsafe { is_exclusive(value.as_raw()) });
        drop(value);
        assert_eq!(since(start), Counts::default(), "neither cloned nor dropped");
        assert_eq!(held.0, "lent".repeat(10));
        drop(held);
        assert_eq!(since(start), Counts { clones: 0, drops: 1 });
    });
}

/// `from_lean` on a lent object, even one nothing else refers to, clones: the value is not
/// the object's to give.
#[test]
fn taking_a_lent_value_out_clones_it() {
    balanced(|| {
        let start = counts();
        let held = Held("caller".to_owned());
        let p = held.0.as_ptr();
        let value = unsafe { Opaque::<Held>::lent(&held) };
        assert!(unsafe { is_exclusive(value.as_raw()) });
        let taken = Opaque::<Held>::from_lean(value);
        assert_eq!(taken, held);
        assert_ne!(taken.0.as_ptr(), p, "a clone");
        assert_eq!(since(start), Counts { clones: 1, drops: 0 });
        drop(taken);
        assert_eq!(held.0.as_ptr(), p, "the caller's value is untouched");
        assert_eq!(since(start), Counts { clones: 1, drops: 1 });
    });
}

/// A lent object that Lean shares: every reference reads the caller's value, a value taken out
/// is a clone, and when the last reference goes the object is freed and the caller's value is
/// not dropped.
#[test]
fn a_shared_lent_object() {
    balanced(|| {
        let start = counts();
        let held = Held("shared".to_owned());
        let value = unsafe { Opaque::<Held>::lent(&held) };
        let other = value.retain();
        let third = value.retain();
        assert!(!unsafe { is_exclusive(value.as_raw()) });
        for v in [&value, &other, &third] {
            assert_eq!(Opaque::<Held>::lend(v, |h: &Held| std::ptr::from_ref(h)), std::ptr::from_ref(&held));
        }
        let taken = Opaque::<Held>::from_lean(other);
        assert_eq!(taken.0, "shared");
        drop(value);
        drop(third);
        assert_eq!(since(start), Counts { clones: 1, drops: 0 }, "the clone taken out, nothing dropped");
        drop(taken);
        assert_eq!(held.0, "shared");
        assert_eq!(since(start), Counts { clones: 1, drops: 1 });
    });
}

/// Lent objects inside an array, an option and a pair built by hand, as Lean would build them:
/// converting the whole clones each lent element once, and frees every object.
#[test]
fn lent_values_inside_what_is_returned() {
    balanced(|| {
        let start = counts();
        let a = Held("a".to_owned());
        let b = Held("b".to_owned());
        unsafe {
            // `#[a, b, a]`
            let mut array = mk_empty_array_with_capacity(usize_to_nat(3));
            for h in [&a, &b, &a] {
                array = array_push(array, Opaque::<Held>::lent(h).into_raw());
            }
            let got = Array::<Opaque<Held>>::from_lean(Value::from_raw(array));
            assert_eq!(got, vec![Held("a".to_owned()), Held("b".to_owned()), Held("a".to_owned())]);
            assert_eq!(since(start).clones, 3);
            drop(got);
            // `some a`
            let some = alloc_ctor(1, 1, 0, 0);
            ctor_set(some, 0, Opaque::<Held>::lent(&a).into_raw());
            let got = codec::Option::<Opaque<Held>>::from_lean(Value::from_raw(some));
            assert_eq!(got, Some(Held("a".to_owned())));
            drop(got);
            // `(a, a)`, both fields the same object.
            let lent = Opaque::<Held>::lent(&a);
            let shared = lent.retain();
            let pair = alloc_ctor(0, 2, 0, 0);
            ctor_set(pair, 0, lent.into_raw());
            ctor_set(pair, 1, shared.into_raw());
            let got = codec::Prod::<Opaque<Held>, Opaque<Held>>::from_lean(Value::from_raw(pair));
            assert_eq!(got, (Held("a".to_owned()), Held("a".to_owned())));
            drop(got);
        }
        // Three, one and two clones, and the eight `Held` the comparisons made; each dropped.
        let c = since(start);
        assert_eq!(c.clones, 6, "{c:?}");
        assert_eq!(c.drops, 6 + 6, "{c:?}");
        assert_eq!((a.0.as_str(), b.0.as_str()), ("a", "b"));
    });
}

/// A codec that converts lends as `to_lean` does: a `String` is copied into an object of its
/// own, and so is a big `Nat`, and the caller's value is untouched.
#[test]
fn a_converting_codec_lends_a_copy() {
    balanced(|| {
        let text = "converted".to_owned();
        let value = unsafe { codec::String::lent(&text) };
        assert_eq!(codec::String::lend(&value, |s: &String| s.as_ptr() == text.as_ptr()), false);
        assert_eq!(codec::String::from_lean(value), text);
        let big = Nat::from_limbs(&[1, 2, 3]);
        let value = unsafe { codec::Nat::lent(&big) };
        // A big `Nat` is copied into an object of its own: the caller's is never counted.
        assert_ne!(value.as_raw(), big.as_raw());
        assert!(unsafe { is_exclusive(big.as_raw()) && is_exclusive(value.as_raw()) });
        assert_eq!(codec::Nat::from_lean(value), big);
        assert_eq!(big.to_limbs(), [1, 2, 3]);
        let small = Nat::from(5u8);
        let value = unsafe { codec::Nat::lent(&small) };
        assert_eq!(codec::Nat::from_lean(value), small);
        // Through `Pass::lend`, as an exported function calls it.
        let value: Value<codec::String> = unsafe { inlean_runtime::Pass::lend::<codec::String>(&text) };
        assert_eq!(codec::String::from_lean(value), "converted");
        let held = Held("p".to_owned());
        let value: Value<Opaque<Held>> = unsafe { inlean_runtime::Pass::lend::<Opaque<Held>>(&held) };
        assert_eq!(Opaque::<Held>::lend(&value, |h: &Held| std::ptr::from_ref(h)), std::ptr::from_ref(&held));
        drop(value);
        let boxed = Box::new(Held("q".to_owned()));
        let value: Value<Opaque<Held>> = unsafe { inlean_runtime::Pass::lend::<Opaque<Held>>(&boxed) };
        assert_eq!(Opaque::<Held>::lend(&value, |h: &Held| std::ptr::from_ref(h)), std::ptr::from_ref(&*boxed));
        drop(value);
        let rc = std::rc::Rc::new(Held("r".to_owned()));
        let value: Value<Opaque<Held>> = unsafe { inlean_runtime::Pass::lend::<Opaque<Held>>(&rc) };
        assert_eq!(Opaque::<Held>::from_lean(value), Held("r".to_owned()));
        assert_eq!(std::rc::Rc::strong_count(&rc), 1);
        let arc = std::sync::Arc::new(Held("s".to_owned()));
        let value: Value<Opaque<Held>> = unsafe { inlean_runtime::Pass::lend::<Opaque<Held>>(&arc) };
        assert_eq!(Opaque::<Held>::lend(&value, |h: &Held| h.0.clone()), "s");
    });
}

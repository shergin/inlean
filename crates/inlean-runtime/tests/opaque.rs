//! `codec::Opaque<T>`: a Rust value in a Lean object. It moves in and out, is cloned when the
//! caller keeps it or when the object is shared, and is dropped exactly once, when the last
//! reference to the object goes, through `dec` or by dropping a `Value`. `Opaque::update` changes
//! the value inside its object, or on a copy when the object is shared or only lent.

use inlean_runtime::codec::{Array, Opaque};
use inlean_runtime::{dec, inc, is_exclusive, live_objects, Codec, Value};
use std::cell::Cell;
use std::panic::{catch_unwind, AssertUnwindSafe};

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

/// The counts of what `f` does, with its result.
fn counting<T>(f: impl FnOnce() -> T) -> (T, Counts) {
    let start = counts();
    let out = f();
    let now = counts();
    (out, Counts { clones: now.clones - start.clones, drops: now.drops - start.drops })
}

/// Runs `f` and checks that it leaves the number of live objects unchanged.
fn balanced<T>(f: impl FnOnce() -> T) -> T {
    let start = live_objects();
    let out = f();
    assert_eq!(live_objects(), start, "objects leaked");
    out
}

fn cloned() {
    COUNTS.with(|c| c.set(Counts { clones: c.get().clones + 1, ..c.get() }));
}

fn dropped() {
    COUNTS.with(|c| c.set(Counts { drops: c.get().drops + 1, ..c.get() }));
}

/// A value with a buffer, which shows whether it was moved or cloned.
#[derive(Debug, PartialEq)]
struct Text(String);

impl Clone for Text {
    fn clone(&self) -> Text {
        cloned();
        Text(self.0.clone())
    }
}

impl Drop for Text {
    fn drop(&mut self) {
        dropped();
    }
}

/// Aligned to 16 bytes, more than the runtime's blocks.
#[derive(Debug, PartialEq)]
struct Wide {
    n: u128,
    text: String,
}

impl Clone for Wide {
    fn clone(&self) -> Wide {
        cloned();
        Wide { n: self.n, text: self.text.clone() }
    }
}

impl Drop for Wide {
    fn drop(&mut self) {
        dropped();
    }
}

#[derive(Debug, PartialEq)]
struct Zst;

impl Clone for Zst {
    fn clone(&self) -> Zst {
        cloned();
        Zst
    }
}

impl Drop for Zst {
    fn drop(&mut self) {
        dropped();
    }
}

fn text(c: char) -> Text {
    Text(c.to_string().repeat(32))
}

#[test]
fn moves_in_and_out() {
    balanced(|| {
        let t = text('a');
        let p = t.0.as_ptr();
        let (value, c) = counting(|| Opaque::<Text>::into_lean(t));
        assert_eq!(c, Counts::default());
        assert!(unsafe { is_exclusive(value.as_raw()) });
        let (back, c) = counting(|| Opaque::<Text>::from_lean(value));
        assert_eq!(back.0.as_ptr(), p, "the same buffer");
        assert_eq!(c, Counts::default());
    });
}

#[test]
fn one_object_per_value() {
    let start = live_objects();
    let value = Opaque::<Text>::into_lean(text('o'));
    if cfg!(debug_assertions) {
        assert_eq!(live_objects() - start, 1);
    }
    drop(value);
    assert_eq!(live_objects(), start);
}

#[test]
fn a_kept_value_is_cloned() {
    balanced(|| {
        let t = text('k');
        let (value, c) = counting(|| Opaque::<Text>::to_lean(&t));
        assert_eq!(c, Counts { clones: 1, drops: 0 });
        let back = Opaque::<Text>::from_lean(value);
        assert_eq!(back, t);
        assert_ne!(back.0.as_ptr(), t.0.as_ptr());
    });
}

#[test]
fn a_shared_value_is_cloned_and_the_object_stays() {
    balanced(|| {
        let t = text('s');
        let p = t.0.as_ptr();
        let object = Opaque::<Text>::into_lean(t).into_raw();
        unsafe { inc(object) };
        let (first, c) = counting(|| Opaque::<Text>::from_lean(unsafe { Value::from_raw(object) }));
        assert_eq!(c, Counts { clones: 1, drops: 0 });
        assert_ne!(first.0.as_ptr(), p);
        // The other reference is now the only one, so the value moves out.
        assert!(unsafe { is_exclusive(object) });
        let (second, c) = counting(|| Opaque::<Text>::from_lean(unsafe { Value::from_raw(object) }));
        assert_eq!(c, Counts::default());
        assert_eq!(second.0.as_ptr(), p);
        assert_eq!(first, second);
    });
}

#[test]
fn the_last_reference_drops_the_value() {
    balanced(|| {
        // Through `dec`.
        let object = Opaque::<Text>::into_lean(text('d')).into_raw();
        unsafe { inc(object) };
        let ((), c) = counting(|| unsafe { dec(object) });
        assert_eq!(c, Counts::default(), "still referred to");
        let ((), c) = counting(|| unsafe { dec(object) });
        assert_eq!(c, Counts { clones: 0, drops: 1 });
        // By dropping a `Value`.
        let value = Opaque::<Text>::into_lean(text('v'));
        let ((), c) = counting(|| drop(value));
        assert_eq!(c, Counts { clones: 0, drops: 1 });
        // A shared value taken out as a clone: the other reference still owns the original.
        let object = Opaque::<Text>::into_lean(text('w')).into_raw();
        unsafe { inc(object) };
        let (copy, c) = counting(|| Opaque::<Text>::from_lean(unsafe { Value::from_raw(object) }));
        assert_eq!(c, Counts { clones: 1, drops: 0 });
        let ((), c) = counting(|| unsafe { dec(object) });
        assert_eq!(c, Counts { clones: 0, drops: 1 });
        drop(copy);
    });
}

#[test]
fn inside_an_array() {
    balanced(|| {
        let items = vec![text('a'), text('b'), text('c')];
        let ptrs: Vec<_> = items.iter().map(|t| t.0.as_ptr()).collect();
        let (back, c) = counting(|| Array::<Opaque<Text>>::from_lean(Array::<Opaque<Text>>::into_lean(items)));
        assert_eq!(c, Counts::default());
        assert_eq!(back.iter().map(|t| t.0.as_ptr()).collect::<Vec<_>>(), ptrs);
        // Kept by the caller: each element cloned once.
        let (array, c) = counting(|| Array::<Opaque<Text>>::to_lean(&back));
        assert_eq!(c, Counts { clones: 3, drops: 0 });
        // A shared array: its elements are cloned on the way out, and dropped with the array.
        let object = array.into_raw();
        unsafe { inc(object) };
        let (copy, c) = counting(|| Array::<Opaque<Text>>::from_lean(unsafe { Value::from_raw(object) }));
        assert_eq!(c, Counts { clones: 3, drops: 0 });
        assert_eq!(copy, back);
        let ((), c) = counting(|| unsafe { dec(object) });
        assert_eq!(c, Counts { clones: 0, drops: 3 });
        let ((), c) = counting(|| drop(Array::<Opaque<Text>>::into_lean(copy)));
        assert_eq!(c, Counts { clones: 0, drops: 3 });
    });
}

#[test]
fn a_type_aligned_to_sixteen_bytes() {
    assert_eq!(std::mem::align_of::<Wide>(), 16);
    balanced(|| {
        let w = Wide { n: u128::MAX - 1, text: "w".repeat(20) };
        let p = w.text.as_ptr();
        let value = Opaque::<Wide>::into_lean(w);
        let back = Opaque::<Wide>::from_lean(value);
        assert_eq!((back.n, back.text.as_ptr()), (u128::MAX - 1, p));
        let (array, c) = counting(|| Array::<Opaque<Wide>>::to_lean(&vec![back.clone(), back.clone()]));
        assert_eq!(c, Counts { clones: 4, drops: 2 });
        assert_eq!(Array::<Opaque<Wide>>::from_lean(array), vec![back.clone(), back.clone()]);
        let object = Opaque::<Wide>::into_lean(back).into_raw();
        unsafe { inc(object) };
        let copy = Opaque::<Wide>::from_lean(unsafe { Value::from_raw(object) });
        assert_eq!(copy.n, u128::MAX - 1);
        let ((), c) = counting(|| unsafe { dec(object) });
        assert_eq!(c, Counts { clones: 0, drops: 1 });
    });
}

#[test]
fn a_zero_sized_type() {
    assert_eq!(std::mem::size_of::<Zst>(), 0);
    balanced(|| {
        let (back, c) = counting(|| Opaque::<Zst>::from_lean(Opaque::<Zst>::into_lean(Zst)));
        assert_eq!(c, Counts::default());
        let object = Opaque::<Zst>::into_lean(back).into_raw();
        unsafe { inc(object) };
        let (copy, c) = counting(|| Opaque::<Zst>::from_lean(unsafe { Value::from_raw(object) }));
        assert_eq!(c, Counts { clones: 1, drops: 0 });
        let ((), c) = counting(|| unsafe { dec(object) });
        assert_eq!(c, Counts { clones: 0, drops: 1 });
        let (array, c) = counting(|| Array::<Opaque<Zst>>::into_lean(vec![copy, Zst, Zst]));
        assert_eq!(c, Counts::default());
        let ((), c) = counting(|| drop(array));
        assert_eq!(c, Counts { clones: 0, drops: 3 });
    });
}

/// Values of different types in one array of objects are each freed by their own class.
#[test]
fn different_types_are_freed_by_their_own_class() {
    balanced(|| {
        let a = Opaque::<Text>::into_lean(text('x')).into_raw();
        let b = Opaque::<Wide>::into_lean(Wide { n: 1, text: "y".into() }).into_raw();
        let c = Opaque::<Zst>::into_lean(Zst).into_raw();
        let d = Opaque::<Vec<u8>>::into_lean(vec![1, 2, 3]).into_raw();
        let ((), counted) = counting(|| unsafe {
            dec(a);
            dec(b);
            dec(c);
            dec(d);
        });
        assert_eq!(counted, Counts { clones: 0, drops: 3 });
    });
}

// `Opaque::update`: what a function that takes a value and returns one of the same type is called
// through.

/// Nothing else refers to the object: it stays, its value is moved into the change and back, and
/// what the change returns is in it.
#[test]
fn an_update_keeps_an_exclusive_object() {
    balanced(|| {
        let t = text('u');
        let p = t.0.as_ptr();
        let value = Opaque::<Text>::into_lean(t);
        let object = value.as_raw();
        let start = live_objects();
        let (value, c) = counting(|| {
            Opaque::<Text>::update(value, |mut t| {
                assert_eq!(t.0.as_ptr(), p, "the value itself, not a clone");
                assert_eq!(live_objects(), start, "the object is not freed for the change");
                t.0.replace_range(..1, "v");
                t
            })
        });
        assert_eq!(c, Counts::default());
        assert_eq!(value.as_raw(), object, "the same object");
        assert!(unsafe { is_exclusive(object) });
        // The change may return another value than the one it took, which it then drops.
        let (value, c) = counting(|| Opaque::<Text>::update(value, |t| Text(format!("{}!", &t.0[..3]))));
        assert_eq!(c, Counts { clones: 0, drops: 1 });
        assert_eq!((value.as_raw(), live_objects()), (object, start));
        let (back, c) = counting(|| Opaque::<Text>::from_lean(value));
        assert_eq!((back.0.as_str(), c), ("vuu!", Counts::default()));
    });
}

/// Something else refers to the object: the change gets a clone, and its result an object of its
/// own.
#[test]
fn an_update_copies_a_shared_value() {
    balanced(|| {
        let value = Opaque::<Text>::into_lean(text('s'));
        let other = value.retain();
        let (changed, c) = counting(|| {
            Opaque::<Text>::update(value, |mut t| {
                t.0.push('!');
                t
            })
        });
        assert_eq!(c, Counts { clones: 1, drops: 0 });
        assert_ne!(changed.as_raw(), other.as_raw());
        assert!(unsafe { is_exclusive(other.as_raw()) }, "the reference was given up");
        assert_eq!(Opaque::<Text>::lend(&other, |t| t.0.clone()), "s".repeat(32), "the other holder's value");
        assert_eq!(Opaque::<Text>::lend(&changed, |t| t.0.clone()), "s".repeat(32) + "!");
        let ((), c) = counting(|| drop((other, changed)));
        assert_eq!(c, Counts { clones: 0, drops: 2 });
    });
}

/// A lent object stands for the caller's value, which is not changed even where nothing else
/// refers to the object. The result is in an object that holds it.
#[test]
fn an_update_clones_a_lent_value() {
    balanced(|| {
        let t = text('l');
        let p = t.0.as_ptr();
        for shared in [false, true] {
            let value = unsafe { Opaque::<Text>::lent(&t) };
            let other = shared.then(|| value.retain());
            assert_eq!(unsafe { is_exclusive(value.as_raw()) }, !shared);
            let (changed, c) = counting(|| {
                Opaque::<Text>::update(value, |mut t| {
                    assert_ne!(t.0.as_ptr(), p, "a clone");
                    t.0.clear();
                    t
                })
            });
            assert_eq!(c, Counts { clones: 1, drops: 0 }, "shared: {shared}");
            assert_eq!((t.0.as_ptr(), t.0.as_str()), (p, "l".repeat(32).as_str()), "the caller's value");
            drop(other);
            // Not lent: the value moves out.
            let (back, c) = counting(|| Opaque::<Text>::from_lean(changed));
            assert_eq!((back.0.as_str(), c), ("", Counts::default()));
        }
    });
}

/// Updates `value` with a change that panics while it holds the value, and checks that it did.
fn update_that_panics<T: Clone + 'static>(value: Value<Opaque<T>>) {
    let result = catch_unwind(AssertUnwindSafe(|| {
        Opaque::<T>::update(value, |held| {
            let _held = held;
            panic!("no change")
        })
    }));
    let payload = result.err().expect("the panic goes on to the caller");
    assert_eq!(payload.downcast_ref::<&str>(), Some(&"no change"));
}

/// A change that panics has the value, and drops it. The object it came from is freed, without a
/// second drop of what it no longer holds. A shared or a lent object loses one reference, and its
/// value is as it was.
#[test]
fn an_update_that_panics_frees_the_object() {
    balanced(|| {
        let value = Opaque::<Text>::into_lean(text('p'));
        let ((), c) = counting(|| update_that_panics(value));
        assert_eq!(c, Counts { clones: 0, drops: 1 });

        let value = Opaque::<Wide>::into_lean(Wide { n: 1, text: "w".repeat(20) });
        let ((), c) = counting(|| update_that_panics(value));
        assert_eq!(c, Counts { clones: 0, drops: 1 });

        let value = Opaque::<Zst>::into_lean(Zst);
        let ((), c) = counting(|| update_that_panics(value));
        assert_eq!(c, Counts { clones: 0, drops: 1 });

        let value = Opaque::<Text>::into_lean(text('q'));
        let other = value.retain();
        let ((), c) = counting(|| update_that_panics(value));
        assert_eq!(c, Counts { clones: 1, drops: 1 }, "the clone");
        assert!(unsafe { is_exclusive(other.as_raw()) });
        assert_eq!(Opaque::<Text>::from_lean(other).0, "q".repeat(32));

        let t = text('r');
        let value = unsafe { Opaque::<Text>::lent(&t) };
        let ((), c) = counting(|| update_that_panics(value));
        assert_eq!(c, Counts { clones: 1, drops: 1 }, "the clone");
        assert_eq!(t.0, "r".repeat(32));
    });
}

/// A value aligned to more than the runtime's blocks, whose object is a block of its own, and one
/// without a size.
#[test]
fn an_update_of_a_wide_and_of_a_zero_sized_value() {
    balanced(|| {
        let w = Wide { n: u128::MAX - 1, text: "w".repeat(20) };
        let p = w.text.as_ptr();
        let value = Opaque::<Wide>::into_lean(w);
        let object = value.as_raw();
        let (value, c) = counting(|| {
            Opaque::<Wide>::update(value, |mut w| {
                assert_eq!(std::ptr::from_ref(&w).align_offset(16), 0);
                w.n += 1;
                w
            })
        });
        assert_eq!((value.as_raw(), c), (object, Counts::default()));
        let shared = value.retain();
        let changed = Opaque::<Wide>::update(value, |w| Wide { n: 7, text: w.text.clone() });
        assert_ne!(changed.as_raw(), object);
        let (kept, changed) = (Opaque::<Wide>::from_lean(shared), Opaque::<Wide>::from_lean(changed));
        assert_eq!((kept.n, kept.text.as_ptr()), (u128::MAX, p));
        assert_eq!((changed.n, changed.text.as_str()), (7, "w".repeat(20).as_str()));

        let value = Opaque::<Zst>::into_lean(Zst);
        let object = value.as_raw();
        let (value, c) = counting(|| Opaque::<Zst>::update(value, |z| z));
        assert_eq!((value.as_raw(), c), (object, Counts::default()));
        let ((), c) = counting(|| drop(value));
        assert_eq!(c, Counts { clones: 0, drops: 1 });
    });
}

/// An object that was updated is freed by the class of its type, inside another object too.
#[test]
fn an_updated_value_inside_an_array() {
    balanced(|| {
        let items = ['a', 'b'].map(|c| {
            let value = Opaque::<Text>::into_lean(text(c));
            Opaque::<Text>::update(value, |t| Text(t.0.to_uppercase())).into_raw()
        });
        let array = inlean_runtime::array::from_vec(items.to_vec());
        let (back, c) = counting(|| Array::<Opaque<Text>>::from_lean(unsafe { Value::from_raw(array) }));
        assert_eq!(c, Counts::default());
        assert_eq!(back.iter().map(|t| t.0.as_str()).collect::<Vec<_>>(), ["A".repeat(32), "B".repeat(32)]);
    });
}

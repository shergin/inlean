//! `codec::Opaque<T>`: a Rust value in a Lean object. It moves in and out, is cloned when the
//! caller keeps it or when the object is shared, and is dropped exactly once, when the last
//! reference to the object goes, through `dec` or by dropping a `Value`.

use inlean_runtime::codec::{Array, Opaque};
use inlean_runtime::{dec, inc, is_exclusive, live_objects, Codec, Value};
use std::cell::Cell;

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

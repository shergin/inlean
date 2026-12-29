//! `codec::Carried<T>`: a value of a type the caller of an exported function chooses, in a Lean
//! object. It moves in and out, is cloned when the caller keeps it or when the object is shared,
//! and is dropped exactly once. The type may hold a borrow and need not be `Send` or `Sync`.

use inlean_runtime::codec::{Array, Carried, Option as LeanOption, Prod, UInt32};
use inlean_runtime::{dec, inc, is_exclusive, live_objects, Codec, Pass, Value};
use std::cell::Cell;
use std::rc::Rc;

/// Runs `f` and checks that it leaves the number of live objects unchanged.
fn balanced<T>(f: impl FnOnce() -> T) -> T {
    let start = live_objects();
    let out = f();
    assert_eq!(live_objects(), start, "objects leaked");
    out
}

/// Counts its clones and drops in cells of the test's own, which it borrows: so it is a type
/// that is not `'static`, `Send` or `Sync`.
struct Counted<'a> {
    text: String,
    clones: &'a Cell<usize>,
    drops: &'a Cell<usize>,
}

impl Clone for Counted<'_> {
    fn clone(&self) -> Self {
        self.clones.set(self.clones.get() + 1);
        Counted { text: self.text.clone(), clones: self.clones, drops: self.drops }
    }
}

impl Drop for Counted<'_> {
    fn drop(&mut self) {
        self.drops.set(self.drops.get() + 1);
    }
}

/// Two counters, and what makes a value that counts in them.
#[derive(Default)]
struct Counters {
    clones: Cell<usize>,
    drops: Cell<usize>,
}

impl Counters {
    fn value(&self, text: &str) -> Counted<'_> {
        Counted { text: text.to_owned(), clones: &self.clones, drops: &self.drops }
    }

    /// The clones and drops since the last time.
    fn take(&self) -> (usize, usize) {
        (self.clones.take(), self.drops.take())
    }
}

#[test]
fn moves_in_and_out() {
    balanced(|| {
        let text = "moved".repeat(9);
        let at = text.as_ptr();
        let value = Carried::<String>::into_lean(text);
        assert!(unsafe { is_exclusive(value.as_raw()) });
        let back = Carried::<String>::from_lean(value);
        assert_eq!(back.as_ptr(), at, "the same buffer");
        assert_eq!(back, "moved".repeat(9));
    });
}

#[test]
fn a_kept_value_is_cloned() {
    balanced(|| {
        let counters = Counters::default();
        let mine = counters.value("kept");
        let value = Carried::to_lean(&mine);
        assert_eq!(counters.take(), (1, 0));
        let back = Carried::from_lean(value);
        assert_eq!(counters.take(), (0, 0));
        assert_eq!(back.text, mine.text);
        assert_ne!(back.text.as_ptr(), mine.text.as_ptr());
    });
}

#[test]
fn a_shared_value_is_cloned_and_the_object_stays() {
    balanced(|| {
        let counters = Counters::default();
        let mine = counters.value("shared");
        let at = mine.text.as_ptr();
        let object = Carried::into_lean(mine).into_raw();
        unsafe { inc(object) };
        let first = Carried::<Counted>::from_lean(unsafe { Value::from_raw(object) });
        assert_eq!(counters.take(), (1, 0));
        assert_ne!(first.text.as_ptr(), at);
        // The other reference is now the only one, so the value moves out.
        let second = Carried::<Counted>::from_lean(unsafe { Value::from_raw(object) });
        assert_eq!(counters.take(), (0, 0));
        assert_eq!(second.text.as_ptr(), at);
        assert_eq!(first.text, second.text);
    });
}

#[test]
fn the_last_reference_drops_the_value() {
    balanced(|| {
        let counters = Counters::default();
        let object = Carried::into_lean(counters.value("d")).into_raw();
        unsafe {
            inc(object);
            dec(object);
            assert_eq!(counters.take(), (0, 0), "still referred to");
            dec(object);
        }
        assert_eq!(counters.take(), (0, 1));
        drop(Carried::into_lean(counters.value("v")));
        assert_eq!(counters.take(), (0, 1));
    });
}

/// A reference is a value like any other: what comes back is the same reference.
#[test]
fn a_reference_to_a_local() {
    balanced(|| {
        let text = String::from("local");
        let back = Carried::<&String>::from_lean(Carried::<&String>::into_lean(&text));
        assert!(std::ptr::eq(back, &text));
        let object = Carried::<&String>::into_lean(&text).into_raw();
        unsafe { inc(object) };
        let a = Carried::<&String>::from_lean(unsafe { Value::from_raw(object) });
        let b = Carried::<&String>::from_lean(unsafe { Value::from_raw(object) });
        assert!(std::ptr::eq(a, &text) && std::ptr::eq(b, &text));
    });
}

#[test]
fn a_type_that_is_not_send() {
    balanced(|| {
        let shared = Rc::new(5);
        let value = Carried::to_lean(&shared);
        assert_eq!(Rc::strong_count(&shared), 2);
        let back = Carried::from_lean(value);
        assert!(Rc::ptr_eq(&back, &shared));
        drop(Carried::into_lean(back));
        assert_eq!(Rc::strong_count(&shared), 1);
    });
}

#[test]
fn a_zero_sized_type() {
    balanced(|| {
        Carried::<()>::from_lean(Carried::<()>::into_lean(()));
        let object = Carried::<()>::into_lean(()).into_raw();
        unsafe { inc(object) };
        Carried::<()>::from_lean(unsafe { Value::from_raw(object) });
        unsafe { dec(object) };
        let units = Array::<Carried<()>>::into_lean(vec![(); 3]);
        assert_eq!(Array::<Carried<()>>::from_lean(units).len(), 3);
    });
}

/// More than the alignment of the runtime's blocks.
#[test]
fn a_type_aligned_to_sixteen_bytes() {
    #[derive(Clone, Debug, PartialEq)]
    #[repr(align(16))]
    struct Wide(u64, String);

    assert_eq!(std::mem::align_of::<Wide>(), 16);
    balanced(|| {
        let wide = Wide(u64::MAX - 1, "wide".repeat(5));
        let at = wide.1.as_ptr();
        let back = Carried::<Wide>::from_lean(Carried::<Wide>::into_lean(wide));
        assert_eq!((back.0, back.1.as_ptr()), (u64::MAX - 1, at));
        let object = Carried::<Wide>::to_lean(&back).into_raw();
        unsafe { inc(object) };
        assert_eq!(Carried::<Wide>::from_lean(unsafe { Value::from_raw(object) }), back);
        unsafe { dec(object) };
    });
}

/// Nested in other types, as an argument given by value and by reference.
#[test]
fn inside_other_types() {
    type Routes<'a> = Array<Prod<Carried<Counted<'a>>, UInt32>>;
    balanced(|| {
        let counters = Counters::default();
        let routes = vec![(counters.value("a"), 1), (counters.value("b"), 2)];
        let at: Vec<_> = routes.iter().map(|(v, _)| v.text.as_ptr()).collect();
        let back = Routes::from_lean(routes.pass::<Routes>());
        assert_eq!(back.iter().map(|(v, _)| v.text.as_ptr()).collect::<Vec<_>>(), at);
        assert_eq!(counters.take(), (0, 0));
        drop((&back).pass::<Routes>());
        assert_eq!(counters.take(), (2, 2));
        let some = LeanOption::<Carried<Counted>>::into_lean(Some(counters.value("c")));
        assert_eq!(LeanOption::<Carried<Counted>>::from_lean(some).map(|v| v.text.clone()), Some("c".to_owned()));
    });
}

/// A clone that panics on the way out leaves no object behind: the reference is given up.
#[test]
fn a_clone_that_panics() {
    struct Fragile<'a>(&'a Cell<usize>);
    impl Clone for Fragile<'_> {
        fn clone(&self) -> Self {
            std::panic::panic_any("no clone")
        }
    }
    impl Drop for Fragile<'_> {
        fn drop(&mut self) {
            self.0.set(self.0.get() + 1);
        }
    }
    balanced(|| {
        let drops = Cell::new(0);
        let object = Carried::into_lean(Fragile(&drops)).into_raw();
        unsafe { inc(object) };
        let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            Carried::<Fragile>::from_lean(unsafe { Value::from_raw(object) });
        }));
        assert!(out.is_err());
        assert_eq!(drops.get(), 0);
        unsafe { dec(object) };
        assert_eq!(drops.get(), 1);
    });
}

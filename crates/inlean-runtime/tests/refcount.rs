//! Reference counting of heap objects: every object made is freed when its last reference
//! goes, and `live_objects` comes back to where it started. The counts are only kept in
//! debug builds.

use inlean_runtime::*;
use std::panic::{catch_unwind, AssertUnwindSafe};

fn assert_balanced(f: impl FnOnce()) {
    let start = live_objects();
    f();
    assert_eq!(live_objects(), start, "objects leaked");
}

#[test]
fn counting_is_enabled_in_debug_builds() {
    let start = live_objects();
    let o = unsafe { alloc_ctor(0, 1, 0, 0) };
    unsafe { ctor_set(o, 0, box_(3)) };
    if cfg!(debug_assertions) {
        assert_eq!(live_objects(), start + 1);
    }
    unsafe { dec(o) };
    assert_eq!(live_objects(), start);
}

#[test]
fn constructor_fields_are_released_with_their_owner() {
    assert_balanced(|| unsafe {
        let big = Nat::from(u128::MAX).into_raw();
        let inner = alloc_ctor(1, 2, 0, 8);
        ctor_set(inner, 0, big);
        ctor_set(inner, 1, box_(5));
        ctor_set_uint64(inner, 2, 0, 0xdead_beef);
        let outer = alloc_ctor(0, 1, 1, 0);
        ctor_set(outer, 0, inner);
        ctor_set_usize(outer, 1, 77);
        assert_eq!(obj_tag(inner), 1);
        assert_eq!(ctor_get_uint64(inner, 2, 0), 0xdead_beef);
        assert_eq!(ctor_get_usize(outer, 1), 77);
        // A second reference to the inner object keeps it alive.
        inc(inner);
        dec(outer);
        assert_eq!(unbox(ctor_get(inner, 1)), 5);
        dec(inner);
    });
}

/// A million cells would overflow the stack if freeing recursed. Miri interprets every
/// step and would take many minutes over them, so under Miri the list is shorter: it checks
/// that freeing a long list is sound, and the native run checks that it does not recurse.
const LONG_LIST: usize = if cfg!(miri) { 10_000 } else { 1_000_000 };

#[test]
fn long_lists_are_freed_without_recursion() {
    assert_balanced(|| unsafe {
        let mut list = box_(0);
        for i in 0..LONG_LIST {
            let cell = alloc_ctor(1, 2, 0, 0);
            ctor_set(cell, 0, box_(i));
            ctor_set(cell, 1, list);
            list = cell;
        }
        dec(list);
    });
}

#[test]
fn boxed_scalars() {
    assert_balanced(|| unsafe {
        for value in [0u64, 1, u64::MAX] {
            let o = box_uint64(value);
            assert_eq!(unbox_uint64(o), value);
            dec(o);
        }
        let o = box_float(-2.5);
        assert_eq!(unbox_float(o), -2.5);
        dec(o);
        let o = box_float32(1.5);
        assert_eq!(unbox_float32(o), 1.5);
        dec(o);
        let o = box_usize(usize::MAX);
        assert_eq!(unbox_usize(o), usize::MAX);
        dec(o);
        let o = box_uint32(u32::MAX);
        assert_eq!(unbox_uint32(o), u32::MAX);
        dec(o);
    });
}

#[test]
fn reset_and_reuse() {
    assert_balanced(|| unsafe {
        // Exclusive: the memory is reused and the old fields released.
        let field = Nat::from(u128::MAX).into_raw();
        let o = alloc_ctor(0, 1, 0, 0);
        ctor_set(o, 0, field);
        let memory = reset(o, 1);
        assert_eq!(memory, o);
        let reused = reuse(memory, 1, 1, 0, 0, true);
        assert_eq!(reused, o);
        assert_eq!(obj_tag(reused), 1);
        ctor_set(reused, 0, box_(9));
        dec(reused);

        // Shared: the reference is dropped and a fresh object is made.
        let o = alloc_ctor(0, 1, 0, 0);
        ctor_set(o, 0, box_(1));
        inc(o);
        let memory = reset(o, 1);
        assert!(is_scalar(memory));
        let fresh = reuse(memory, 0, 1, 0, 0, false);
        assert_ne!(fresh, o);
        ctor_set(fresh, 0, box_(2));
        assert_eq!(unbox(ctor_get(o, 0)), 1, "the shared object is untouched");
        dec(fresh);
        dec(o);
    });
}

unsafe fn add3(a: Obj, b: Obj, c: Obj) -> Obj {
    let ab = nat::nat_add(a, b);
    let r = nat::nat_add(ab, c);
    dec(ab);
    dec(a);
    dec(b);
    dec(c);
    r
}

unsafe fn make_adder(a: Obj) -> Obj {
    let f = alloc_closure(add3 as unsafe fn(Obj, Obj, Obj) -> Obj as *const (), 3, 1);
    closure_set(f, 0, a);
    f
}

fn nat(o: Obj) -> String {
    unsafe { Nat::from_raw(o) }.to_string()
}

#[test]
fn closures_partial_exact_and_over_application() {
    assert_balanced(|| unsafe {
        let big = || Nat::from(u128::MAX).into_raw();
        // Exact.
        assert_eq!(nat(apply(make_adder(big()), &[box_(1), box_(1)])), "340282366920938463463374607431768211457");
        // Partial, then exact.
        let g = apply(make_adder(box_(1)), &[big()]);
        assert_eq!(nat(apply(g, &[box_(1)])), "340282366920938463463374607431768211457");
        // Shared closure applied twice: its stored argument must survive the first call.
        let f = make_adder(big());
        inc(f);
        assert_eq!(nat(apply(f, &[box_(0), box_(0)])), "340282366920938463463374607431768211455");
        assert_eq!(nat(apply(f, &[box_(1), box_(0)])), "340282366920938463463374607431768211456");
        // Over-application: a function that returns a closure.
        unsafe fn returns_adder(a: Obj) -> Obj {
            make_adder(a)
        }
        let h = alloc_closure(returns_adder as unsafe fn(Obj) -> Obj as *const (), 1, 0);
        assert_eq!(nat(apply(h, &[box_(1), box_(2), box_(3)])), "6");
    });
}

#[test]
fn constants_are_persistent() {
    static VALUE: Constant = Constant::new();
    unsafe fn init() -> Obj {
        let pair = alloc_ctor(0, 2, 0, 0);
        ctor_set(pair, 0, Nat::from(u128::MAX).into_raw());
        ctor_set(pair, 1, box_(1));
        pair
    }
    let first = unsafe { VALUE.get(init) };
    let start = live_objects();
    unsafe {
        let again = VALUE.get(init);
        assert_eq!(first, again, "computed once");
        // Counting a persistent object has no effect.
        inc(again);
        dec(again);
        dec(again);
        dec(again);
        assert!(!is_exclusive(again));
        assert_eq!(nat({
            let field = ctor_get(again, 0);
            inc(field);
            field
        }), "340282366920938463463374607431768211455");
    }
    assert_eq!(live_objects(), start);
    // Readable from another thread.
    let other = std::thread::spawn(|| unsafe { Nat::from_raw(ctor_get(VALUE.get(init), 0)).to_string() }).join().unwrap();
    assert_eq!(other, "340282366920938463463374607431768211455");
}

#[test]
fn nat_into_and_from_objects() {
    assert_balanced(|| {
        for text in ["0", "9223372036854775807", "9223372036854775808", "18446744073709551616", "1".repeat(200).as_str()] {
            let n: Nat = text.parse().unwrap();
            let copy = n.clone();
            let raw = n.into_raw();
            let back = unsafe { Nat::from_raw(raw) };
            assert_eq!(back, copy);
        }
    });
}

/// An object after `share` has made more references to it than a count can hold. It is no
/// longer counted, so giving up references must not free it, and it is never exclusive.
fn assert_never_freed(share: impl FnOnce(Obj)) {
    assert_balanced(|| unsafe {
        let o = box_uint64(0xdead_beef);
        share(o);
        // Checked first: with a wrong count, the `dec`s below would free the object.
        assert!(!is_exclusive(o), "the count started over");
        for _ in 0..4 {
            dec(o);
        }
        inc(o);
        dec(o);
        dec(o);
        // Freeing an owner gives up a reference as well.
        let owner = alloc_ctor(0, 1, 0, 0);
        ctor_set(owner, 0, o);
        dec(owner);
        assert!(!is_exclusive(o));
        assert_eq!(unbox_uint64(o), 0xdead_beef);
        // Nothing else frees it.
        free_object(o);
    });
}

#[test]
fn a_count_that_overflows_stops() {
    const MAX: usize = i32::MAX as usize;
    // From 1 past the largest count, in one step and in two.
    assert_never_freed(|o| unsafe { inc_ref_n(o, MAX) });
    assert_never_freed(|o| unsafe {
        inc_ref_n(o, MAX - 1);
        inc_ref(o);
    });
    // Numbers of references that are negative or -1 as an `i32`.
    assert_never_freed(|o| unsafe { inc_ref_n(o, MAX + 1) });
    assert_never_freed(|o| unsafe { inc_ref_n(o, u32::MAX as usize) });
}

/// 2^32 more references are none at all in a `u32`.
#[cfg(target_pointer_width = "64")]
#[test]
fn a_count_is_not_cut_to_32_bits() {
    assert_never_freed(|o| unsafe { inc_n(o, 1 << 32) });
    assert_never_freed(|o| unsafe { inc_n(o, (1 << 32) + 1) });
}

/// `mk_array` counted its copies in a `u32`, so 2^32 + 1 of them left the count at 1. The
/// length here has the same low 32 bits and is too large for any array: `mk_array` counts the
/// copies, then panics without allocating.
#[cfg(target_pointer_width = "64")]
#[test]
fn mk_array_counts_more_than_32_bits_of_copies() {
    assert_never_freed(|o| {
        let result = catch_unwind(AssertUnwindSafe(|| unsafe { array::mk_array(box_((1 << 62) + 1), o) }));
        assert!(result.is_err(), "an array of 2^62 + 1 elements");
    });
}

/// The checks of a debug build. Each panics before it touches the memory, so the objects are
/// whole afterwards and are freed as usual.
#[cfg(debug_assertions)]
mod checks {
    use super::*;

    fn assert_panics<T>(message: &str, f: impl FnOnce() -> T) {
        let Err(panic) = catch_unwind(AssertUnwindSafe(f)) else { panic!("no panic, expected: {message}") };
        let text = panic.downcast_ref::<String>().map(String::as_str).or_else(|| panic.downcast_ref::<&str>().copied());
        let text = text.expect("a panic with a message");
        assert!(text.contains(message), "expected: {message}, got: {text}");
    }

    #[test]
    fn object_field_out_of_bounds() {
        assert_balanced(|| unsafe {
            // The scalar after the last object field is inside the object, but is no object.
            let o = alloc_ctor(0, 2, 0, 8);
            ctor_set(o, 0, box_(1));
            ctor_set(o, 1, box_(2));
            ctor_set_uint64(o, 2, 0, 3);
            assert_eq!(unbox(ctor_get(o, 1)), 2);
            assert_panics("no object field 2", || ctor_get(o, 2));
            assert_panics("no object field 2", || ctor_set(o, 2, box_(0)));
            dec(o);
        });
    }

    #[test]
    fn scalar_field_out_of_bounds() {
        assert_balanced(|| unsafe {
            let o = alloc_ctor(0, 1, 0, 8);
            ctor_set(o, 0, box_(1));
            ctor_set_uint64(o, 1, 0, 2);
            assert_eq!(ctor_get_uint64(o, 1, 0), 2);
            assert_panics("no scalar field of 1 bytes", || ctor_get_uint8(o, 1, 8));
            // Starts inside the object and ends past it.
            assert_panics("no scalar field of 8 bytes", || ctor_get_uint64(o, 1, 1));
            // An object field read as a scalar.
            assert_panics("no scalar field of 8 bytes", || ctor_get_uint64(o, 0, 0));
            dec(o);
        });
    }

    #[test]
    fn field_of_a_string() {
        assert_balanced(|| unsafe {
            let s = string::mk_string("text");
            assert_panics("no object field 0", || ctor_get(s, 0));
            assert_eq!(string::text(s), "text");
            dec(s);
        });
    }

    #[test]
    fn numbers_and_objects_mixed_up() {
        assert_balanced(|| unsafe {
            let o = box_uint64(1);
            assert_panics("an object where a number was expected", || unbox(o));
            dec(o);
            assert_panics("a number where an object was expected", || inc_ref(box_(1)));
        });
    }
}

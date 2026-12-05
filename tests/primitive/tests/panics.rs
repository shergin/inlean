//! A conversion that panics half way through a value leaves no Lean object behind: the
//! crate's `Label` (in place of the generated `Tag`) panics in each of its conversions on the
//! marker `PANIC`, among arguments, in the middle of an array or a list, and in a field of a
//! structure, on the way into Lean and on the way out.

use inlean_primitive::lean::*;
use inlean_primitive::{Label, PANIC};
use std::panic::{catch_unwind, AssertUnwindSafe};

fn label(text: &str) -> Label {
    Label(text.to_owned())
}

fn marker() -> Label {
    label(PANIC)
}

/// Checks that `f` panics, and that a second run leaves the number of live objects where it
/// was (the first may create constants that live forever).
fn panics_without_leaks<T>(what: &str, f: impl Fn() -> T) {
    assert!(catch_unwind(AssertUnwindSafe(&f)).is_err(), "{what} did not panic");
    let start = inlean::__rt::live_objects();
    assert!(catch_unwind(AssertUnwindSafe(&f)).is_err(), "{what} did not panic");
    assert_eq!(inlean::__rt::live_objects() - start, 0, "{what} leaked");
}

#[test]
fn the_functions_work_without_the_marker() {
    // The first run creates the constants of the Lean code, which live forever.
    check_without_the_marker();
    let start = inlean::__rt::live_objects();
    check_without_the_marker();
    assert_eq!(inlean::__rt::live_objects(), start);
}

fn check_without_the_marker() {
    assert_eq!(prim_tag_pair(label("ab"), &label("c")), inlean_primitive::Big::from_u64(3));
    assert_eq!(prim_tag_count(vec![label("a"), label("b")]), inlean_primitive::Big::from_u64(2));
    assert_eq!(prim_tag_array(inlean_primitive::Big::from_u64(3), "m"), [label("t0"), label("m"), label("t2")]);
    let (a, b) = prim_tag_array_twice(inlean_primitive::Big::from_u64(2), "m");
    assert_eq!(a, b);
    assert_eq!(prim_tag_list(inlean_primitive::Big::from_u64(3), "m"), [label("t0"), label("m"), label("t2")]);
    let h = prim_holder("x");
    assert_eq!((h.first.as_str(), &h.tag, h.last.as_slice()), ("firstx", &label("x"), &[1u8, 2, 3][..]));
    assert_eq!(prim_holders(inlean_primitive::Big::from_u64(3), "m").len(), 3);
}

/// The first argument is a Lean value when the conversion of the second panics.
#[test]
fn second_argument_panics_after_the_first_was_converted() {
    panics_without_leaks("by value", || prim_tag_pair(label("first"), marker()));
    panics_without_leaks("by reference", || prim_tag_pair(&label("first"), &marker()));
    panics_without_leaks("mixed", || prim_tag_pair(label("first"), &marker()));
}

/// The elements before the marker are Lean values, those after it are still Rust values.
#[test]
fn an_element_in_the_middle_of_an_argument_panics() {
    let items = || vec![label("a"), label("b"), marker(), label("d"), label("e")];
    panics_without_leaks("Array by value", || prim_tag_count(items()));
    let kept = items();
    panics_without_leaks("Array by reference", || prim_tag_count(&kept));
    panics_without_leaks("Array as a slice", || prim_tag_count(kept.as_slice()));
    panics_without_leaks("List by value", || prim_tag_list_count(items()));
    panics_without_leaks("List by reference", || prim_tag_list_count(&kept));
    // The caller's value is intact.
    assert_eq!(kept, items());
}

/// `from_lean` panics on an element in the middle of a result: the elements already taken are
/// Rust values, and the rest are still Lean's.
#[test]
fn an_element_in_the_middle_of_a_result_panics() {
    for n in [1u64, 2, 5, 40] {
        let n = inlean_primitive::Big::from_u64(n);
        panics_without_leaks("result array", || prim_tag_array(&n, PANIC));
        // Held twice, the array is shared when the first copy is read, and its elements are
        // copied rather than taken.
        panics_without_leaks("shared result array", || prim_tag_array_twice(&n, PANIC));
        panics_without_leaks("result list", || prim_tag_list(&n, PANIC));
        panics_without_leaks("array of structures", || prim_holders(&n, PANIC));
    }
}

/// `from_lean` panics on a field in the middle of a structure.
#[test]
fn a_field_in_the_middle_of_a_result_panics() {
    panics_without_leaks("structure field", || prim_holder(PANIC));
}

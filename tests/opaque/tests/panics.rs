//! A `Clone` that panics leaves no Lean object and no Rust value behind: `Fragile` panics when
//! the marker `PANIC` is cloned, which happens on the way out: for an argument passed by
//! reference, which is lent and cloned only when it comes back out, and for a result that Lean
//! holds twice, so that one of its values is cloned.

use inlean_opaque::lean::*;
use inlean_opaque::{counts, since, Fragile, PANIC};
use std::panic::{catch_unwind, AssertUnwindSafe};

fn marker() -> Fragile {
    Fragile::new(PANIC)
}

/// Checks that `f` panics, that a second run leaves the number of live objects where it was
/// (the first may create constants that live forever), and that every value made by either
/// run was dropped.
fn panics_without_leaks<T>(what: &str, f: impl Fn() -> T) {
    let start = counts();
    assert!(catch_unwind(AssertUnwindSafe(&f)).is_err(), "{what} did not panic");
    let live = inlean::__rt::live_objects();
    assert!(catch_unwind(AssertUnwindSafe(&f)).is_err(), "{what} did not panic");
    assert_eq!(inlean::__rt::live_objects() - live, 0, "{what}: Lean objects left");
    let c = since(start);
    assert_eq!(c.creates, c.drops, "{what}: values made and dropped differ: {c:?}");
}

#[test]
fn the_functions_work_without_the_marker() {
    let start = counts();
    let live = inlean::__rt::live_objects();
    let a = Fragile::new("a");
    assert_eq!(fragile_second(&a, &Fragile::new("b")), Fragile::new("b"));
    let (x, y) = fragile_twice(&a);
    assert_eq!((&x, &y), (&a, &a));
    drop((a, x, y));
    assert_eq!(inlean::__rt::live_objects(), live);
    let c = since(start);
    assert_eq!(c.creates, c.drops, "{c:?}");
}

/// An argument passed by reference is lent, not cloned on the way in, so its `Clone` runs
/// only when the value comes back out. A lent marker that Lean drops is never cloned; one that
/// Lean returns panics in the result's conversion, which gives up every Lean object it held.
#[test]
fn a_reference_argument_whose_clone_panics() {
    // Returned, so cloned on the way out, while the other argument's object is still alive.
    panics_without_leaks("second", || fragile_second(&Fragile::new("first"), &marker()));
    panics_without_leaks("moved then borrowed", || fragile_second(Fragile::new("first"), &marker()));
    // Returned twice: the first clone panics.
    panics_without_leaks("pair by reference", || fragile_twice(&marker()));
    // Lent and dropped by Lean: never cloned, so no panic, and nothing left behind.
    let start = counts();
    let live = inlean::__rt::live_objects();
    let m = marker();
    assert_eq!(fragile_second(&m, &Fragile::new("second")), Fragile::new("second"));
    assert_eq!(fragile_second(&m, Fragile::new("second")), Fragile::new("second"));
    drop(m);
    assert_eq!(inlean::__rt::live_objects(), live);
    let c = since(start);
    assert_eq!(c.creates, c.drops, "{c:?}");
    // Later calls work.
    let a = Fragile::new("a");
    assert_eq!(fragile_twice(&a), (Fragile::new("a"), Fragile::new("a")));
    assert_eq!(fragile_second(&a, &a), a);
}

#[test]
fn a_result_held_twice_whose_clone_panics() {
    // Moved in without a clone; on the way out the pair holds the value twice, so the first
    // value taken out is a clone.
    panics_without_leaks("pair", || fragile_twice(marker()));
}

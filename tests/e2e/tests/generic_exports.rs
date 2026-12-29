//! Exported functions with type parameters: the caller chooses the types, and Lean carries the
//! values without converting them, with a leak check per call.
//!
//! What Lean computes does not depend on the type, so the functions are checked by where the
//! values go: a value given up comes back as the same value, one that Lean returns twice is
//! cloned once, one that Lean does not return is dropped once, and a reference given as the
//! value comes back as the same reference.

use inlean_e2e::generic_exports::*;
use std::cell::Cell;
use std::rc::Rc;

/// Runs `f` twice and checks that the second run leaves the number of live objects unchanged
/// (the first may create constants that live forever).
fn no_leaks<T>(what: &str, f: impl Fn() -> T) -> T {
    f();
    let start = inlean::__rt::live_objects();
    let out = f();
    assert_eq!(inlean::__rt::live_objects() - start, 0, "{what} leaked");
    out
}

thread_local! {
    /// The clones and the drops of `Counted` values.
    static COUNTS: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
}

/// A value that counts its clones and drops, with a buffer that shows whether it moved.
#[derive(Debug, PartialEq)]
struct Counted(String);

impl Clone for Counted {
    fn clone(&self) -> Counted {
        COUNTS.with(|c| c.set((c.get().0 + 1, c.get().1)));
        Counted(self.0.clone())
    }
}

impl Drop for Counted {
    fn drop(&mut self) {
        COUNTS.with(|c| c.set((c.get().0, c.get().1 + 1)));
    }
}

fn counted(text: &str) -> Counted {
    Counted(text.to_owned())
}

/// The clones and drops that `f` makes, with its result.
fn counting<T>(f: impl FnOnce() -> T) -> (T, (usize, usize)) {
    let start = COUNTS.with(Cell::get);
    let out = f();
    let now = COUNTS.with(Cell::get);
    (out, (now.0 - start.0, now.1 - start.1))
}

#[test]
fn a_value_moves_in_and_out() {
    let value = counted("identity");
    let at = value.0.as_ptr();
    let (back, counts) = counting(|| ge_ident(value));
    assert_eq!((back.0.as_ptr(), counts), (at, (0, 0)));
    let (a, b) = (counted("first"), counted("second"));
    let at = b.0.as_ptr();
    let (back, counts) = counting(|| ge_pick(a, b, false));
    assert_eq!(back.0, "second");
    assert_eq!(back.0.as_ptr(), at, "copied");
    assert_eq!(counts, (0, 1), "the value that is not returned is dropped once");
    no_leaks("ge_ident", || ge_ident(counted("x")));
    no_leaks("ge_pick", || ge_pick(counted("x"), counted("y"), true));
}

#[test]
fn a_reference_is_a_value_too() {
    // Locals: the type parameter is a type that is not `'static`.
    let (a, b) = (counted("first"), counted("second"));
    let (back, counts) = counting(|| ge_pick(&a, &b, true));
    assert!(std::ptr::eq(back, &a));
    assert!(std::ptr::eq(ge_pick(&a, &b, false), &b));
    assert_eq!(counts, (0, 0), "nothing is cloned");
    let (x, y) = ge_dup(&a);
    assert!(std::ptr::eq(x, &a) && std::ptr::eq(y, &a));
    let text = String::from("a slice of a local");
    assert_eq!(ge_ident(&text[2..7]), "slice");
    no_leaks("ge_pick by reference", || ge_pick(&a, &b, true).0.len());
}

#[test]
fn a_value_returned_twice_is_cloned_once() {
    let value = counted("twice");
    let at = value.0.as_ptr();
    let ((a, b), counts) = counting(|| ge_dup(value));
    assert_eq!(counts, (1, 0));
    assert_eq!((a.0.as_str(), b.0.as_str()), ("twice", "twice"));
    assert_eq!([&a, &b].iter().filter(|v| v.0.as_ptr() == at).count(), 1, "one is the value itself");
    let (copies, counts) = counting(|| ge_replicate(4, counted("four")));
    assert_eq!((copies.len(), counts), (4, (3, 0)));
    let (none, counts) = counting(|| ge_replicate(0, counted("none")));
    assert_eq!((none.len(), counts), (0, (0, 1)));
    no_leaks("ge_dup", || ge_dup(counted("x")));
    no_leaks("ge_replicate", || ge_replicate(9, counted("x")));
}

#[test]
fn a_value_lean_gives_up_is_dropped_once() {
    assert_eq!(counting(|| ge_discard(counted("gone"), 6)), (7, (0, 1)));
    no_leaks("ge_discard", || ge_discard(counted("x"), 1));
}

#[test]
fn every_form_of_type_parameter() {
    assert_eq!(ge_explicit(counted("explicit")).0, "explicit");
    assert_eq!(ge_universe(counted("Type u")).0, "Type u");
    assert_eq!(ge_sort(counted("Sort u")).0, "Sort u");
    // Only the result mentions the type, so the caller says it.
    assert_eq!(ge_nothing::<Counted>(), None);
    let none: Option<&str> = ge_nothing();
    assert_eq!(none, None);
    no_leaks("ge_explicit", || ge_explicit(counted("x")));
    no_leaks("ge_universe", || ge_universe(counted("x")));
    no_leaks("ge_sort", || ge_sort(counted("x")));
    no_leaks("ge_nothing", ge_nothing::<Counted>);
}

#[test]
fn an_array_of_pairs() {
    let routes = || vec![(counted("light"), 1), (counted("heavy"), 9), (counted("tie"), 9)];
    let mine = routes();
    // By value: the one returned moves out, the others are dropped.
    let given = routes();
    let at = given[1].0 .0.as_ptr();
    let (best, counts) = counting(|| ge_heaviest(given));
    let best = best.unwrap();
    assert_eq!((best.0.as_str(), best.0.as_ptr(), counts), ("heavy", at, (0, 2)));
    // By reference: the array is converted, so each value is cloned.
    let (best, counts) = counting(|| ge_heaviest(&mine));
    assert_eq!((best, counts), (Some(counted("heavy")), (3, 2)));
    assert_eq!(ge_heaviest(&mine[..1]), Some(counted("light")));
    assert_eq!(ge_heaviest(Vec::<(Counted, u32)>::new()), None);
    // An array of references clones none of the values.
    let borrowed: Vec<(&Counted, u32)> = mine.iter().map(|(v, w)| (v, *w)).collect();
    let (best, counts) = counting(|| ge_heaviest(borrowed));
    assert!(std::ptr::eq(best.unwrap(), &mine[1].0));
    assert_eq!(counts, (0, 0));
    no_leaks("ge_heaviest", || ge_heaviest(routes()));
    no_leaks("ge_heaviest by reference", || ge_heaviest(&mine));
}

#[test]
fn lists_options_and_results() {
    let list = || ["a", "b", "c"].map(counted);
    let (back, counts) = counting(|| ge_reverse(list()));
    assert_eq!((back, counts), (vec![counted("c"), counted("b"), counted("a")], (0, 0)));
    let (last, counts) = counting(|| ge_last(counted("z"), list()));
    assert_eq!((last, counts), (counted("c"), (0, 3)));
    assert_eq!(ge_last(1.5, Vec::new()), 1.5);
    assert_eq!(ge_or_else(None, counted("other")), counted("other"));
    assert_eq!(ge_or_else(&Some(counted("some")), counted("other")), counted("some"));
    assert_eq!(ge_exchange(Ok::<_, u8>(counted("ok"))), Err(counted("ok")));
    assert_eq!(ge_exchange(Err::<Counted, _>(3u8)), Ok(3));
    no_leaks("ge_reverse", || ge_reverse(list()));
    no_leaks("ge_last", || ge_last(counted("z"), list()));
    no_leaks("ge_or_else", || ge_or_else(Some(counted("x")), counted("y")));
    no_leaks("ge_exchange", || ge_exchange(Ok::<_, u8>(counted("x"))).unwrap_err());
}

#[test]
fn a_generic_structure_of_two_types() {
    let pair = Pair { first: counted("first"), second: vec![1u8, 2] };
    let (at, bytes) = (pair.first.0.as_ptr(), pair.second.as_ptr());
    let (swapped, counts) = counting(|| ge_swap(pair));
    assert_eq!((swapped.first.as_ptr(), swapped.second.0.as_ptr(), counts), (bytes, at, (0, 0)));
    // By reference the structure is converted, so its values are cloned.
    let (back, counts) = counting(|| ge_swap(&swapped));
    assert_eq!((back.first, back.second, counts), (counted("first"), vec![1, 2], (1, 0)));
    no_leaks("ge_swap", || ge_swap(Pair { first: counted("x"), second: 1u8 }));
}

#[test]
fn a_structure_lean_represents_as_its_field() {
    let value = counted("wrapped");
    let at = value.0.as_ptr();
    let (back, counts) = counting(|| ge_unwrap(ge_wrap(value)));
    assert_eq!((back.0.as_ptr(), counts), (at, (0, 0)));
    let many = ge_many(counted("a"), counted("b"));
    assert_eq!(many, Many { items: vec![counted("a"), counted("b")] });
    let (all, counts) = counting(|| ge_wrap_all(many));
    assert_eq!((all, counts), (vec![Wrap { val: counted("a") }, Wrap { val: counted("b") }], (0, 0)));
    no_leaks("ge_wrap", || ge_wrap(counted("x")));
    no_leaks("ge_unwrap", || ge_unwrap(Wrap { val: counted("x") }));
    no_leaks("ge_wrap_all", || ge_wrap_all(ge_many(1u8, 2)));
}

fn tree(depth: u32, name: &str) -> Tree<Counted> {
    if depth == 0 {
        return Tree::Leaf;
    }
    let side = |s: &str| Box::new(tree(depth - 1, &format!("{name}{s}")));
    Tree::Node { left: side("l"), value: counted(name), right: side("r") }
}

fn values(t: &Tree<Counted>) -> Vec<&str> {
    match t {
        Tree::Leaf => Vec::new(),
        Tree::Node { left, value, right } => [values(left), vec![value.0.as_str()], values(right)].concat(),
    }
}

#[test]
fn a_recursive_type() {
    let mine = tree(4, "t");
    let expected: Vec<String> = values(&mine).into_iter().map(String::from).collect();
    let (mirrored, counts) = counting(|| ge_mirror(tree(4, "t")));
    assert_eq!(counts, (0, 0));
    assert!(values(&mirrored).into_iter().rev().eq(expected.iter()), "{mirrored:?}");
    // `mirror_mirror` and `inOrder_mirror` of the Lean file, at a type of Rust's.
    assert_eq!(ge_mirror(mirrored), mine);
    let (list, counts) = counting(|| ge_in_order(&mine));
    assert_eq!((list.len(), counts), (15, (15, 0)));
    assert!(list.iter().map(|v| &v.0).eq(expected.iter()));
    no_leaks("ge_mirror", || ge_mirror(&mine));
    no_leaks("ge_in_order", || ge_in_order(tree(3, "x")));
}

/// Neither `Send` nor `Sync`: a count that is not atomic is right, since the call stays on its
/// thread.
#[test]
fn a_type_that_is_not_send() {
    let shared = Rc::new(String::from("shared"));
    let (a, b) = ge_dup(shared.clone());
    assert!(Rc::ptr_eq(&a, &shared) && Rc::ptr_eq(&b, &shared));
    assert_eq!(Rc::strong_count(&shared), 3);
    drop((a, b));
    ge_discard(shared.clone(), 0);
    assert_eq!(Rc::strong_count(&shared), 1);
    // A closure is a value like any other.
    let add = |n: i32| n + shared.len() as i32;
    assert_eq!(ge_ident(add)(1), 7);
    no_leaks("ge_dup of an Rc", || ge_dup(shared.clone()));
}

/// Types that Lean would represent as numbers if it knew them are carried like any other.
#[test]
fn small_types() {
    assert_eq!(ge_pick(1u8, 255, false), 255);
    assert_eq!(ge_dup(7u8), (7, 7));
    assert_eq!(ge_replicate(3, 9u8), [9, 9, 9]);
    assert_eq!(ge_heaviest([(true, 1), (false, 2)]), Some(false));
    ge_ident(());
    assert_eq!(ge_dup(()), ((), ()));
    assert_eq!(ge_replicate(200, ()).len(), 200);
    assert_eq!(ge_swap(Pair { first: (), second: 5u8 }), Pair { first: 5, second: () });
    // More than the alignment of an object.
    assert_eq!(ge_dup(u128::MAX - 1), (u128::MAX - 1, u128::MAX - 1));
    no_leaks("u8", || ge_dup(7u8));
    no_leaks("()", || ge_replicate(200, ()));
    no_leaks("u128", || ge_dup(1u128));
}

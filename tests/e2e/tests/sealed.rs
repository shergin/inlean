//! Structures that carry a proof: values that only Lean makes, held, read and passed back by Rust,
//! with a leak check per call. `tests/sealing.rs` checks what Rust code cannot do with one.

use inlean::Nat;
use inlean_e2e::sealed::*;
use std::collections::HashMap;

/// Runs `f` and checks that a second run leaves the number of live objects unchanged once its
/// result is dropped, since a large `Nat` is an object itself (the first run may create constants
/// that live forever).
fn no_leaks<T>(what: &str, f: impl Fn() -> T) -> T {
    f();
    let start = inlean::__rt::live_objects();
    drop(f());
    assert_eq!(inlean::__rt::live_objects() - start, 0, "{what} leaked");
    f()
}

fn sorted(items: &[u32]) -> Sorted {
    se_sorted(items).unwrap()
}

#[test]
fn a_constructor_that_tests() {
    for items in [&[][..], &[7], &[1, 2, 2, 9], &[0, u32::MAX]] {
        assert_eq!(no_leaks("se_sorted", || se_sorted(items)).unwrap().items(), items);
    }
    for items in [&[2, 1][..], &[1, 2, 0], &[u32::MAX, 0]] {
        assert_eq!(no_leaks("se_sorted", || se_sorted(items)), None);
    }
}

#[test]
fn a_constructor_that_proves() {
    for x in [0, 5, u32::MAX] {
        assert_eq!(no_leaks("se_single", || se_single(x)).items(), &[x]);
    }
}

#[test]
fn a_function_that_relies_on_the_proof() {
    for items in [&[][..], &[7], &[3, 4, 4, 9]] {
        let s = sorted(items);
        assert_eq!(no_leaks("se_min", || se_min(&s)), items.iter().min().copied());
        assert_eq!(no_leaks("se_len", || se_len(&s)), Nat::from(items.len()));
    }
}

#[test]
fn two_proofs_over_numbers() {
    let r = no_leaks("se_range", || se_range(20, 150)).unwrap();
    assert_eq!((r.lo(), r.hi()), (20, 150));
    assert_eq!(no_leaks("se_width", || se_width(&r)), 130);
    assert_eq!(se_width(r.clone()), 130);
    assert_eq!(r.into_parts(), (20, 150));
    assert_eq!(se_range(101, 150), None, "lo ≤ 100");
    assert_eq!(se_range(20, 19), None, "lo ≤ hi");
    assert_eq!(se_range(100, u32::MAX).unwrap().into_parts(), (100, u32::MAX));
}

#[test]
fn one_number_of_any_size() {
    assert_eq!(se_pos(0u8), None);
    for n in [1, 41, u64::MAX as u128, u128::MAX] {
        let p = no_leaks("se_pos", || se_pos(n)).unwrap();
        assert_eq!(p.n(), &Nat::from(n));
        assert_eq!(no_leaks("se_pred", || se_pred(&p)), Nat::from(n - 1));
        let twice = no_leaks("se_double", || se_double(&p));
        assert_eq!(se_pred(&twice), se_pred(se_double(p)));
    }
}

#[test]
fn a_proof_before_the_stored_field() {
    for n in [0, 7, u64::MAX] {
        let b = no_leaks("se_before", || se_before(n));
        assert_eq!((b.n(), no_leaks("se_after", || se_after(&b))), (n, n.wrapping_add(1)));
    }
}

#[test]
fn a_proof_and_nothing_else() {
    let w = no_leaks("se_witness", || se_witness(0));
    assert_eq!(no_leaks("se_witnesses", || se_witnesses(&w, 3)), [w.clone(), w.clone(), w]);
}

#[test]
fn a_structure_that_extends_another() {
    let p = se_pos(5u8).unwrap();
    let w = no_leaks("se_wider", || se_wider(&p, "label")).unwrap();
    assert_eq!((w.to_pos(), w.label().as_str()), (&p, "label"));
    assert_eq!(no_leaks("se_wider_n", || se_wider_n(&w)), Nat::from(10u8));
    assert_eq!(se_wider(&p, "ten or more"), None);
    let (pos, label) = w.into_parts();
    assert_eq!((pos, label.as_str()), (p, "label"));
}

#[test]
fn an_array_with_an_element() {
    assert_eq!(se_non_empty(Vec::new()), None);
    let texts = || ["a", "b"].map(String::from);
    let s = no_leaks("se_non_empty", || se_non_empty(texts())).unwrap();
    assert_eq!(s.items(), &texts());
    assert_eq!(no_leaks("se_first", || se_first(&s)), "a");
    let s = no_leaks("se_push", || se_push(&s, "c"));
    assert_eq!(s.into_parts(), ["a", "b", "c"]);
}

#[test]
fn a_list_with_a_bound() {
    let b = no_leaks("se_bounded", || se_bounded([1, 9, 4], 5)).unwrap();
    assert_eq!((b.values(), b.top()), (&vec![1, 5, 4], 5));
    assert_eq!(no_leaks("se_total", || se_total(&b)), 15);
    assert_eq!(se_bounded([0; 4], 5), None);
}

#[test]
fn as_a_type_argument() {
    let (s, p) = (sorted(&[1, 2]), se_pos(3u8).unwrap());
    let pair = no_leaks("se_pair", || se_pair(&s, &p));
    assert_eq!(pair, Pair { first: s.clone(), second: Some(p) });
    assert_eq!(no_leaks("se_unpair", || se_unpair(&pair)), s);
    // An export at a type of the caller's choice, which Lean carries unconverted: the same buffer.
    let at = s.items().as_ptr();
    let back = se_pick(se_single(9), s, false);
    assert_eq!((back.items().as_ptr(), back.items().len()), (at, 2));
    assert_eq!(no_leaks("se_pick", || se_pick(&back, &pair.first, true)), &back);
}

/// A block of numbers only: Lean passes a value of the type as the number.
#[test]
fn a_proof_about_one_number() {
    use inlean_e2e::sealed_numbers::*;
    for n in [0, 6, u32::MAX - 1] {
        let e = no_leaks("sn_round", || sn_round(n));
        assert_eq!((e.n(), sn_round(n + 1)), (n, e.clone()));
        assert_eq!(no_leaks("sn_half", || sn_half(&e)), n / 2);
    }
    assert_eq!(sn_wrap(7).e.into_parts(), 6);
    assert_eq!(sn_unwrap(sn_wrap(9)), 8);
    let w = no_leaks("sn_wrap_even", || sn_wrap_even(sn_round(10)));
    assert_eq!((w.val.n(), sn_unwrap_even(&w)), (10, 5));
}

#[test]
fn a_field_of_a_structure_without_a_proof() {
    let data = sorted(&[1, 5]);
    let r = no_leaks("se_report", || se_report("title", &data, se_range(1, 2)));
    assert_eq!((r.title.as_str(), &r.data), ("title", &data));
    // Its fields are public, and so it can be made here, from a value Lean made.
    let other = Report { title: String::new(), data: se_single(8), range: None };
    assert_eq!(no_leaks("se_reported", || se_reported(&other)), (se_single(8), None));
    let (data, range) = se_reported(Report { data, ..r });
    assert_eq!((data.items().len(), range.unwrap().hi()), (2, 2));
}

#[test]
fn in_arrays_options_and_pairs() {
    let all = no_leaks("se_all", || se_all([vec![1, 2], vec![2, 1], vec![], vec![4, 5, 6]]));
    assert_eq!(all, [sorted(&[1, 2]), sorted(&[]), sorted(&[4, 5, 6])]);
    assert_eq!(no_leaks("se_longest", || se_longest(&all)), Some(sorted(&[4, 5, 6])));
    assert_eq!(se_longest(Vec::new()), None);
    let pair = (sorted(&[3]), se_pos(2u8).unwrap());
    let (p, s) = no_leaks("se_swap", || se_swap(&pair));
    assert_eq!((s, p), pair);
}

#[test]
fn as_a_key_of_a_map() {
    let keys = [sorted(&[1, 2]), sorted(&[]), sorted(&[7])];
    let map = no_leaks("se_index", || se_index(&keys));
    let expected: HashMap<Sorted, Nat> = keys.iter().cloned().zip((0u8..).map(Nat::from)).collect();
    assert_eq!(map, expected);
    for (i, key) in keys.iter().enumerate() {
        assert_eq!(no_leaks("se_look_up", || se_look_up(&map, key)), Some(Nat::from(i)));
    }
    assert_eq!(se_look_up(&map, se_single(8)), None);
}

#[test]
fn clone_compare_and_debug() {
    let (s, t) = (sorted(&[1, 2]), sorted(&[1, 3]));
    assert_eq!(s.clone(), s);
    assert_ne!(s, t);
    assert_eq!(format!("{s:?}"), "Sorted { items: [1, 2] }");
    assert_eq!(format!("{:?}", se_range(1, 2)), "Some(Range { lo: 1, hi: 2 })");
}

/// A value given up comes back in the same buffer, and one given by reference stays.
#[test]
fn by_value_and_by_reference() {
    let label = String::from("a label");
    let at = label.as_ptr();
    let w = se_wider(se_pos(1u8).unwrap(), label).unwrap();
    assert_eq!(w.label().as_ptr(), at, "copied");
    let (_, label) = w.into_parts();
    assert_eq!(label.as_ptr(), at, "copied");
    let texts = se_non_empty(["one", "two"].map(String::from)).unwrap();
    let at = texts.items()[1].as_ptr();
    let texts = se_push(texts, "three");
    assert_eq!((texts.items()[1].as_ptr(), texts.items().len()), (at, 3));

    let s = sorted(&[1, 2, 3]);
    let back = no_leaks("se_same", || se_same(&s));
    assert_eq!(back, s);
    assert_ne!(back.items().as_ptr(), s.items().as_ptr());
    assert_eq!(se_same(Box::new(s)).into_parts(), [1, 2, 3]);
}

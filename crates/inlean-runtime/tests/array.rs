//! Arrays: in-place updates of unshared arrays, copies of shared ones, bounds, and
//! reference counting of the elements.

use inlean_runtime::array::*;
use inlean_runtime::{box_, dec, inc, is_exclusive, is_scalar, live_objects, unbox, Nat, Obj};

fn big(text: &str) -> Obj {
    text.parse::<Nat>().unwrap().into_raw()
}

fn values(a: Obj) -> Vec<String> {
    unsafe { elements(a).iter().map(|&x| { inc(x); Nat::from_raw(x).to_string() }).collect() }
}

fn balanced(f: impl FnOnce()) {
    let start = live_objects();
    f();
    assert_eq!(live_objects(), start, "objects leaked");
}

#[test]
fn push_set_pop_in_place_when_unshared() {
    balanced(|| unsafe {
        let a = from_vec(vec![box_(1), big("100000000000000000000")]);
        let b = array_push(a, box_(3));
        assert_eq!(b, a, "unshared: same object");
        let c = array_set(b, box_(1), box_(7));
        assert_eq!(c, a);
        let d = array_pop(c);
        assert_eq!(d, a);
        assert_eq!(values(d), ["1", "7"]);
        let e = array_swap(d, box_(0), box_(1));
        assert_eq!(values(e), ["7", "1"]);
        dec(e);
    });
}

#[test]
fn updates_copy_when_shared() {
    balanced(|| unsafe {
        let a = from_vec(vec![big("100000000000000000000"), box_(2)]);
        for update in 0..5 {
            inc(a);
            let b = match update {
                0 => array_push(a, box_(3)),
                1 => array_set(a, box_(0), box_(9)),
                2 => array_pop(a),
                3 => array_swap(a, box_(0), box_(1)),
                _ => array_uset(a, 1, big("5000000000000000000000")),
            };
            assert_ne!(b, a, "update {update} changed a shared array in place");
            assert_eq!(values(a), ["100000000000000000000", "2"], "update {update}");
            dec(b);
        }
        dec(a);
    });
}

#[test]
fn reads() {
    balanced(|| unsafe {
        let a = from_vec(vec![box_(5), big("100000000000000000000")]);
        assert_eq!(array_size(a), 2);
        assert_eq!(unbox(array_get_size(a)), 2);
        assert_eq!(unbox(array_get_borrowed(box_(0), a, box_(0))), 5);
        let x = array_get(box_(0), a, box_(1));
        assert_eq!(Nat::from_raw(x).to_string(), "100000000000000000000");
        let y = array_fget(a, box_(1));
        dec(y);
        assert_eq!(unbox(array_uget_borrowed(a, 0)), 5);
        // At a machine integer: the borrowed read counts no reference, the owned one its own.
        assert_eq!(unbox(array_get_borrowed_at(a, 0)), 5);
        let lent = array_get_borrowed_at(a, 1);
        assert!(is_exclusive(lent));
        let x = array_get_at(a, 1);
        assert_eq!(x, lent);
        assert!(!is_exclusive(lent));
        dec(a);
        assert!(is_exclusive(x), "the element outlives the array");
        assert_eq!(Nat::from_raw(x).to_string(), "100000000000000000000");
    });
}

/// Every machine integer outside the array is a panic, as a `Nat` outside it is: the end, past it,
/// past what a `Nat` in the pointer bits holds (from 2^63 on), and the largest.
#[test]
fn a_read_at_a_machine_integer_out_of_range_panics() {
    balanced(|| {
        for items in [vec![], vec![box_(5)], vec![box_(5), big("100000000000000000000")]] {
            let len = items.len() as u64;
            let a = from_vec(items);
            for i in [len, len + 1, 1 << 32, (1 << 61) + 1, (1 << 63) - 1, 1 << 63, (1 << 63) + 1, u64::MAX] {
                for borrowed in [true, false] {
                    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| unsafe {
                        match borrowed {
                            true => array_get_borrowed_at(a, i),
                            false => array_get_at(a, i),
                        }
                    }));
                    let payload = result.expect_err("no panic");
                    assert_eq!(payload.downcast_ref::<&str>(), Some(&"inlean: index out of bounds"), "{i}");
                }
            }
            unsafe { dec(a) };
        }
    });
}

#[test]
fn out_of_range_get_and_set_panic() {
    // The index is checked before the array is touched, so after the panic the array is
    // as it was and the test still holds it, even where `array_set` was to consume it. The
    // test releases it and the index, which keeps the test free of leaks under Miri.
    balanced(|| {
        for case in 0..4 {
            let a = from_vec(vec![box_(1)]);
            let far = big("100000000000000000000");
            // The array is looked at after the panic, which is what the assertion is for.
            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| unsafe {
                match case {
                    0 => {
                        array_get(box_(0), a, box_(1));
                    }
                    1 => {
                        array_get_borrowed(box_(0), a, far);
                    }
                    2 => {
                        array_set(a, box_(5), box_(0));
                    }
                    _ => {
                        array_set(a, far, box_(0));
                    }
                }
            }));
            assert!(result.is_err(), "case {case} did not panic");
            unsafe {
                assert_eq!(values(a), ["1"], "case {case}");
                dec(a);
                dec(far);
            }
        }
    });
}

#[test]
fn harmless_edge_cases() {
    balanced(|| unsafe {
        // Popping an empty array and swapping outside the array leave it alone.
        let a = from_vec(Vec::new());
        let a = array_pop(a);
        assert_eq!(array_size(a), 0);
        let a = array_push(a, box_(1));
        let a = array_swap(a, box_(0), box_(3));
        let far = big("100000000000000000000");
        let a = array_swap(a, box_(0), far);
        dec(far);
        assert_eq!(values(a), ["1"]);
        dec(a);
        let empty = mk_empty_array_with_capacity(box_(100));
        assert_eq!(array_size(empty), 0);
        dec(empty);
    });
}

#[test]
fn mk_array_shares_the_value() {
    balanced(|| unsafe {
        let a = mk_array(box_(4), big("100000000000000000000"));
        assert_eq!(values(a), ["100000000000000000000"; 4]);
        dec(a);
        let empty = mk_array(box_(0), big("100000000000000000000"));
        assert_eq!(array_size(empty), 0);
        dec(empty);
    });
}

#[test]
fn list_round_trip() {
    balanced(|| unsafe {
        let a = from_vec(vec![box_(1), big("100000000000000000000"), box_(3)]);
        let list = array_to_list(a);
        assert!(!is_scalar(list));
        let b = array_mk(list);
        assert_eq!(values(b), ["1", "100000000000000000000", "3"]);
        dec(b);
        let empty = array_mk(box_(0));
        assert_eq!(array_size(empty), 0);
        let list = array_to_list(empty);
        assert!(is_scalar(list));
    });
}

#[test]
fn freeing_an_array_releases_its_elements() {
    balanced(|| unsafe {
        let shared = big("100000000000000000000");
        let a = from_vec(vec![shared, shared, shared]);
        inc(shared);
        inc(shared);
        let nested = from_vec(vec![a, from_vec(vec![box_(1)])]);
        dec(nested);
    });
}

//! `Unit` as a parameter and a result, and the types that Lean represents as a `Unit`: in and out,
//! by value and by reference, with a leak check per call.

use inlean::Nat;
use inlean_e2e::units::*;

/// Runs `f` and checks that a second run leaves the number of live objects unchanged once its
/// result is dropped (the first run may create constants that live forever).
fn no_leaks<T>(what: &str, f: impl Fn() -> T) -> T {
    f();
    let start = inlean::__rt::live_objects();
    drop(f());
    assert_eq!(inlean::__rt::live_objects() - start, 0, "{what} leaked");
    f()
}

/// The signatures: `()` by value.
#[test]
fn unit_is_the_empty_tuple() {
    let _: fn((), ()) -> ((), ()) = un_generic::<()>;
    let _: fn(()) = un_punit;
    let _: fn() = un_unit;
    let _: fn(()) -> Token = un_token_out;
    let _: fn(&Checked) = Checked::u;
}

#[test]
fn unit() {
    assert_eq!(no_leaks("un_unit_in", || un_unit_in((), "ab", ())), "abab");
    no_leaks("un_unit_out", || un_unit_out("a string"));
    no_leaks("un_unit", un_unit);
    no_leaks("un_punit", || un_punit(()));
    let big = Nat::from(u128::MAX);
    assert_eq!(no_leaks("un_generic", || un_generic(&big, ())), (&big, ()));
    assert_eq!(no_leaks("un_generic", || un_generic(String::from("s"), ())), ("s".to_owned(), ()));
}

#[test]
fn a_structure_and_an_inductive_type() {
    let mark = no_leaks("un_mark_out", || un_mark_out(9));
    assert_eq!(mark, Mark { u: () });
    assert_eq!(no_leaks("un_mark_in", || (un_mark_in(&mark, 1), un_mark_in(mark.clone(), u32::MAX))), (2, 0));
    let token = no_leaks("un_token_out", || un_token_out(()));
    assert_eq!(token, Token::Mk { u: () });
    assert_eq!(no_leaks("un_token_in", || un_token_in(&token, u128::MAX - 2)), Nat::from(u128::MAX));
    assert_eq!(un_token_in(token, 1u8), Nat::from(3u8));
}

#[test]
fn a_structure_that_carries_a_proof() {
    let checked = no_leaks("un_checked_out", || un_checked_out(1u8));
    assert_eq!(no_leaks("un_checked_in", || un_checked_in(&checked, 1u8)), Nat::from(2u8));
    assert_eq!(un_checked_in(checked.clone(), 2u8), Nat::from(3u8));
    assert_eq!(format!("{checked:?}"), "Checked { u: () }");
    checked.u();
    checked.into_parts();
}

#[test]
fn inside_other_types() {
    let mark = Mark { u: () };
    let outer = Outer { mark: mark.clone() };
    assert_eq!(no_leaks("un_outer", || un_outer(&outer)), (outer.clone(), mark.clone()));
    assert_eq!(un_outer(outer.clone()).0, outer);
    assert_eq!(no_leaks("un_bx_in", || un_bx_in(Bx { val: () }, "a")), "a!");
    assert_eq!(un_bx_in(&un_bx_out(()), "b"), "b!");
    let boxes = vec![Bx { val: mark.clone() }; 3];
    assert_eq!(no_leaks("un_bx_all", || un_bx_all(&boxes)), vec![mark; 3]);
    assert_eq!(un_bx_all(Vec::new()), []);
}

/// A function over numbers in a block that has a `Unit` in a signature.
#[test]
fn numbers_beside_a_unit() {
    for n in [0, 1, 1000, u32::MAX] {
        assert_eq!(no_leaks("un_number", || un_number(n)), n.wrapping_mul(3).wrapping_add(1));
    }
}

//! Trusted functions that take a Lean function over types that no other signature mentions: a
//! structure as its argument, in an `Array` and in an `Option`, an inductive type, a map and a
//! structure that carries a proof as its result, and `Unit`. Each against its model.

use inlean::Nat;
use inlean_foreign::callback_types::*;

/// Runs `f` twice, and checks that the second run left no Lean object behind.
fn no_leaks(what: &str, f: impl Fn()) {
    f();
    let start = inlean::__rt::live_objects();
    f();
    assert_eq!(inlean::__rt::live_objects() - start, 0, "{what} leaked");
}

#[test]
fn a_structure_as_an_argument() {
    no_leaks("score", || {
        for n in [0u8, 1, 12, 200] {
            assert_eq!(score(n, 7), score_model(n, 7), "{n}");
        }
        assert_eq!(score(11u8, 1), 55 + 12);
    });
}

#[test]
fn inside_an_array_and_an_option() {
    let texts = ["a", "日本", ""].map(String::from);
    no_leaks("best", || {
        for i in 0..4u8 {
            assert_eq!(best(&texts, i), best_model(&texts, i), "{i}");
        }
        assert_eq!(best(&texts, 1u8), format!("日本{}", (1u128 << 70) + 2));
        assert_eq!(best(&texts, 3u8), "");
    });
}

#[test]
fn an_inductive_type_as_a_result() {
    no_leaks("steps", || {
        for (x, limit) in [(5, 5), (1, 3), (1, 5), (u64::MAX - 2, u64::MAX)] {
            assert_eq!(steps(x, limit), steps_model(x, limit), "{x} {limit}");
        }
        assert_eq!((steps(5, 5), steps(1, 3), steps(1, 5)), ("at 5".into(), "then at 4".into(), "7".into()));
    });
}

#[test]
fn a_map_as_a_result() {
    let words = ["tea", "milk", "tea", "salt"].map(String::from);
    no_leaks("tally", || {
        for key in ["tea", "milk", "none"] {
            assert_eq!(tally(&words, key), tally_model(&words, key), "{key}");
        }
        assert_eq!(tally(&words, "tea"), Nat::from(3002u16));
        assert_eq!(tally(&words, "none"), Nat::from(4000u16));
    });
}

#[test]
fn a_proof_as_a_result() {
    no_leaks("half", || {
        for x in [0, 7, 10, u64::MAX, u64::MAX - 1] {
            assert_eq!(half(x), half_model(x), "{x}");
            assert_eq!(half(x), if x % 2 == 0 { x / 2 } else { 0 });
        }
    });
}

#[test]
fn unit_as_an_argument_and_a_result() {
    no_leaks("signalled", || {
        for n in [0, 21, u128::MAX] {
            assert_eq!(signalled(n), signalled_model(n), "{n}");
        }
        assert_eq!(signalled(21u8), Nat::from(42u8));
    });
}

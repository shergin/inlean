//! Foreign types: structures and an inductive type of the block that Rust values stand for.
//! Lean's code reaches the value only through the bound declarations; at run time the object
//! holds the Rust value, which moves in and out like the value of an opaque type. The block
//! proves theorems about the models (`lean/foreign.lean`); here the Rust functions are checked
//! to do what those theorems say, and every value made is dropped exactly once.

use inlean::Nat;
use inlean_foreign::lean::*;
use inlean_foreign::{counts, since, Account, Counter, Counts, Name, Shape};

/// Runs `f` twice and checks that the second run leaves the number of live objects where it
/// was, and that every counted value it made was dropped. The first run may make constants
/// that Lean keeps, such as the value of `Counter.zero`, which are never dropped.
fn scenario(what: &str, f: impl Fn()) {
    f();
    let start = counts();
    let live = inlean::__rt::live_objects();
    f();
    assert_eq!(inlean::__rt::live_objects() - live, 0, "{what}: Lean objects left");
    let c = since(start);
    assert_eq!(c.creates, c.drops, "{what}: values made and dropped differ: {c:?}");
}

fn n(value: u64) -> Nat {
    Nat::from(value as u128)
}

#[test]
fn the_bound_declarations_of_a_counter() {
    scenario("counter", || {
        assert_eq!(counter_value(Counter::new(41)), n(41));
        assert_eq!(counter_incr(Counter::new(41)), Counter::new(42));
        assert_eq!(counter_add(Counter::new(40), n(2)), Counter::new(42));
        assert!(counter_same(Counter::new(3), Counter::new(3)));
        assert!(!counter_same(Counter::new(3), Counter::new(4)));
        let c = Counter::new(9);
        assert!(counter_same(&c, &c));
    });
}

/// The theorems of the block about the model, checked on the Rust values.
#[test]
fn what_the_theorems_say_holds_for_the_rust_values() {
    scenario("theorems", || {
        for v in [0, 1, 99, u64::MAX - 1] {
            // `Counter.incr_value`
            assert_eq!(counter_value(counter_incr(Counter::new(v))), n(v + 1));
            // `Counter.same_self`
            let c = Counter::new(v);
            assert!(counter_same(&c, &c));
        }
        for (v, k) in [(0, 0), (5, 7), (u64::MAX - 10, 10)] {
            // `Counter.add_value` and `bump_value`
            assert_eq!(counter_value(counter_add(Counter::new(v), n(k))), n(v + k));
            assert_eq!(counter_value(counter_bump(Counter::new(v), n(k))), n(v + k));
        }
        // `Counter.zero_value`, through the constant `Counter.zero.incr`.
        assert_eq!(counter_fresh_value(0), n(1));
    });
}

#[test]
fn counters_in_folds_arrays_options_lists_and_pairs() {
    scenario("containers", || {
        assert_eq!(counter_bump(Counter::new(40), n(2)), Counter::new(42));
        assert_eq!(counter_bump(&Counter::new(1), n(0)), Counter::new(1));
        assert_eq!(counter_total(vec![Counter::new(1), Counter::new(2), Counter::new(39)]), n(42));
        assert_eq!(counter_total(Vec::<Counter>::new()), n(0));
        assert_eq!(counter_incr_all(vec![Counter::new(1), Counter::new(5)]), vec![Counter::new(2), Counter::new(6)]);
        assert_eq!(counter_incr_some(Some(Counter::new(8))), Some(Counter::new(9)));
        assert_eq!(counter_incr_some(None::<Counter>), None);
        assert_eq!(counter_pair(Counter::new(4)), (Counter::new(5), n(4)));
        assert_eq!(counter_twice(Counter::new(4)), (Counter::new(4), Counter::new(4)));
        assert_eq!(counter_max(vec![Counter::new(3), Counter::new(9), Counter::new(5)]), Some(Counter::new(9)));
        assert_eq!(counter_max(Vec::<Counter>::new()), None);
    });
}

/// `cs[0]!` needs `Inhabited Counter`, whose default is the bound constant `Counter.zero`.
#[test]
fn indexing_with_a_default_from_a_bound_constant() {
    scenario("index", || {
        assert_eq!(counter_first_or_zero(vec![Counter::new(7), Counter::new(8)]), Counter::new(7));
    });
    // Out of bounds, Lean's `panic!` is a Rust panic here.
    let out = std::panic::catch_unwind(|| counter_first_or_zero(Vec::<Counter>::new()));
    assert!(out.is_err());
    assert_eq!(counter_first_or_zero(vec![Counter::new(1)]), Counter::new(1), "later calls work");
}

/// A constant that holds a Rust value, `Counter.zero.incr`, is computed once and kept: each
/// call takes a clone of the kept value.
#[test]
fn a_kept_constant_is_cloned_out() {
    let made = counter_fresh(0);
    assert_eq!(made, Counter::new(1));
    let live = inlean::__rt::live_objects();
    let start = counts();
    assert_eq!(counter_fresh(0), Counter::new(1), "a second call reads the same constant");
    let c = since(start);
    assert_eq!(c.clones, 1, "{c:?}");
    assert_eq!(inlean::__rt::live_objects(), live, "a second round leaves nothing more");
}

#[test]
fn a_counter_as_a_field_of_a_generated_structure() {
    scenario("tally", || {
        let t = tally_new("clicks");
        assert_eq!(t.label, "clicks");
        assert_eq!(t.counter, Counter::new(0));
        let t = tally_tick(tally_tick(t));
        assert_eq!(t.counter, Counter::new(2));
        assert_eq!(tally_value(&t), n(2));
        let t = Tally { label: "made in Rust".to_owned(), counter: Counter::new(10) };
        let t = tally_tick(t);
        assert_eq!(t, Tally { label: "made in Rust".to_owned(), counter: Counter::new(11) });
        assert_eq!(tally_value(t), n(11));
    });
}

#[test]
fn a_model_with_several_fields() {
    scenario("account", || {
        let a = account_open("ada", vec![100, 250, 0]);
        assert_eq!(a, Account::new("ada", 350));
        assert_eq!(account_balance(&a), n(350));
        assert_eq!(account_summary(&a), "ada: 350");
        assert_eq!(account_summary(Account::new("bob", 7)), "bob: 7");
        assert_eq!(account_open("", Vec::new()), Account::new("", 0));
    });
}

#[test]
fn an_inductive_model_with_constructors_that_carry_fields() {
    scenario("shape", || {
        assert_eq!(shape_circle(n(3)), Shape::Circle(3));
        assert_eq!(shape_rect(n(2), n(5)), Shape::Rect(2, 5));
        assert_eq!(shape_size(Shape::Circle(3)), n(3));
        assert_eq!(shape_size(Shape::Rect(2, 5)), n(7));
        // `Shape.scale_size`: the size of a scaled shape is the size times the factor.
        let shapes = vec![Shape::Circle(3), Shape::Rect(2, 5), Shape::Rect(0, 0)];
        for k in [0, 1, 4] {
            let expected: Vec<Nat> = shapes.iter().map(|s| n(k * u64::try_from(&shape_size(s)).unwrap())).collect();
            assert_eq!(shape_scaled_sizes(&shapes, n(k)), expected);
        }
    });
}

/// A model that is one `String`: Lean passes a `Name` as that field, an object, and the object
/// holds the Rust `Name`.
#[test]
fn a_model_over_one_string() {
    scenario("name", || {
        assert_eq!(name_of("ada"), Name("ada".to_owned()));
        assert_eq!(name_length(Name("日本".to_owned())), n(2));
        assert_eq!(name_greet(&Name("bob".to_owned())), "hello, bob");
        assert_eq!(name_greet_all(vec!["a".to_owned(), "".to_owned()]), vec!["hello, a".to_owned(), "hello, ".to_owned()]);
        // `Name.ofString_length`
        for text in ["", "abc", "日本語"] {
            assert_eq!(name_length(name_of(text)), n(text.chars().count() as u64));
        }
    });
}

/// The counts of what `f` does, with its result.
fn counting<T>(f: impl FnOnce() -> T) -> (T, Counts) {
    let start = counts();
    let out = f();
    (out, since(start))
}

/// A lent parameter reaches the Rust function as a reference into the Lean object; an owned
/// one that Lean holds the only reference to is moved out of the object, not cloned.
#[test]
fn lent_values_are_not_cloned_and_owned_ones_are_moved() {
    scenario("discipline", || {
        // Moved into Lean, lent to `Counter.value`, dropped by Lean.
        let (v, c) = counting(|| counter_value(Counter::new(5)));
        assert_eq!(v, n(5));
        assert_eq!(c, Counts { creates: 1, clones: 0, drops: 1 });
        // The caller keeps it: lent to the export, and from there to `Counter.value`, which
        // only reads it. Nothing is cloned.
        let kept = Counter::new(5);
        let (v, c) = counting(|| counter_value(&kept));
        assert_eq!(v, n(5));
        assert_eq!(c, Counts::default());
        // Moved in, moved out of the object into `Counter::incr`, which changes it in place,
        // and moved back.
        let given = Counter::new(5);
        let (got, c) = counting(|| counter_incr(given));
        assert_eq!(got, Counter::new(6));
        assert_eq!(c, Counts::default(), "nothing cloned or dropped");
        // Ten times in a fold: still nothing cloned.
        let (got, c) = counting(|| counter_bump(got, n(10)));
        assert_eq!(got, Counter::new(16));
        assert_eq!(c, Counts::default());
        // Kept by the caller and lent: `Counter::incr` takes the value owned, so it gets the
        // one clone, which is moved from there on. The caller's value is untouched.
        let (got, c) = counting(|| counter_incr(&kept));
        assert_eq!(got, Counter::new(6));
        assert_eq!(c, Counts { creates: 1, clones: 1, drops: 0 });
        assert_eq!(kept, Counter::new(5));
        // Both lent: neither cloned.
        let (same, c) = counting(|| counter_same(Counter::new(1), Counter::new(1)));
        assert!(same);
        assert_eq!(c, Counts { creates: 2, clones: 0, drops: 2 });
        // An array given up: each element moves into `Counter::incr`.
        let cs = vec![Counter::new(1), Counter::new(2), Counter::new(3)];
        let (got, c) = counting(|| counter_incr_all(cs));
        assert_eq!(got, vec![Counter::new(2), Counter::new(3), Counter::new(4)]);
        assert_eq!(c, Counts::default());
        // A multi-field value through a fold of `Account.deposit`.
        let (a, c) = counting(|| account_open("ada", vec![1, 2, 3]));
        assert_eq!(c, Counts { creates: 1, clones: 0, drops: 0 }, "made once by `Account::open`, then moved");
        let (_, c) = counting(|| account_summary(a));
        assert_eq!(c, Counts { creates: 0, clones: 0, drops: 1 }, "both lent, then dropped by Lean");
    });
}

/// A value that Lean holds twice comes out once moved and once cloned.
#[test]
fn a_counter_held_twice() {
    scenario("twice", || {
        let ((a, b), c) = counting(|| counter_twice(Counter::new(3)));
        assert_eq!((&a, &b), (&Counter::new(3), &Counter::new(3)));
        assert_eq!(c, Counts { creates: 2, clones: 1, drops: 0 });
        // `(c.incr, c.value)` uses `c` twice: `Counter.incr` gets a shared object, so the
        // value it is given is a clone.
        let ((x, v), c) = counting(|| counter_pair(Counter::new(3)));
        assert_eq!((x, v), (Counter::new(4), n(3)));
        assert_eq!(c.clones, 1, "{c:?}");
    });
}

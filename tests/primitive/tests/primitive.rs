//! Primitive types at the boundary: the crate's `U256`, `Big` and `Pt` in place of
//! `[u64; 4]`, `Nat` and the generated `Point`, by value and by reference, as results, in
//! structure fields and inside options, arrays and pairs, without leaks.

use inlean_primitive::lean::*;
use inlean_primitive::{Big, Pt, U256};

/// `a + b` modulo 2^256, and whether it wrapped.
fn add256(a: U256, b: U256) -> (U256, bool) {
    let mut out = [0u64; 4];
    let mut carry = false;
    for i in 0..4 {
        let (s, c1) = a.0[i].overflowing_add(b.0[i]);
        let (s, c2) = s.overflowing_add(carry as u64);
        out[i] = s;
        carry = c1 || c2;
    }
    (U256(out), carry)
}

fn big(text: &str) -> Big {
    Big(text.parse::<inlean::Nat>().unwrap().to_limbs())
}

fn show(b: &Big) -> String {
    inlean::Nat::from_limbs(&b.0).to_string()
}

fn values() -> Vec<U256> {
    vec![
        U256([0; 4]),
        U256([1, 0, 0, 0]),
        U256([u64::MAX, 0, 0, 0]),
        U256([0, 1, 0, 0]),
        U256([0, 0, 0, 1 << 63]),
        U256([u64::MAX; 4]),
        U256([0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210, 7, 0x8000_0000_0000_0001]),
    ]
}

fn no_leaks(what: &str, f: impl Fn()) {
    f();
    let start = inlean::__rt::live_objects();
    f();
    assert_eq!(inlean::__rt::live_objects() - start, 0, "{what} leaked");
}

#[test]
fn values_and_references_are_both_accepted() {
    for a in values() {
        for b in values() {
            let expected = add256(a, b).0;
            // By value, by reference, and mixed.
            let by_value: U256 = prim_add(a, b);
            assert_eq!(by_value, expected);
            assert_eq!(prim_add(&a, &b), expected);
            assert_eq!(prim_add(a, &b), expected);
            assert_eq!(prim_add(&a, b), expected);
            no_leaks("prim_add", || {
                prim_add(&a, b);
            });
        }
    }
}

#[test]
fn primitive_nat_arguments_and_results() {
    for n in ["0", "1", "9223372036854775807", "9223372036854775808", "18446744073709551615", "18446744073709551616", "340282366920938463463374607431768211456"] {
        let x = big(n);
        let succ: Big = prim_succ(&x);
        let expected: inlean::Nat = n.parse().unwrap();
        let expected = unsafe {
            inlean::Nat::from_raw(inlean::__rt::nat::nat_add(expected.as_raw(), inlean::Nat::from(1u8).as_raw()))
        };
        assert_eq!(succ, Big(expected.to_limbs()), "{n} + 1");
        assert_eq!(prim_succ(x.clone()), succ);
        // Big holds limbs without leading zeros, as `to_limbs` gives them.
        assert_ne!(succ.0.last(), Some(&0));
        no_leaks("prim_succ", || {
            prim_succ(&x);
        });
    }
    // Padding with zero limbs is accepted on the way in.
    assert_eq!(prim_succ(Big(vec![4, 0, 0])), Big(vec![5]));
    assert_eq!(prim_succ(Big(vec![])), Big(vec![1]));

    // Both primitive types in one signature.
    assert_eq!(prim_mul_nat(U256([0, 1, 0, 0]), Big::from_u64(3)), Big(vec![0, 3]));
    assert_eq!(prim_mul_nat(&U256([u64::MAX; 4]), &Big::from_u64(0)), Big(vec![]));
    assert_eq!(prim_mul_nat(U256([u64::MAX; 4]), Big(vec![0, 1])), Big(vec![0, u64::MAX, u64::MAX, u64::MAX, u64::MAX]));
    // A primitive `Nat` reduced into the primitive `BitVec 256`.
    assert_eq!(prim_of_nat(Big(vec![1, 2, 3, 4, 5])), U256([1, 2, 3, 4]));
    assert_eq!(prim_of_nat(&big("115792089237316195423570985008687907853269984665640564039457584007913129639936")), U256([0; 4]));
    no_leaks("prim_mul_nat", || {
        prim_mul_nat(U256([u64::MAX; 4]), Big(vec![0, 1]));
    });
}

#[test]
fn nested_in_options_arrays_and_pairs() {
    for a in values() {
        for b in values() {
            let (sum, wrapped) = add256(a, b);
            let checked: Option<U256> = prim_checked(a, &b);
            assert_eq!(checked, (!wrapped).then_some(sum));
        }
    }
    let xs = values();
    let mut total = U256([0; 4]);
    for x in &xs {
        total = add256(total, *x).0;
    }
    let (sum, count): (U256, Big) = prim_sum(&xs);
    assert_eq!(sum, total);
    assert_eq!(count, Big::from_u64(xs.len() as u64));
    assert_eq!(prim_sum(&[]), (U256([0; 4]), Big(vec![])));

    let naturals = vec![big("0"), big("1"), big("9223372036854775808"), big("340282366920938463463374607431768211455")];
    let doubled: Vec<Big> = prim_doubles(&naturals);
    assert_eq!(doubled.iter().map(show).collect::<Vec<_>>(), ["0", "2", "18446744073709551616", "680564733841876926926749214863536422910"]);

    let options = vec![None, Some(big("5")), None, Some(big("18446744073709551616"))];
    let (first, wide): (Option<Big>, Vec<U256>) = prim_firsts(&options);
    assert_eq!(first, Some(big("5")));
    assert_eq!(wide, vec![U256([5, 0, 0, 0]), U256([0, 1, 0, 0])]);
    assert_eq!(prim_firsts(&[None, None]), (None, vec![]));
    no_leaks("nested", || {
        prim_sum(&xs);
        prim_doubles(&naturals);
        prim_firsts(&options);
    });
}

#[test]
fn structure_fields_of_primitive_types() {
    let account: Account = prim_open("ada", Big::from_u64(3));
    assert_eq!(account.id, Big::from_u64(3));
    assert_eq!(account.balance, U256([3, 0, 0, 1 << 63]));
    assert!(account.history.is_empty());
    assert_eq!(account.owner, "ada");
    assert_eq!(account.limit, Some(Big::from_u64(9)));
    assert_eq!(prim_open("z", Big(vec![])).limit, None);

    let mut a = account.clone();
    let deposits = [U256([1, 0, 0, 0]), U256([u64::MAX; 4]), U256([0, 0, 0, 1 << 63])];
    for (i, d) in deposits.iter().enumerate() {
        let before = a.clone();
        a = if i % 2 == 0 { prim_deposit(&a, d) } else { prim_deposit(&a, *d) };
        assert_eq!(a.balance, add256(before.balance, *d).0);
        assert_eq!(a.history.last(), Some(d));
        assert_eq!(a.history.len(), i + 1);
        assert_eq!(a.owner, "ada");
        assert_eq!(a.limit, Some(Big::from_u64(9)));
    }
    assert_eq!(a.id, Big::from_u64(6));
    // A structure built in Rust, with primitive values that need limbs on the heap.
    let rich = Account {
        id: big("340282366920938463463374607431768211456"),
        balance: U256([u64::MAX; 4]),
        history: values(),
        owner: "é".into(),
        limit: Some(Big(vec![0, 0, 1])),
    };
    let after = prim_deposit(&rich, U256([1, 0, 0, 0]));
    assert_eq!(after.balance, U256([0; 4]));
    assert_eq!(show(&after.id), "340282366920938463463374607431768211457");
    assert_eq!(after.history.len(), values().len() + 1);
    assert_eq!(after.limit, rich.limit);
    no_leaks("account", || {
        prim_deposit(&rich, U256([1, 0, 0, 0]));
        prim_open("x", Big::from_u64(1 << 40));
    });
}

/// The derives a structure with a field of a primitive type has: only those every type can be assumed
/// to have.
#[test]
fn structure_with_primitive_fields_derives_clone_debug_partial_eq() {
    fn assert_derives<T: Clone + std::fmt::Debug + PartialEq>() {}
    assert_derives::<Account>();
    let a = prim_open("x", Big::from_u64(1));
    assert_eq!(a.clone(), a);
    assert!(format!("{a:?}").contains("Account"));
}

#[test]
fn primitive_generated_structure() {
    let a = Pt { x: 10, y: 20 };
    let b = Pt { x: 30, y: 41 };
    let m: Pt = prim_midpoint(a, &b);
    assert_eq!(m, Pt { x: 20, y: 30 });
    assert_eq!(prim_midpoint(&a, b), m);
    let (last, total): (Option<Pt>, Big) = prim_path(&[a, b, m]);
    assert_eq!(last, Some(m));
    assert_eq!(total, Big::from_u64(10 + 20 + 30 + 41 + 20 + 30));
    assert_eq!(prim_path(&[]), (None, Big(vec![])));
    no_leaks("points", || {
        prim_midpoint(a, b);
        prim_path(&[a, b]);
    });
}

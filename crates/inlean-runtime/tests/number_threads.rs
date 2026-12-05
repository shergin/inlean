//! `Nat` and `Int` across threads. What a `Nat` or an `Int` holds is never an object that
//! something else counts: a number in the pointer bits, the only reference to an object, or a
//! persistent object that is never counted. So they can be sent, shared, cloned and dropped on
//! any thread. These tests do all of that with small and big numbers, and check the codec paths
//! that decide between taking an object and copying it. They need no Lean, and run under Miri,
//! which reports data races, leaks and undefined behaviour; the loop counts are small there.

use inlean_runtime::codec::{self, Codec};
use inlean_runtime::{inc, is_exclusive, Constant, Int, Nat, Obj, Value};
use std::collections::{HashMap, HashSet};
use std::hash::BuildHasher;
use std::sync::Arc;

/// How many times a loop runs: few under Miri, which is slow.
fn rounds(normal: usize) -> usize {
    if cfg!(miri) {
        2
    } else {
        normal
    }
}

/// Numbers of every representation: in the pointer bits, at the edges of a machine word, and
/// of several limbs.
fn nats() -> Vec<Nat> {
    vec![
        Nat::from(0u8),
        Nat::from(7u8),
        Nat::from((1u64 << 63) - 1),
        Nat::from(1u64 << 63),
        Nat::from(u64::MAX),
        Nat::from_limbs(&[0, 1]),
        Nat::from_limbs(&[3, 5, 7, 11]),
    ]
}

fn ints() -> Vec<Int> {
    vec![
        Int::from(0i8),
        Int::from(-7i8),
        Int::from(i32::MIN as i64 - 1),
        Int::from(i64::MIN),
        Int::from(-(1i128 << 64)),
        Int::from(i128::MAX),
        Int::from(i128::MIN),
        negative(&big_int()),
    ]
}

/// An `Int` of several limbs.
fn big_int() -> Int {
    Int::from(Nat::from_limbs(&[9, 8, 7, 6]))
}

/// `-x` for an `Int` of several limbs, through its decimal text.
fn negative(x: &Int) -> Int {
    format!("-{x}").parse().unwrap()
}

fn assert_send_sync<T: Send + Sync>() {}

#[test]
fn numbers_and_collections_of_them_are_send_and_sync() {
    assert_send_sync::<Nat>();
    assert_send_sync::<Int>();
    assert_send_sync::<Vec<Nat>>();
    assert_send_sync::<Arc<HashMap<Nat, Int>>>();
}

#[test]
fn sent_to_another_thread_and_dropped_there() {
    for _ in 0..rounds(20) {
        let (n, i) = (nats(), ints());
        let texts: Vec<String> = n.iter().map(ToString::to_string).chain(i.iter().map(ToString::to_string)).collect();
        let back = std::thread::spawn(move || {
            let seen: Vec<String> = n.iter().map(ToString::to_string).chain(i.iter().map(ToString::to_string)).collect();
            drop((n, i));
            seen
        })
        .join()
        .unwrap();
        assert_eq!(back, texts);
    }
}

#[test]
fn shared_by_reference_and_read_at_once() {
    let n = nats();
    let i = ints();
    let hasher = std::collections::hash_map::RandomState::new();
    let expected: Vec<(String, Vec<u64>, u64, Option<u64>)> =
        n.iter().map(|x| (x.to_string(), x.to_limbs(), hasher.hash_one(x), u64::try_from(x).ok())).collect();
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                for _ in 0..rounds(50) {
                    for (x, e) in n.iter().zip(&expected) {
                        assert_eq!((x.to_string(), x.to_limbs(), hasher.hash_one(x), u64::try_from(x).ok()), *e);
                        let copy = x.clone();
                        assert_eq!(&copy, x);
                        assert_eq!(copy.cmp(x), std::cmp::Ordering::Equal);
                    }
                    for pair in n.windows(2) {
                        assert!(pair[0] < pair[1]);
                    }
                    for x in &i {
                        assert_eq!(x.clone(), *x);
                        assert_eq!(x.to_string().parse::<Int>().unwrap(), *x);
                        let _ = i128::try_from(x);
                        let _ = hasher.hash_one(x);
                    }
                }
            });
        }
    });
}

#[test]
fn shared_in_an_arc_and_dropped_last_elsewhere() {
    for _ in 0..rounds(10) {
        let shared = Arc::new((nats(), ints()));
        let handles: Vec<_> = (0..3)
            .map(|_| {
                let shared = shared.clone();
                std::thread::spawn(move || {
                    let total: usize = shared.0.iter().map(|x| x.to_limbs().len()).sum();
                    (total, shared)
                })
            })
            .collect();
        drop(shared);
        // The last `Arc` goes on a thread that did not make the numbers.
        let held: Vec<_> = handles.into_iter().map(|h| h.join().unwrap()).collect();
        std::thread::spawn(move || drop(held)).join().unwrap();
    }
}

#[test]
fn cloned_here_and_compared_there() {
    let originals = nats();
    let copies: Vec<Nat> = originals.iter().map(Nat::clone).collect();
    let int_copies: Vec<Int> = ints().iter().map(Int::clone).collect();
    std::thread::scope(|scope| {
        scope.spawn(|| {
            assert_eq!(copies, originals);
            assert_eq!(int_copies, ints());
        });
    });
    // A big number's clone is an object of its own; a small one is the same pointer bits.
    for (x, c) in originals.iter().zip(&copies) {
        if x.to_limbs().len() > 1 || u64::try_from(x).is_ok_and(|v| v >= 1 << 63) {
            assert_ne!(x.as_raw(), c.as_raw(), "{x}");
        } else {
            assert_eq!(x.as_raw(), c.as_raw(), "{x}");
        }
    }
}

#[test]
fn collections_built_here_and_consumed_there() {
    for _ in 0..rounds(10) {
        let v: Vec<Nat> = nats().into_iter().chain(nats()).collect();
        let m: HashMap<Nat, Int> = nats().into_iter().zip(ints()).collect();
        let (len, found) = std::thread::spawn(move || {
            let found = nats().iter().zip(ints()).all(|(k, value)| m.get(k) == Some(&value));
            (v.into_iter().map(|x| x.to_limbs().len()).sum::<usize>(), found)
        })
        .join()
        .unwrap();
        assert!(found);
        assert_eq!(len, 2 * nats().iter().map(|x| x.to_limbs().len()).sum::<usize>());
    }
}

/// A big number in an object, owned by the test.
fn big() -> Nat {
    Nat::from_limbs(&[1, 2, 3])
}

#[test]
fn codec_from_lean_takes_an_exclusive_object_and_copies_a_shared_one() {
    unsafe {
        // Exclusive: taken.
        let raw = big().into_raw();
        let n = codec::Nat::from_lean(Value::from_raw(raw));
        assert_eq!(n.as_raw(), raw);
        // Shared: copied, and the other reference still reads right and is released.
        let raw = big().into_raw();
        inc(raw);
        let n = codec::Nat::from_lean(Value::from_raw(raw));
        assert_ne!(n.as_raw(), raw);
        assert!(is_exclusive(raw), "the copy gave up its reference");
        assert_eq!(Nat::from_raw(raw), big());
        assert_eq!(n, big());
        // The same for `Int`.
        let raw = negative(&big_int()).into_raw();
        let i = codec::Int::from_lean(Value::from_raw(raw));
        assert_eq!(i.as_raw(), raw);
        let raw = negative(&big_int()).into_raw();
        inc(raw);
        let i = codec::Int::from_lean(Value::from_raw(raw));
        assert_ne!(i.as_raw(), raw);
        assert_eq!(Int::from_raw(raw), negative(&big_int()));
        assert_eq!(i, negative(&big_int()));
    }
}

#[test]
fn codec_to_lean_lend_and_into_lean() {
    let n = big();
    // `to_lean` of a big number makes an object of its own.
    let value = codec::Nat::to_lean(&n);
    assert_ne!(value.as_raw(), n.as_raw());
    assert!(unsafe { is_exclusive(n.as_raw()) && is_exclusive(value.as_raw()) });
    // `lend` gives the Lean object itself, without counting it; a clone made inside is a copy.
    let raw = value.as_raw();
    let (same, copy) = codec::Nat::lend(&value, |x: &Nat| (x.as_raw() == raw, x.clone()));
    assert!(same);
    assert_ne!(copy.as_raw(), raw);
    assert!(unsafe { is_exclusive(raw) }, "nothing counted it");
    assert_eq!(codec::Nat::from_lean(value), n);
    // `into_lean` moves.
    let raw = n.as_raw();
    let value = codec::Nat::into_lean(n);
    assert_eq!(value.as_raw(), raw);
    drop(value);
    // The same for `Int`.
    let i = negative(&big_int());
    let value = codec::Int::to_lean(&i);
    assert_ne!(value.as_raw(), i.as_raw());
    let raw = value.as_raw();
    let (same, copy) = codec::Int::lend(&value, |x: &Int| (x.as_raw() == raw, x.clone()));
    assert!(same);
    assert_ne!(copy.as_raw(), raw);
    assert_eq!(copy, i);
    let raw = i.as_raw();
    assert_eq!(codec::Int::into_lean(i).as_raw(), raw);
}

/// A number in a constant: persistent, never counted. Clones share it, drops do nothing, and
/// threads read it at once. The constant keeps it for the life of the process.
#[test]
fn a_persistent_number() {
    static BIG: Constant = Constant::new();
    unsafe fn init() -> Obj {
        Nat::from_limbs(&[5, 6, 7]).into_raw()
    }
    let raw = unsafe { BIG.get(init) };
    let n = unsafe { Nat::owning(raw) };
    assert_eq!(n.as_raw(), raw, "taken as it is");
    let copies: Vec<Nat> = (0..4).map(|_| n.clone()).collect();
    assert!(copies.iter().all(|c| c.as_raw() == raw), "clones share it");
    drop(copies);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                for _ in 0..rounds(50) {
                    let mine = n.clone();
                    assert_eq!(mine.as_raw(), n.as_raw());
                    assert_eq!(mine.to_limbs(), [5, 6, 7]);
                    drop(mine);
                    let other = unsafe { Nat::owning(BIG.get(init)) };
                    assert_eq!(other, n);
                }
            });
        }
    });
    drop(n);
    assert_eq!(unsafe { Nat::from_raw(BIG.get(init)) }.to_limbs(), [5, 6, 7], "still there");
}

/// A thread that only frees numbers made elsewhere, and then ends. Under Miri a block left in
/// its pool would be a leak.
#[test]
fn a_thread_that_only_frees() {
    for _ in 0..rounds(5) {
        let made: Vec<Nat> = (0..20u64).map(|k| Nat::from_limbs(&[k, k + 1, k + 2])).collect();
        let ints: Vec<Int> = (0..20i128).map(|k| Int::from(-(k << 70))).collect();
        std::thread::spawn(move || drop((made, ints))).join().unwrap();
    }
}

#[test]
fn hash_agrees_with_equality() {
    let hasher = std::collections::hash_map::RandomState::new();
    // The same number made in different ways.
    let same = [
        (Nat::from(1u64 << 63), Nat::from_limbs(&[1 << 63])),
        (Nat::from(1u64 << 63), "9223372036854775808".parse().unwrap()),
        (Nat::from(5u8), Nat::from_limbs(&[5, 0, 0])),
        (Nat::from(0u8), Nat::from_limbs(&[])),
        (Nat::from(u128::MAX), Nat::from_limbs(&[u64::MAX, u64::MAX])),
        (big(), big().clone()),
    ];
    for (a, b) in &same {
        assert_eq!(a, b);
        assert_eq!(hasher.hash_one(a), hasher.hash_one(b), "{a}");
    }
    let ints_same = [
        (Int::from(-5i8), "-5".parse().unwrap()),
        (Int::from(Nat::from(5u8)), Int::from(5i8)),
        (Int::from(i64::MIN), Int::from(i64::MIN as i128)),
        (negative(&big_int()), negative(&big_int()).clone()),
    ];
    for (a, b) in &ints_same {
        assert_eq!(a, b);
        assert_eq!(hasher.hash_one(a), hasher.hash_one(b), "{a}");
    }
    let different: Vec<u64> = nats().iter().map(|x| hasher.hash_one(x)).collect();
    let distinct: HashSet<u64> = different.iter().copied().collect();
    assert_eq!(distinct.len(), different.len(), "different numbers hash differently here");
    assert_ne!(hasher.hash_one(Int::from(5i8)), hasher.hash_one(Int::from(-5i8)));
}

#[test]
fn sets_of_numbers() {
    let set: HashSet<Nat> = nats().into_iter().collect();
    for x in nats() {
        assert!(set.contains(&x));
        assert!(set.contains(&x.clone()));
    }
    assert!(!set.contains(&Nat::from(8u8)));
    assert!(!set.contains(&Nat::from_limbs(&[3, 5, 7, 12])));
    let ints: HashSet<Int> = ints().into_iter().collect();
    for x in self::ints() {
        assert!(ints.contains(&x));
    }
    assert!(!ints.contains(&Int::from(7i8)));
    // Built on one thread, read on another.
    std::thread::scope(|scope| {
        scope.spawn(|| assert!(nats().iter().all(|x| set.contains(x))));
    });
}

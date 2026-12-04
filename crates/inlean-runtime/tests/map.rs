//! `inlean_runtime::map` directly, with Rust stand-ins for the Lean instances: a `BEq` and a
//! `Hashable` are closures, so they can be made here from Rust functions. Keys are small
//! numbers in the pointer bits; values are `Nat`s.

use inlean_runtime::{alloc_closure, box_, box_uint64, dec, inc, is_scalar, live_objects, map, obj_tag, unbox, ctor_get, Nat, Obj};

unsafe fn beq_numbers(a: Obj, b: Obj) -> Obj {
    box_((unbox(a) == unbox(b)) as usize)
}

/// A lawful but coarse hash: keys collide in groups of five.
unsafe fn hash_mod5(a: Obj) -> Obj {
    box_uint64((unbox(a) % 5) as u64)
}

fn instances() -> (Obj, Obj) {
    unsafe {
        (
            alloc_closure(beq_numbers as unsafe fn(Obj, Obj) -> Obj as *const (), 2, 0),
            alloc_closure(hash_mod5 as unsafe fn(Obj) -> Obj as *const (), 1, 0),
        )
    }
}

/// The entries of a map as (key, value) numbers, in order.
fn entries(m: Obj) -> Vec<(usize, String)> {
    unsafe {
        let list = map::to_list(m);
        let mut out = Vec::new();
        let mut rest = list;
        while !is_scalar(rest) {
            let pair = ctor_get(rest, 0);
            let value = ctor_get(pair, 1);
            inc(value);
            out.push((unbox(ctor_get(pair, 0)), Nat::from_raw(value).to_string()));
            rest = ctor_get(rest, 1);
        }
        dec(list);
        out
    }
}

fn get(beq: Obj, hash: Obj, m: Obj, k: usize) -> Option<String> {
    unsafe {
        let o = map::get_opt(beq, hash, m, box_(k));
        if obj_tag(o) == 0 {
            return None;
        }
        let v = ctor_get(o, 0);
        inc(v);
        dec(o);
        Some(Nat::from_raw(v).to_string())
    }
}

fn nat(v: u128) -> Obj {
    Nat::from(v).into_raw()
}

/// The model: a list of entries in insertion order.
fn model_insert(l: &mut Vec<(usize, String)>, k: usize, v: &str) {
    match l.iter_mut().find(|e| e.0 == k) {
        Some(e) => e.1 = v.to_owned(),
        None => l.push((k, v.to_owned())),
    }
}

#[test]
fn agrees_with_a_list_through_compaction() {
    let start = live_objects();
    let (beq, hash) = instances();
    let mut m = map::empty();
    let mut model: Vec<(usize, String)> = Vec::new();
    let mut seed = 1u64;
    for step in 0..5000u64 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let k = ((seed >> 33) % 40) as usize;
        let erasing = (step / 100) % 2 == 1;
        if (seed >> 20) % 10 < if erasing { 8 } else { 3 } {
            m = unsafe { map::erase(beq, hash, m, box_(k)) };
            model.retain(|e| e.0 != k);
        } else {
            let v = (u64::MAX as u128 + step as u128).to_string();
            m = unsafe { map::insert(beq, hash, m, box_(k), nat(v.parse().unwrap())) };
            model_insert(&mut model, k, &v);
        }
        if step % 7 == 0 {
            assert_eq!(entries(m), model, "after step {step}");
            assert_eq!(unsafe { unbox(map::size(m)) }, model.len());
            for probe in 0..45 {
                assert_eq!(get(beq, hash, m, probe), model.iter().find(|e| e.0 == probe).map(|e| e.1.clone()));
            }
        }
    }
    unsafe {
        dec(m);
        dec(beq);
        dec(hash);
    }
    assert_eq!(live_objects(), start);
}

#[test]
fn a_shared_map_is_copied_before_a_change() {
    let start = live_objects();
    let (beq, hash) = instances();
    unsafe {
        let m = map::insert(beq, hash, map::empty(), box_(1), nat(10));
        let m = map::insert(beq, hash, m, box_(2), nat(20));
        inc(m);
        let changed = map::insert(beq, hash, m, box_(1), nat(11));
        assert_ne!(changed, m);
        inc(m);
        let erased = map::erase(beq, hash, m, box_(2));
        assert_ne!(erased, m);
        assert_eq!(entries(m), [(1, "10".into()), (2, "20".into())]);
        assert_eq!(entries(changed), [(1, "11".into()), (2, "20".into())]);
        assert_eq!(entries(erased), [(1, "10".into())]);
        // Erasing a missing key returns the same map without copying.
        inc(m);
        let same = map::erase(beq, hash, m, box_(99));
        assert_eq!(same, m);
        dec(same);
        for o in [m, changed, erased, beq, hash] {
            dec(o);
        }
    }
    assert_eq!(live_objects(), start);
}

#[test]
fn entries_iterator_and_empty_map() {
    let start = live_objects();
    let (beq, hash) = instances();
    unsafe {
        let m = map::empty();
        assert_eq!(unbox(map::size(m)), 0);
        assert!(entries(m).is_empty());
        assert_eq!(get(beq, hash, m, 0), None);
        let m = map::insert(beq, hash, m, box_(3), nat(1));
        let m = map::insert(beq, hash, m, box_(8), nat(2));
        let seen: Vec<usize> = map::entries(m).map(|(k, _)| unbox(k)).collect();
        assert_eq!(seen, [3, 8]);
        for o in [m, beq, hash] {
            dec(o);
        }
    }
    assert_eq!(live_objects(), start);
}

/// `keep key value`: keeps even values. Captures nothing; the predicate is a Lean closure.
unsafe fn keep_even(_k: Obj, v: Obj) -> Obj {
    let n = Nat::from_raw(v);
    box_((u128::try_from(&n).unwrap() % 2 == 0) as usize)
}

/// `f key value = value + key + captured`, a closure with one fixed argument.
unsafe fn add_key(captured: Obj, k: Obj, v: Obj) -> Obj {
    let c = Nat::from_raw(captured);
    let n = Nat::from_raw(v);
    let r = u128::try_from(&n).unwrap() + unbox(k) as u128 + u128::try_from(&c).unwrap();
    Nat::from(r).into_raw()
}

#[test]
fn filter_and_map_values() {
    let start = live_objects();
    let (beq, hash) = instances();
    unsafe {
        let keep = alloc_closure(keep_even as unsafe fn(Obj, Obj) -> Obj as *const (), 2, 0);
        let f = alloc_closure(add_key as unsafe fn(Obj, Obj, Obj) -> Obj as *const (), 3, 1);
        inlean_runtime::closure_set(f, 0, nat(u64::MAX as u128));
        let mut m = map::empty();
        let mut model: Vec<(usize, String)> = Vec::new();
        for k in 0..40usize {
            let v = (k * 7) as u128;
            m = map::insert(beq, hash, m, box_(k), nat(v));
            model_insert(&mut model, k, &v.to_string());
        }
        // A shared map: filtering copies it, and the original keeps every entry.
        inc(m);
        let filtered = map::filter(keep, m);
        model.retain(|e| e.1.parse::<u128>().unwrap() % 2 == 0);
        assert_eq!(entries(filtered), model);
        assert_eq!(entries(m).len(), 40);
        // Keys that the filter removed come back at the end, as in the model.
        let mut filtered = filtered;
        for k in [1usize, 3, 2] {
            filtered = map::insert(beq, hash, filtered, box_(k), nat(1000));
            model_insert(&mut model, k, "1000");
        }
        assert_eq!(entries(filtered), model);
        for probe in 0..42 {
            assert_eq!(get(beq, hash, filtered, probe), model.iter().find(|e| e.0 == probe).map(|e| e.1.clone()));
        }
        // An unshared map filtered down to a few entries (compaction), then used.
        let mut small = map::filter(keep, filtered);
        model.retain(|e| e.1.parse::<u128>().unwrap() % 2 == 0);
        small = map::insert(beq, hash, small, box_(5), nat(2));
        model_insert(&mut model, 5, "2");
        assert_eq!(entries(small), model);
        // mapValues borrows the map: the original is unchanged and the order is kept.
        let mapped = map::map_values(f, m);
        let expected: Vec<(usize, String)> = entries(m)
            .into_iter()
            .map(|(k, v)| (k, (v.parse::<u128>().unwrap() + k as u128 + u64::MAX as u128).to_string()))
            .collect();
        assert_eq!(entries(mapped), expected);
        assert_eq!(get(beq, hash, mapped, 39), Some(expected[39].1.clone()));
        for o in [m, small, mapped, keep, f, beq, hash] {
            dec(o);
        }
    }
    assert_eq!(live_objects(), start);
}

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

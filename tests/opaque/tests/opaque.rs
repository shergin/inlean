//! Opaque types at the boundary: Rust values that Lean carries without converting them. A value
//! that moves into Lean and back is the same value (its buffer stays where it was), a value the
//! caller keeps is lent and cloned only when it comes back out, a value Lean holds twice comes out once moved and once cloned,
//! and every value is dropped exactly once, by Rust or by Lean when it gives up the last
//! reference. Each case also checks that no Lean object is left.

use inlean::Nat;
use inlean_opaque::lean::*;
use inlean_opaque::{counts, since, Counts, Node, SharedNode, Url, Wide, Zst};
use std::borrow::Cow;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::Arc;

/// Runs `f` twice and checks that the second run leaves the number of live objects where it was
/// (the first may create constants of the Lean code, which live forever), and that every
/// counted value either run made was dropped.
fn scenario(what: &str, f: impl Fn()) {
    let start = counts();
    f();
    let live = inlean::__rt::live_objects();
    f();
    assert_eq!(inlean::__rt::live_objects() - live, 0, "{what}: Lean objects left");
    let c = since(start);
    assert_eq!(c.creates, c.drops, "{what}: values made and dropped differ: {c:?}");
}

fn url(text: &str) -> Url {
    Url::new(text)
}

/// A URL long enough to sit in a buffer of its own.
fn long(c: char) -> Url {
    Url::new(&c.to_string().repeat(40))
}

/// The counts of what `f` does, with its result.
fn counting<T>(f: impl FnOnce() -> T) -> (T, Counts) {
    let start = counts();
    let out = f();
    (out, since(start))
}

#[test]
fn a_value_moves_in_and_out() {
    scenario("keep", || {
        let a = long('a');
        let pa = a.0.as_ptr();
        let (got, c) = counting(|| url_keep(a));
        assert_eq!(got.0.as_ptr(), pa, "the same buffer comes back");
        assert_eq!(c, Counts::default(), "nothing cloned or dropped");
    });
    scenario("pick", || {
        let (a, b) = (long('a'), long('b'));
        let pb = b.0.as_ptr();
        let (got, c) = counting(|| url_pick(a, b, false));
        assert_eq!(got.0.as_ptr(), pb);
        assert_eq!(c, Counts { creates: 0, clones: 0, drops: 1 }, "the argument Lean discards is dropped in the call");
        drop(got);
    });
}

#[test]
fn an_argument_lean_discards_is_dropped_once_in_the_call() {
    scenario("discard", || {
        let u = long('d');
        let (n, c) = counting(|| url_discard(u, 41u8));
        assert_eq!(n, Nat::from(42u8));
        assert_eq!(c, Counts { creates: 0, clones: 0, drops: 1 });
    });
}

#[test]
fn a_reference_is_lent_and_the_caller_keeps_its_value() {
    scenario("by reference", || {
        let kept = long('k');
        let p = kept.0.as_ptr();
        // Lent, and returned unchanged: the one clone is made on the way out.
        let (got, c) = counting(|| url_keep(&kept));
        assert_eq!(c, Counts { creates: 1, clones: 1, drops: 0 });
        assert_eq!(got, kept);
        assert_ne!(got.0.as_ptr(), p, "the result is the clone");
        assert_eq!(kept.0.as_ptr(), p);
        assert_eq!(kept.0, "k".repeat(40));
        // Both lent: only the one Lean returns is cloned, and the other is never copied.
        let other = long('o');
        let (got, c) = counting(|| url_pick(&kept, &other, true));
        assert_eq!(c, Counts { creates: 1, clones: 1, drops: 0 });
        assert_eq!(got, kept);
        let (got, c) = counting(|| url_pick(&kept, &other, false));
        assert_eq!(c, Counts { creates: 1, clones: 1, drops: 0 });
        assert_eq!(got, other);
        // Lent and dropped by Lean without being used: nothing cloned or dropped.
        let (n, c) = counting(|| url_discard(&kept, 1u8));
        assert_eq!(n, Nat::from(2u8));
        assert_eq!(c, Counts::default());
        assert_eq!((kept.0.as_ptr(), other.0.as_str()), (p, "o".repeat(40).as_str()));
    });
}

#[test]
fn a_value_lean_holds_twice_comes_out_moved_and_cloned() {
    scenario("pair", || {
        let u = long('t');
        let p = u.0.as_ptr();
        let ((x, y), c) = counting(|| url_twice(u));
        assert_eq!(c, Counts { creates: 1, clones: 1, drops: 0 });
        assert_eq!(x, y);
        assert_eq!(x.0, "t".repeat(40));
        assert_eq!([x.0.as_ptr(), y.0.as_ptr()].iter().filter(|q| **q == p).count(), 1, "one of them is the original");
    });
    scenario("enum variant", || {
        let u = long('b');
        let p = u.0.as_ptr();
        let (link, c) = counting(|| link_both(u));
        assert_eq!(c, Counts { creates: 1, clones: 1, drops: 0 });
        let Link::Both { first, second } = link else { panic!("{link:?}") };
        assert_eq!(first, second);
        assert_eq!([first.0.as_ptr(), second.0.as_ptr()].iter().filter(|q| **q == p).count(), 1);
    });
}

#[test]
fn structure_fields() {
    scenario("structure", || {
        let u = long('r');
        let p = u.0.as_ptr();
        let route = route_make(u, 3);
        assert_eq!(route.url.0.as_ptr(), p);
        assert_eq!(route.weight, 3);
        let (bumped, c) = counting(|| route_bump(&route));
        assert_eq!(c, Counts { creates: 1, clones: 1, drops: 0 });
        assert_eq!(bumped, Route { url: route.url.clone(), weight: 4 });
        let p = route.url.0.as_ptr();
        let (bumped, c) = counting(|| route_bump(route));
        assert_eq!(c, Counts::default());
        assert_eq!(bumped.url.0.as_ptr(), p);
        // Generated with `Clone`, `Debug` and `PartialEq`.
        let copy = bumped.clone();
        assert_eq!(format!("{copy:?}"), format!("{bumped:?}"));
    });
    scenario("array of structures", || {
        let routes = vec![Route { url: url("low"), weight: 1 }, Route { url: url("high"), weight: 9 }, Route { url: url("mid"), weight: 5 }];
        let (best, c) = counting(|| route_heaviest(&routes));
        assert_eq!(best, Some(url("high")));
        assert_eq!(c.clones, 3, "every element of a borrowed array is cloned");
        let (best, c) = counting(|| route_heaviest(routes));
        assert_eq!(best, Some(url("high")));
        assert_eq!(c, Counts { creates: 0, clones: 0, drops: 2 }, "the routes Lean does not return are dropped");
        assert_eq!(route_heaviest(Vec::<Route>::new()), None);
    });
}

#[test]
fn enum_variant_fields() {
    scenario("enum", || {
        let u = long('p');
        let p = u.0.as_ptr();
        let link = link_of(Some(u), "title");
        let Link::Page { url: ref inside, ref title } = link else { panic!("{link:?}") };
        assert_eq!(inside.0.as_ptr(), p);
        assert_eq!(title, "title");
        let (got, c) = counting(|| link_url(&link));
        assert_eq!(c, Counts { creates: 1, clones: 1, drops: 0 });
        assert_eq!(got.as_ref(), Some(inside));
        let (got, c) = counting(|| link_url(link));
        assert_eq!(c, Counts::default());
        assert_eq!(got.unwrap().0.as_ptr(), p);
        assert_eq!(link_of(None, "none"), Link::Absent);
        assert_eq!(link_url(Link::Absent), None);
        assert_eq!(link_url(Link::Both { first: url("1"), second: url("2") }), Some(url("2")));
    });
}

#[test]
fn arrays_and_lists() {
    scenario("array", || {
        let us = vec![long('a'), long('b'), long('c')];
        let ptrs: Vec<_> = us.iter().map(|u| u.0.as_ptr()).collect();
        let (got, c) = counting(|| urls_reverse(us));
        assert_eq!(c, Counts::default());
        assert_eq!(got.iter().map(|u| u.0.as_ptr()).collect::<Vec<_>>(), ptrs.iter().rev().copied().collect::<Vec<_>>());
        let (doubled, c) = counting(|| urls_doubled(&got));
        assert_eq!(doubled.len(), 6);
        assert_eq!(doubled[..3], got[..]);
        assert_eq!(doubled[3..], got[..]);
        // Three clones on the way in, then each of those is held twice.
        assert_eq!(c, Counts { creates: 6, clones: 6, drops: 0 });
        assert_eq!(urls_reverse(Vec::new()), Vec::<Url>::new());
    });
    scenario("list", || {
        let us = vec![long('x'), long('y')];
        let ptrs: Vec<_> = us.iter().map(|u| u.0.as_ptr()).collect();
        let list = urls_to_list(us);
        assert_eq!(list.iter().map(|u| u.0.as_ptr()).collect::<Vec<_>>(), ptrs);
        let (back, c) = counting(|| urls_of_list(list));
        assert_eq!(c, Counts::default());
        assert_eq!(back.iter().map(|u| u.0.as_ptr()).collect::<Vec<_>>(), ptrs.iter().rev().copied().collect::<Vec<_>>());
        assert_eq!(urls_of_list(&back), vec![long('x'), long('y')]);
    });
    scenario("array of arrays", || {
        let grid = vec![vec![url("a"), url("b")], vec![url("c")], vec![]];
        let expected = vec![vec![url("b"), url("a")], vec![url("c")], vec![], vec![]];
        assert_eq!(urls_grid(&grid), expected);
        let (got, c) = counting(|| urls_grid(grid));
        assert_eq!(c, Counts::default());
        assert_eq!(got, expected);
    });
}

#[test]
fn options_pairs_and_excepts() {
    scenario("option", || {
        assert_eq!(urls_head(vec![url("1"), url("2")]), Some(url("1")));
        assert_eq!(urls_head(Vec::new()), None);
        let fallback = long('f');
        let pf = fallback.0.as_ptr();
        assert_eq!(urls_or(None, fallback).0.as_ptr(), pf);
        let some = long('s');
        let ps = some.0.as_ptr();
        let (got, c) = counting(|| urls_or(Some(some), url("unused")));
        assert_eq!(got.0.as_ptr(), ps);
        assert_eq!(c, Counts { creates: 1, clones: 0, drops: 1 });
        let kept = Some(url("kept"));
        assert_eq!(urls_or(&kept, url("unused")), url("kept"));
        assert_eq!(kept, Some(url("kept")));
    });
    scenario("pair", || {
        let u = long('q');
        let p = u.0.as_ptr();
        let (text, got) = urls_swap((u, "text".to_owned()));
        assert_eq!(text, "text");
        assert_eq!(got.0.as_ptr(), p);
        let pair = (url("r"), "s".to_owned());
        assert_eq!(urls_swap(&pair), ("s".to_owned(), url("r")));
    });
    scenario("except", || {
        let u = long('e');
        let p = u.0.as_ptr();
        let got = urls_check(u, true).unwrap();
        assert_eq!(got.0.as_ptr(), p);
        let (got, c) = counting(|| urls_check(url("no"), false));
        assert_eq!(got, Err("rejected".to_owned()));
        assert_eq!(c, Counts { creates: 1, clones: 0, drops: 1 });
        let u = long('f');
        let p = u.0.as_ptr();
        match urls_fail(u, 0u8) {
            Err(e) => assert_eq!(e.0.as_ptr(), p),
            Ok(n) => panic!("{n}"),
        }
        assert_eq!(urls_fail(url("x"), 3u8), Ok(Nat::from(3u8)));
    });
}

#[test]
fn hash_map_values() {
    scenario("hash map", || {
        let keys = vec!["a".to_owned(), "b".to_owned(), "c".to_owned()];
        let values = vec![url("A"), url("B"), url("C")];
        let map = urls_index(&keys, values);
        let expected: HashMap<String, Url> = [("a", "A"), ("b", "B"), ("c", "C")].into_iter().map(|(k, v)| (k.to_owned(), url(v))).collect();
        assert_eq!(map, expected);
        let (got, c) = counting(|| urls_lookup(&map, "b"));
        assert_eq!(got, Some(url("B")));
        // The map goes to Lean as a copy, and only the value looked up comes back.
        assert_eq!(c.creates - c.drops, 1, "{c:?}");
        assert_eq!(urls_lookup(&map, "z"), None);
        let (got, c) = counting(|| urls_lookup(map, "c"));
        assert_eq!(got, Some(url("C")));
        assert_eq!(c.drops - c.creates, 2, "the values Lean does not return are dropped: {c:?}");
    });
}

#[test]
fn every_value_is_dropped_once_over_a_scenario() {
    // `scenario` runs it twice: the first run makes the constants of the Lean code.
    let start = counts();
    scenario("whole", || {
        let a = url("a");
        let route = route_make(a, 1);
        let routes = vec![route.clone(), route_bump(&route), route];
        let best = route_heaviest(&routes);
        let (x, y) = url_twice(best.clone().unwrap());
        let all = urls_doubled(vec![x, y, url_pick(&url("p"), url("q"), false)]);
        let grid = urls_grid(vec![all.clone(), all]);
        let list = urls_to_list(grid.concat());
        let map = urls_index(vec!["k".to_owned()], vec![urls_head(list).unwrap()]);
        let link = link_of(urls_lookup(&map, "k"), "t");
        let _ = (best, map, link, routes);
    });
    assert!(since(start).creates > 20, "{:?}", since(start));
}

#[test]
fn an_rc_through_a_type_alias_keeps_its_identity() {
    scenario("rc", || {
        let node: SharedNode = Rc::new(Node { name: "n".to_owned() });
        assert_eq!(Rc::strong_count(&node), 1);
        let got = shared_keep(node.clone());
        assert!(Rc::ptr_eq(&got, &node));
        assert_eq!(Rc::strong_count(&node), 2);
        drop(got);
        let got = shared_keep(&node);
        assert!(Rc::ptr_eq(&got, &node));
        assert_eq!(Rc::strong_count(&node), 2);
        let (one, many) = shared_twice(&node);
        assert!(Rc::ptr_eq(&one, &node));
        assert!(many.iter().all(|s| Rc::ptr_eq(s, &node)));
        assert_eq!(many.len(), 2);
        assert_eq!(Rc::strong_count(&node), 5);
        drop((got, one, many));
        assert_eq!(Rc::strong_count(&node), 1, "the strong count returns to its start");
        // A value Lean drops gives its count back too.
        let (_, _) = shared_twice(node.clone());
        assert_eq!(Rc::strong_count(&node), 1);
        assert_eq!(node.name, "n");
    });
}

#[test]
fn a_type_aligned_to_sixteen_bytes() {
    assert_eq!(std::mem::align_of::<Wide>(), 16);
    scenario("wide", || {
        let w = Wide::new(u128::MAX - 5, &"w".repeat(30));
        let p = w.text.as_ptr();
        let ws = vec![Wide::new(1, "one"), Wide::new(1 << 100, "two")];
        let out = wide_push(w, ws);
        assert_eq!(out.len(), 3);
        assert_eq!(out[2].n, u128::MAX - 5);
        assert_eq!(out[2].text.as_ptr(), p);
        assert_eq!(out[1], Wide::new(1 << 100, "two"));
        let (x, y) = wide_twice(&out[1]);
        assert_eq!(x, y);
        assert_eq!(x, out[1]);
        let (x, _y) = wide_twice(Wide::new(7, "seven"));
        assert_eq!(x.n, 7);
        let out = wide_push(&x, &out);
        assert_eq!(out.len(), 4);
    });
}

#[test]
fn a_zero_sized_type() {
    assert_eq!(std::mem::size_of::<Zst>(), 0);
    scenario("zst", || {
        let (many, c) = counting(|| zst_many(Zst::new(), 5u8));
        assert_eq!(many.len(), 5);
        assert_eq!(c, Counts { creates: 5, clones: 4, drops: 0 });
        let (none, c) = counting(|| zst_many(Zst::new(), 0u8));
        assert!(none.is_empty());
        assert_eq!(c, Counts { creates: 1, clones: 0, drops: 1 });
        assert_eq!(zst_keep(Zst::new()), Zst::new());
        assert_eq!(zst_keep(&many[0]), many[1]);
    });
}

#[test]
fn every_way_to_pass_an_opaque_argument() {
    scenario("forms", || {
        // By value: moved, nothing cloned.
        let u = long('v');
        let p = u.0.as_ptr();
        let (got, c) = counting(|| url_keep(u));
        assert_eq!((got.0.as_ptr(), c.clones), (p, 0), "value");
        // A reference: lent, and cloned once on the way out.
        let (got2, c) = counting(|| url_keep(&got));
        assert_eq!((got2 == got, c.clones), (true, 1), "&");
        // A box: the value moves out of it.
        let boxed = Box::new(long('b'));
        let p = boxed.0.as_ptr();
        let (got, c) = counting(|| url_keep(boxed));
        assert_eq!((got.0.as_ptr(), c.clones), (p, 0), "Box");
        // A reference to a box, an `Rc` and an `Arc`: lent, and cloned once on the way out; the
        // owner keeps its value.
        let boxed = Box::new(long('c'));
        let (got, c) = counting(|| url_keep(&boxed));
        assert_eq!((&got == &*boxed, c.clones), (true, 1), "&Box");
        let rc = Rc::new(long('r'));
        let (got, c) = counting(|| url_keep(&rc));
        assert_eq!((&got == &*rc, c.clones, Rc::strong_count(&rc)), (true, 1, 1), "&Rc");
        let arc = Arc::new(long('s'));
        let (got, c) = counting(|| url_keep(&arc));
        assert_eq!((&got == &*arc, c.clones, Arc::strong_count(&arc)), (true, 1, 1), "&Arc");
        // A borrowed `Cow` is cloned, an owned one moves.
        let kept = long('w');
        let (got, c) = counting(|| url_keep(Cow::Borrowed(&kept)));
        assert_eq!((got == kept, c.clones), (true, 1), "Cow::Borrowed");
        let owned = long('o');
        let p = owned.0.as_ptr();
        let (got, c) = counting(|| url_keep(Cow::<Url>::Owned(owned)));
        assert_eq!((got.0.as_ptr(), c.clones), (p, 0), "Cow::Owned");
    });
}

//! Calls into each block of the crate, written with `lean::` only: that they build is most of
//! the test, and each call checks that the code runs and gives Lean's result.

use inlean_facade::{collections, file, imported, objects, scalars, tables, unicode, Pt, Url};
use std::collections::HashMap;

#[test]
fn scalars() {
    assert_eq!(scalars::midpoint(4_000_000_000, 4_000_000_002), 4_000_000_001);
    assert_eq!(scalars::clamp_add(200, 100), 255);
    assert_eq!(scalars::clamp_add(20, 10), 30);
}

#[test]
fn objects() {
    use objects::{Job, Priority, Shape};

    assert_eq!(objects::greet("Lean"), "hello, Lean");

    let job = |title: &str, priority, minutes: u64| Job { title: title.into(), priority, minutes: lean::Nat::from(minutes) };
    let jobs = vec![job("backup", Priority::High, 90), job("lint", Priority::Low, 5), job("deploy", Priority::High, 30)];
    assert_eq!(objects::urgent(&jobs), ["backup", "deploy"]);
    assert_eq!(objects::total_minutes(&jobs), lean::Nat::from(125u8));
    let longer = objects::lengthen(jobs[1].clone(), lean::Nat::from(10u8));
    assert_eq!((longer.title.as_str(), longer.minutes), ("lint", lean::Nat::from(15u8)));

    assert_eq!(objects::area(Shape::Dot), lean::Nat::default());
    let sq = objects::square(lean::Nat::from(7u8));
    assert!(matches!(&sq, Shape::Rect { w, h } if *w == lean::Nat::from(7u8) && *h == lean::Nat::from(7u8)), "{sq:?}");
    assert_eq!(objects::area(sq), lean::Nat::from(49u8));

    let big: lean::Nat = "340282366920938463463374607431768211456".parse().unwrap();
    assert_eq!(objects::nat_pow(lean::Nat::from(2u8), lean::Nat::from(128u8)), big);
    let diff = objects::int_diff(lean::Int::from(3i128), lean::Int::from(10i128));
    assert_eq!(diff, lean::Int::from(-7i128));
    assert_eq!(diff.to_string(), "-7");

    let words = vec!["a".to_owned(), "abc".to_owned(), "abcd".to_owned()];
    assert_eq!(objects::first_long(&words, lean::Nat::from(3u8)).as_deref(), Some("abc"));
    assert_eq!(objects::first_long(&words, lean::Nat::from(9u8)), None);

    assert_eq!(objects::parse_digits("1234"), Ok(lean::Nat::from(1234u16)));
    assert_eq!(objects::parse_digits(""), Err("empty".to_owned()));
    assert_eq!(objects::parse_digits("12x"), Err("not a number: 12x".to_owned()));
}

#[test]
fn raw_string_with_unicode() {
    assert_eq!(unicode::doubled(&[1, 2, 4_000_000_000]), [2u64, 4, 8_000_000_000].map(lean::Nat::from));
    assert_eq!(unicode::cafe(lean::Nat::from(2u8)), "café × 2 → ☕");
}

#[test]
fn lean_file() {
    assert_eq!(file::file_words("a  quick   fox jumps"), ["jumps", "quick", "fox", "a"]);
    assert_eq!(file::file_total(&[u32::MAX, u32::MAX]), 2 * u32::MAX as u64);
    assert_eq!(file::file_total(&[]), 0);
}

#[test]
fn unqualified_macro() {
    assert_eq!(imported::succ_nat(lean::Nat::from(u64::MAX)), lean::Nat::from(u64::MAX as u128 + 1));
    assert_eq!(imported::pair_sum((2, 3)), 5);
}

#[test]
fn rust_collections() {
    let stock = HashMap::from([("tea".to_owned(), 3), ("milk".to_owned(), 0)]);
    assert_eq!(collections::stock_value(&stock, 400), 1200);
    assert_eq!(collections::in_stock(stock), HashMap::from([("tea".to_owned(), 3)]));
    assert_eq!(collections::evens(vec![1, 2, 3, 4]), vec![1, 2]);
}

#[test]
fn cargo_toml_tables() {
    let a = Url("https://a.example/path".into());
    assert_eq!(tables::host(a.clone()), "a.example");
    let b = Url("https://b.example".into());
    assert_eq!(tables::pick(a.clone(), b.clone(), false), b);
    assert_eq!(tables::pick(a.clone(), b, true), a);
    assert_eq!(tables::mid(Pt(2, 10), Pt(4, 20)), Pt(3, 15));
}

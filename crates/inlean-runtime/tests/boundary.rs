//! `ToLean` and `FromLean`: every supported Rust type survives the trip into a Lean object
//! and back, and the trip leaves no object behind.

use inlean_runtime::{live_objects, FromLean, Nat, ToLean};
use std::fmt::Debug;

fn round_trip<T: ToLean + FromLean + PartialEq + Debug>(value: T) {
    let start = live_objects();
    let object = value.to_lean();
    let back = unsafe { T::from_lean(object) };
    assert_eq!(back, value);
    drop(back);
    assert_eq!(live_objects(), start, "leak in the round trip of {value:?}");
}

#[test]
fn scalars() {
    for v in [0u8, 1, u8::MAX] {
        round_trip(v);
    }
    for v in [0u16, u16::MAX] {
        round_trip(v);
    }
    for v in [0u32, 1, u32::MAX] {
        round_trip(v);
    }
    for v in [0u64, 1 << 63, u64::MAX] {
        round_trip(v);
    }
    for v in [0usize, usize::MAX] {
        round_trip(v);
    }
    for v in [i8::MIN, -1, 0, i8::MAX] {
        round_trip(v);
    }
    for v in [i16::MIN, -1, i16::MAX] {
        round_trip(v);
    }
    for v in [i32::MIN, -1, i32::MAX] {
        round_trip(v);
    }
    for v in [i64::MIN, -1, i64::MAX] {
        round_trip(v);
    }
    for v in [isize::MIN, -1, isize::MAX] {
        round_trip(v);
    }
    round_trip(true);
    round_trip(false);
    for c in ['\0', 'a', 'é', '日', '🦀', '\u{10ffff}'] {
        round_trip(c);
    }
    for f in [0.0f64, -0.0, 1.5, f64::MAX, f64::INFINITY, f64::MIN_POSITIVE] {
        round_trip(f);
    }
    for f in [0.0f32, -2.5, f32::MAX] {
        round_trip(f);
    }
    round_trip(());
}

#[test]
fn nat_and_string() {
    for text in ["0", "9223372036854775807", "9223372036854775808", "340282366920938463463374607431768211456"] {
        round_trip(text.parse::<Nat>().unwrap());
    }
    for s in ["", "a", "héllo wörld", "日本語", "🦀🦀", "a\u{0}b", "line\nbreak"] {
        round_trip(s.to_owned());
    }
    // `&str` converts to the same object as `String`.
    let start = live_objects();
    let from_str = "héllo".to_lean();
    assert_eq!(unsafe { String::from_lean(from_str) }, "héllo");
    assert_eq!(live_objects(), start);
}

#[test]
fn arrays_options_and_pairs() {
    round_trip(Vec::<u32>::new());
    round_trip(vec![1u32, 2, 3]);
    round_trip(vec![u64::MAX, 0]);
    round_trip(vec!["a".to_owned(), String::new(), "🦀".to_owned()]);
    round_trip(vec![vec![1u8], vec![], vec![2, 3]]);
    round_trip(vec!["1".parse::<Nat>().unwrap(), "99999999999999999999999".parse().unwrap()]);
    round_trip(None::<u32>);
    round_trip(Some(7u32));
    round_trip(Some("x".to_owned()));
    round_trip(Some(Some(0u8)));
    round_trip(Some(None::<u8>));
    round_trip((1u8, "two".to_owned()));
    round_trip(("99999999999999999999999".parse::<Nat>().unwrap(), vec![(true, 'x')]));
    round_trip(Some(("1".parse::<Nat>().unwrap(), "s".to_owned())));
    round_trip(vec![Some((1i64, -1i32)), None]);
    round_trip(((1u8, 2u16), (3u32, (4u64, 5usize))));
    // A slice converts to the same object as a `Vec`.
    let start = live_objects();
    let slice: &[u16] = &[1, 2, 3];
    assert_eq!(unsafe { Vec::<u16>::from_lean(slice.to_lean()) }, vec![1, 2, 3]);
    assert_eq!(live_objects(), start);
}

/// A value read back while the Lean object is still shared elsewhere.
#[test]
fn from_lean_of_shared_objects() {
    let start = live_objects();
    let object = vec!["shared".to_owned(), "twice".to_owned()].to_lean();
    unsafe { inlean_runtime::inc(object) };
    let first = unsafe { Vec::<String>::from_lean(object) };
    let second = unsafe { Vec::<String>::from_lean(object) };
    assert_eq!(first, second);
    assert_eq!(live_objects(), start);
}

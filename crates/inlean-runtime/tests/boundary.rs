//! The codecs of Lean's library types: every supported Rust type survives the trip into a
//! Lean value and back, by value and by reference, and the trip leaves no object behind.

use inlean_runtime::codec::{self, Array, Option as LOption, Prod};
use inlean_runtime::{live_objects, Codec, Nat, Pass};
use std::fmt::Debug;

/// The value through `to_lean` and through `into_lean`, each followed by `from_lean`.
fn round_trip<C: Codec>(value: C::Rust)
where
    C::Rust: PartialEq + Debug + Clone,
{
    let start = live_objects();
    let back = C::from_lean(C::to_lean(&value));
    assert_eq!(back, value);
    drop(back);
    let back = C::from_lean(C::into_lean(value.clone()));
    assert_eq!(back, value);
    drop(back);
    assert_eq!(live_objects(), start, "leak in the round trip of {value:?}");
}

#[test]
fn scalars() {
    for v in [0u8, 1, u8::MAX] {
        round_trip::<codec::UInt8>(v);
    }
    for v in [0u16, u16::MAX] {
        round_trip::<codec::UInt16>(v);
    }
    for v in [0u32, 1, u32::MAX] {
        round_trip::<codec::UInt32>(v);
    }
    for v in [0u64, 1 << 63, u64::MAX] {
        round_trip::<codec::UInt64>(v);
    }
    for v in [0usize, usize::MAX] {
        round_trip::<codec::USize>(v);
    }
    for v in [i8::MIN, -1, 0, i8::MAX] {
        round_trip::<codec::Int8>(v);
    }
    for v in [i16::MIN, -1, i16::MAX] {
        round_trip::<codec::Int16>(v);
    }
    for v in [i32::MIN, -1, i32::MAX] {
        round_trip::<codec::Int32>(v);
    }
    for v in [i64::MIN, -1, i64::MAX] {
        round_trip::<codec::Int64>(v);
    }
    for v in [isize::MIN, -1, isize::MAX] {
        round_trip::<codec::ISize>(v);
    }
    round_trip::<codec::Bool>(true);
    round_trip::<codec::Bool>(false);
    for c in ['\0', 'a', 'é', '日', '🦀', '\u{10ffff}'] {
        round_trip::<codec::Char>(c);
    }
    for f in [0.0f64, -0.0, 1.5, f64::MAX, f64::INFINITY, f64::MIN_POSITIVE] {
        round_trip::<codec::Float>(f);
    }
    for f in [0.0f32, -2.5, f32::MAX] {
        round_trip::<codec::Float32>(f);
    }
    round_trip::<codec::Unit>(());
}

#[test]
fn nat_and_string() {
    for text in ["0", "9223372036854775807", "9223372036854775808", "340282366920938463463374607431768211456"] {
        round_trip::<codec::Nat>(text.parse::<Nat>().unwrap());
    }
    for s in ["", "a", "héllo wörld", "日本語", "🦀🦀", "a\u{0}b", "line\nbreak"] {
        round_trip::<codec::String>(s.to_owned());
    }
    // `&str` passes as the same Lean value as `String`.
    let start = live_objects();
    let from_str = <&str as Pass<String>>::pass::<codec::String>("héllo");
    assert_eq!(codec::String::from_lean(from_str), "héllo");
    assert_eq!(live_objects(), start);
}

#[test]
fn arrays_options_and_pairs() {
    use codec::{Bool, Char, Int32, Int64, List, String as LString, UInt16, UInt32, UInt64, UInt8, USize};
    round_trip::<Array<UInt32>>(Vec::new());
    round_trip::<Array<UInt32>>(vec![1, 2, 3]);
    round_trip::<Array<UInt64>>(vec![u64::MAX, 0]);
    round_trip::<Array<LString>>(vec!["a".to_owned(), String::new(), "🦀".to_owned()]);
    round_trip::<Array<Array<UInt8>>>(vec![vec![1], vec![], vec![2, 3]]);
    round_trip::<Array<codec::Nat>>(vec!["1".parse().unwrap(), "99999999999999999999999".parse().unwrap()]);
    round_trip::<List<LString>>(vec!["x".to_owned(), "y".to_owned()]);
    round_trip::<List<UInt8>>(Vec::new());
    round_trip::<LOption<UInt32>>(None);
    round_trip::<LOption<UInt32>>(Some(7));
    round_trip::<LOption<LString>>(Some("x".to_owned()));
    round_trip::<LOption<LOption<UInt8>>>(Some(Some(0)));
    round_trip::<LOption<LOption<UInt8>>>(Some(None));
    round_trip::<Prod<UInt8, LString>>((1, "two".to_owned()));
    round_trip::<Prod<codec::Nat, Array<Prod<Bool, Char>>>>(("99999999999999999999999".parse().unwrap(), vec![(true, 'x')]));
    round_trip::<LOption<Prod<codec::Nat, LString>>>(Some(("1".parse().unwrap(), "s".to_owned())));
    round_trip::<Array<LOption<Prod<Int64, Int32>>>>(vec![Some((1, -1)), None]);
    round_trip::<Prod<Prod<UInt8, UInt16>, Prod<UInt32, Prod<UInt64, USize>>>>(((1, 2), (3, (4, 5))));
    // A slice passes as the same Lean value as a `Vec`.
    let start = live_objects();
    let slice: &[u16] = &[1, 2, 3];
    assert_eq!(Array::<UInt16>::from_lean(slice.pass::<Array<UInt16>>()), vec![1, 2, 3]);
    assert_eq!(live_objects(), start);
}

/// A value read back while the Lean value is still shared elsewhere: it is copied, and the
/// other reference still sees the whole value.
#[test]
fn from_lean_of_shared_objects() {
    type C = Array<codec::String>;
    let start = live_objects();
    let value = C::into_lean(vec!["shared".to_owned(), "twice".to_owned()]);
    let other = unsafe { inlean_runtime::Value::<C>::share(value.as_raw()) };
    let first = C::from_lean(value);
    let second = C::from_lean(other);
    assert_eq!(first, second);
    assert_eq!(first, ["shared", "twice"]);
    assert_eq!(live_objects(), start);
}

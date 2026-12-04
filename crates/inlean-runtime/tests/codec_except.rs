//! The `Except` codec: `Except ε α` as `Result<T, E>`, nested, with `Unit` values.

use inlean_runtime::codec::{self, Plain};
use inlean_runtime::{dec, live_objects, obj_tag, Codec, Int, Nat};

fn roundtrip<C: Codec>(value: &C::Rust) -> C::Rust {
    unsafe { C::from_lean(C::to_lean(value)) }
}

#[test]
fn except_round_trips_without_leaks() {
    let start = live_objects();
    type E = codec::Except<Plain<String>, Plain<Nat>>;
    for v in [Ok(Nat::from(u128::MAX)), Ok(Nat::from(0u8)), Err("bad é".to_owned()), Err(String::new())] {
        assert_eq!(roundtrip::<E>(&v), v);
    }
    type U = codec::Except<Plain<Nat>, Plain<()>>;
    for v in [Ok(()), Err(Nat::from(7u8))] {
        assert_eq!(roundtrip::<U>(&v), v);
    }
    type Nested = codec::List<codec::Except<Plain<Int>, codec::Array<codec::Option<Plain<u64>>>>>;
    let v = vec![Ok(vec![Some(1), None]), Err(Int::from(-5i8)), Ok(vec![])];
    assert_eq!(roundtrip::<Nested>(&v), v);
    type Inner = codec::Except<Plain<String>, codec::Except<Plain<u8>, codec::Pair<Plain<bool>, Plain<f64>>>>;
    for v in [Ok(Ok((true, 1.5))), Ok(Err(3)), Err("x".to_owned())] {
        assert_eq!(roundtrip::<Inner>(&v), v);
    }
    assert_eq!(live_objects(), start);
}

/// `Except.error` is constructor 0 and `Except.ok` constructor 1.
#[test]
fn except_layout() {
    type E = codec::Except<Plain<u8>, Plain<u8>>;
    let ok = <E as Codec>::to_lean(&Ok(1));
    let err = <E as Codec>::to_lean(&Err(2));
    unsafe {
        assert_eq!(obj_tag(ok), 1);
        assert_eq!(obj_tag(err), 0);
        dec(ok);
        dec(err);
    }
}

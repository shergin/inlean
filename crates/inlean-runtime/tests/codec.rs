//! The pieces of `codec.rs`: the representations, `Value`, `Fields`, and the rule by which a
//! container's `from_lean` takes a string out of a value nothing else refers to and copies it
//! otherwise, leaving the other holder's value intact.

use inlean_runtime::codec::{self, Array, Except, Fields, List, Option as LOption, Prod};
use inlean_runtime::string::text;
use inlean_runtime::{alloc_ctor, box_, ctor_get, ctor_set, dec, inc, is_exclusive, is_scalar, live_objects, Codec, Obj, Repr, Value};

/// Runs `f` and checks that it leaves the number of live objects unchanged.
fn balanced<T>(f: impl FnOnce() -> T) -> T {
    let start = live_objects();
    let out = f();
    assert_eq!(live_objects(), start, "objects leaked");
    out
}

/// A scalar through `into_object`, then `share` (the object stays) and `take` (it is given
/// up), with the number of live objects checked at each step.
fn scalar_round_trip<R: Repr + PartialEq + std::fmt::Debug>(value: R, allocates: bool) {
    let start = live_objects();
    let object = value.into_object();
    if cfg!(debug_assertions) {
        assert_eq!(live_objects() - start, allocates as isize, "{value:?}");
    }
    assert_eq!(is_scalar(object), !allocates, "{value:?}");
    let shared = unsafe { R::share(object) };
    assert_eq!(shared, value);
    if cfg!(debug_assertions) {
        assert_eq!(live_objects() - start, allocates as isize, "share gave the object up");
    }
    let taken = unsafe { R::take(object) };
    assert_eq!(taken, value);
    assert_eq!(live_objects(), start, "take kept the object");
    // A scalar holds no reference, so releasing it does nothing.
    unsafe { value.release() };
    assert_eq!(live_objects(), start);
}

#[test]
fn every_scalar_representation_boxes_and_unboxes() {
    for v in [0u8, 1, u8::MAX] {
        scalar_round_trip(v, false);
    }
    for v in [0u16, 300, u16::MAX] {
        scalar_round_trip(v, false);
    }
    // A `u32` fits in the pointer bits of a 64-bit target, as in Lean's C runtime.
    let wide = usize::BITS == 64;
    for v in [0u32, 1, u32::MAX] {
        scalar_round_trip(v, !wide);
    }
    for v in [0u64, 1 << 63, u64::MAX] {
        scalar_round_trip(v, true);
    }
    for v in [0usize, usize::MAX] {
        scalar_round_trip(v, true);
    }
    for v in [0.0f64, -1.5, f64::INFINITY, f64::MIN_POSITIVE] {
        scalar_round_trip(v, true);
    }
    for v in [0.0f32, -2.5, f32::MAX] {
        scalar_round_trip(v, true);
    }
    // NaN compares unequal, so its bits are checked instead.
    let nan = f64::from_bits(0x7ff8_0000_0000_1234);
    let object = nan.into_object();
    assert_eq!(unsafe { f64::take(object) }.to_bits(), nan.to_bits());
}

#[test]
fn an_object_representation_counts_its_references() {
    balanced(|| unsafe {
        let object = codec::String::into_lean("s".to_owned()).into_raw();
        assert_eq!(object.into_object(), object, "an object is its own boxed form");
        let shared = Obj::share(object);
        assert_eq!(shared, object);
        assert!(!is_exclusive(object), "share takes a reference");
        Obj::take(object).release();
        assert!(is_exclusive(object));
        Obj::take(object).release();
    });
}

#[test]
fn a_value_releases_its_reference_when_dropped() {
    let start = live_objects();
    let value = codec::String::into_lean("dropped".to_owned());
    if cfg!(debug_assertions) {
        assert_eq!(live_objects(), start + 1);
    }
    drop(value);
    assert_eq!(live_objects(), start);

    // `into_raw` hands the reference over, and `as_raw` keeps it.
    let value = codec::Array::<codec::UInt64>::into_lean(vec![1, 2, 3]);
    let raw = value.as_raw();
    let other = unsafe { Value::<codec::Array<codec::UInt64>>::share(raw) };
    assert!(!unsafe { is_exclusive(raw) });
    drop(other);
    assert!(unsafe { is_exclusive(raw) });
    let raw = value.into_raw();
    if cfg!(debug_assertions) {
        assert!(live_objects() > start);
    }
    unsafe { dec(raw) };
    assert_eq!(live_objects(), start);

    // The same value under another codec of the same Lean type keeps its one reference.
    let value = codec::ByteArray::into_lean(vec![1, 2]);
    let same: Value<codec::Boxed<codec::ByteArray>> = unsafe { value.cast() };
    assert_eq!(*codec::Boxed::<codec::ByteArray>::from_lean(same), vec![1, 2]);
    assert_eq!(live_objects(), start);

    // A scalar value is the scalar itself.
    let value = Value::<codec::Int32>::from_scalar(u32::MAX);
    assert_eq!(codec::Int32::from_lean(value), -1);
    assert_eq!(live_objects(), start);
}

/// A constructor object with `fields`, whose references it takes over.
fn ctor(tag: u32, fields: Vec<Obj>) -> Obj {
    unsafe {
        let object = alloc_ctor(tag, fields.len() as u32, 0, 0);
        for (i, field) in fields.into_iter().enumerate() {
            ctor_set(object, i as u32, field);
        }
        object
    }
}

fn string(s: &str) -> Obj {
    codec::String::into_lean(s.to_owned()).into_raw()
}

#[test]
fn fields_of_an_exclusive_object_are_taken() {
    balanced(|| unsafe {
        let (a, b) = (string("a"), string("b"));
        let object = ctor(0, vec![a, b]);
        let fields = Fields::of(object);
        let first = fields.object::<codec::String>(0);
        let second = fields.object::<codec::String>(1);
        // Taken: the references are the object's, so each field is still exclusive.
        assert_eq!((first.as_raw(), second.as_raw()), (a, b));
        fields.done();
        assert!(is_exclusive(a) && is_exclusive(b));
        assert_eq!(codec::String::from_lean(first), "a");
        assert_eq!(codec::String::from_lean(second), "b");
    });
}

#[test]
fn fields_of_a_shared_object_are_shared() {
    balanced(|| unsafe {
        let (a, b) = (string("a"), string("b"));
        let object = ctor(0, vec![a, b]);
        inc(object);
        let fields = Fields::of(object);
        let first = fields.object::<codec::String>(0);
        let second = fields.object::<codec::String>(1);
        fields.done();
        // The object is still there, with its own references to the fields.
        assert!(is_exclusive(object));
        assert_eq!(ctor_get(object, 0), a);
        assert!(!is_exclusive(a) && !is_exclusive(b));
        assert_eq!(codec::String::from_lean(first), "a");
        assert_eq!(codec::String::from_lean(second), "b");
        assert_eq!(text(ctor_get(object, 0)), "a");
        assert_eq!(text(ctor_get(object, 1)), "b");
        dec(object);
    });
}

/// The text of a string object, and the address of its buffer.
fn buffer(s: &str) -> (String, *const u8) {
    let owned = s.repeat(10);
    let at = owned.as_ptr();
    (owned, at)
}

/// For a container `C`: `make` puts a Lean string into a new container value, and `read`
/// takes that string back out of the container's Rust value.
///
/// 1. With nothing else referring to either, the string comes out in its own buffer.
/// 2. With another reference to the container, the string is copied, and the other holder
///    then finds the whole value and takes the buffer.
/// 3. With another reference to the string, it is copied and that holder's string is intact.
fn moves_when_exclusive<C: Codec<Repr = Obj>>(what: &str, make: impl Fn(Value<codec::String>) -> Value<C>, read: impl Fn(C::Rust) -> String) {
    balanced(|| {
        let (s, at) = buffer("exclusive ");
        let out = read(C::from_lean(make(codec::String::into_lean(s))));
        assert_eq!(out, "exclusive ".repeat(10), "{what}");
        assert_eq!(out.as_ptr(), at, "{what}: copied although nothing else referred to it");

        let (s, at) = buffer("container ");
        let value = make(codec::String::into_lean(s));
        let other = unsafe { Value::<C>::share(value.as_raw()) };
        let copy = read(C::from_lean(value));
        assert_eq!(copy, "container ".repeat(10), "{what}");
        assert_ne!(copy.as_ptr(), at, "{what}: taken from a container that is still referred to");
        let original = read(C::from_lean(other));
        assert_eq!(original, copy, "{what}: the other holder's value changed");
        assert_eq!(original.as_ptr(), at, "{what}: the last holder copied");

        let (s, at) = buffer("element ");
        let string = codec::String::into_lean(s);
        let keep = unsafe { Value::<codec::String>::share(string.as_raw()) };
        let copy = read(C::from_lean(make(string)));
        assert_eq!(copy, "element ".repeat(10), "{what}");
        assert_ne!(copy.as_ptr(), at, "{what}: took a string that is still referred to");
        let kept = codec::String::from_lean(keep);
        assert_eq!(kept, copy, "{what}: the other holder's string changed");
        assert_eq!(kept.as_ptr(), at, "{what}");
    });
}

#[test]
fn containers_move_a_string_out_only_when_nothing_else_refers_to_it() {
    moves_when_exclusive::<Array<codec::String>>(
        "Array",
        |s| Array::from_values([string("before"), s.into_raw(), string("after")].into_iter().map(|o| unsafe { Value::from_raw(o) })),
        |v| v.into_iter().nth(1).unwrap(),
    );
    moves_when_exclusive::<List<codec::String>>(
        "List",
        |s| unsafe { Value::from_raw(ctor(1, vec![string("head"), ctor(1, vec![s.into_raw(), box_(0)])])) },
        |v| v.into_iter().nth(1).unwrap(),
    );
    moves_when_exclusive::<LOption<codec::String>>(
        "Option",
        |s| unsafe { Value::from_raw(ctor(1, vec![s.into_raw()])) },
        |v| v.unwrap(),
    );
    moves_when_exclusive::<Prod<codec::UInt64, codec::String>>(
        "Prod",
        |s| unsafe { Value::from_raw(ctor(0, vec![7u64.into_object(), s.into_raw()])) },
        |(n, s)| {
            assert_eq!(n, 7);
            s
        },
    );
    moves_when_exclusive::<Except<codec::String, codec::Nat>>(
        "Except.error",
        |s| unsafe { Value::from_raw(ctor(0, vec![s.into_raw()])) },
        |r| r.unwrap_err(),
    );
    moves_when_exclusive::<Except<codec::Nat, codec::String>>(
        "Except.ok",
        |s| unsafe { Value::from_raw(ctor(1, vec![s.into_raw()])) },
        |r| r.unwrap(),
    );
    // Nested: a string inside an option inside an array inside a pair.
    moves_when_exclusive::<Prod<Array<LOption<codec::String>>, codec::Bool>>(
        "nested",
        |s| unsafe {
            let some = ctor(1, vec![s.into_raw()]);
            let array = Array::<LOption<codec::String>>::from_values(std::iter::once(Value::from_raw(some)));
            Value::from_raw(ctor(0, vec![array.into_raw(), 1u8.into_object()]))
        },
        |(xs, flag)| {
            assert!(flag);
            xs.into_iter().next().unwrap().unwrap()
        },
    );
}

/// `into_lean` builds the Lean value around the Rust buffers, and `to_lean` copies them.
#[test]
fn into_lean_moves_and_to_lean_copies() {
    balanced(|| {
        let xs = vec!["one".repeat(5), "two".repeat(5)];
        let at: Vec<*const u8> = xs.iter().map(|s| s.as_ptr()).collect();
        let copy = Array::<codec::String>::to_lean(&xs);
        let moved = Array::<codec::String>::into_lean(xs);
        let back = Array::<codec::String>::from_lean(moved);
        assert_eq!(back.iter().map(|s| s.as_ptr()).collect::<Vec<_>>(), at);
        let copied = Array::<codec::String>::from_lean(copy);
        assert_eq!(copied, back);
        assert!(copied.iter().zip(&at).all(|(s, a)| s.as_ptr() != *a));

        let pair = ("p".repeat(20), vec![1u8; 40]);
        let at = (pair.0.as_ptr(), pair.1.as_ptr());
        let back = Prod::<codec::String, codec::ByteArray>::from_lean(Prod::<codec::String, codec::ByteArray>::into_lean(pair));
        assert_eq!((back.0.as_ptr(), back.1.as_ptr()), at);
        let back = List::<codec::String>::from_lean(List::<codec::String>::into_lean(vec![back.0]));
        assert_eq!(back[0].as_ptr(), at.0);
    });
}

/// Makes a value of `C` from a scalar and reads it.
fn from_scalar<C: Codec>(repr: C::Repr) -> C::Rust
where
    C::Repr: codec::Scalar,
{
    assert!(const { C::ANY_SCALAR });
    C::from_lean(Value::from_scalar(repr))
}

/// Every codec of this crate whose values are scalars takes any scalar, and one that converts
/// through another does so where the other does.
#[test]
fn from_scalar_for_every_scalar_codec() {
    struct Negated;
    impl codec::Primitive for Negated {
        type Lean = i32;
        type Rust = i32;
        fn to_lean(value: &i32) -> i32 {
            value.wrapping_neg()
        }
        fn from_lean(value: i32) -> i32 {
            value.wrapping_neg()
        }
    }
    assert_eq!(from_scalar::<codec::UInt8>(200), 200);
    assert_eq!(from_scalar::<codec::UInt16>(60_000), 60_000);
    assert_eq!(from_scalar::<codec::UInt32>(u32::MAX), u32::MAX);
    assert_eq!(from_scalar::<codec::UInt64>(u64::MAX), u64::MAX);
    assert_eq!(from_scalar::<codec::USize>(7), 7);
    assert_eq!(from_scalar::<codec::Int8>(200), -56);
    assert_eq!(from_scalar::<codec::Int16>(u16::MAX), -1);
    assert_eq!(from_scalar::<codec::Int32>(u32::MAX), -1);
    assert_eq!(from_scalar::<codec::Int64>(u64::MAX), -1);
    assert_eq!(from_scalar::<codec::ISize>(usize::MAX), -1);
    assert!(from_scalar::<codec::Bool>(1));
    assert_eq!(from_scalar::<codec::Char>('é' as u32), 'é');
    assert_eq!(from_scalar::<codec::Float>(-2.5), -2.5);
    assert_eq!(from_scalar::<codec::Float32>(0.5), 0.5);
    assert_eq!(*from_scalar::<codec::Boxed<codec::UInt32>>(9), 9);
    assert_eq!(from_scalar::<codec::Via<codec::Int32, Negated>>(3), -3);
}

/// A codec of an even number, as generated code has it for a structure that carries a proof.
struct Even;

impl Codec for Even {
    type Rust = u32;
    type Repr = u32;
    const ANY_SCALAR: bool = false;

    fn into_lean(value: u32) -> Value<Self> {
        unsafe { Value::from_raw(value) }
    }

    fn to_lean(value: &u32) -> Value<Self> {
        Self::into_lean(*value)
    }

    fn from_lean(value: Value<Self>) -> u32 {
        value.into_raw()
    }
}

/// The constant goes through the codecs that have the representation of another, and the
/// conversions need no more than it. `from_scalar` for one of these does not compile, which
/// `tests/e2e/tests/sealing.rs` checks.
#[test]
fn a_codec_that_does_not_take_every_scalar() {
    struct Same;
    impl codec::Primitive for Same {
        type Lean = u32;
        type Rust = u32;
        fn to_lean(value: &u32) -> u32 {
            *value
        }
        fn from_lean(value: u32) -> u32 {
            value
        }
    }
    type Through = codec::Via<Even, Same>;
    const { assert!(!codec::Boxed::<Even>::ANY_SCALAR && !Through::ANY_SCALAR && !codec::Boxed::<Through>::ANY_SCALAR) };
    balanced(|| {
        assert_eq!(*codec::Boxed::<Even>::from_lean(codec::Boxed::<Even>::into_lean(Box::new(4))), 4);
        assert_eq!(Through::from_lean(Through::to_lean(&6)), 6);
        assert_eq!(Array::<Even>::from_lean(Array::<Even>::into_lean(vec![2, 8])), [2, 8]);
    });
}

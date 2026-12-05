//! `ByteArray` and `FloatArray` in the runtime, and the codecs for `List`, `ByteArray`,
//! `FloatArray` and `Boxed`, with live-object checks.

use inlean_runtime::codec;
use inlean_runtime::sarray::*;
use inlean_runtime::{box_, dec, inc, live_objects, unbox, Codec, Int, Nat, Obj};

fn balanced(f: impl FnOnce()) {
    let start = live_objects();
    f();
    assert_eq!(live_objects(), start, "objects leaked");
}

fn bytes_of(a: Obj) -> Vec<u8> {
    unsafe { bytes(a).to_vec() }
}

#[test]
fn byte_array_in_place_and_copy_on_shared() {
    balanced(|| unsafe {
        let a = byte_array_from_vec(vec![1, 2, 3]);
        let b = byte_array_push(a, 4);
        assert_eq!(b, a, "unshared: in place");
        let b = byte_array_set(b, box_(0), 9);
        assert_eq!(b, a);
        inc(b);
        let c = byte_array_push(b, 5);
        assert_ne!(c, b, "shared: copied");
        assert_eq!(bytes_of(b), [9, 2, 3, 4]);
        assert_eq!(bytes_of(c), [9, 2, 3, 4, 5]);
        inc(c);
        let d = byte_array_set(c, box_(4), 0);
        assert_ne!(d, c);
        assert_eq!(bytes_of(c), [9, 2, 3, 4, 5]);
        assert_eq!(bytes_of(d), [9, 2, 3, 4, 0]);
        assert_eq!(unbox(byte_array_size(d)), 5);
        assert_eq!(sarray_size(d), 5);
        assert_eq!(byte_array_get(d, box_(0)), 9);
        assert_eq!(byte_array_uget(d, 1), 2);
        dec(b);
        dec(c);
        dec(d);
    });
}

#[test]
fn byte_array_bounds_panic() {
    // The index is checked before the array is touched, so after the panic the array is
    // as it was and the test still holds it, even where `byte_array_set` was to consume
    // it. The test releases it and the index, which keeps the test free of leaks under Miri.
    balanced(|| {
        for case in 0..3 {
            let a = byte_array_from_vec(vec![1]);
            let far = Nat::from(u128::MAX).into_raw();
            // The array is looked at after the panic, which is what the assertion is for.
            let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| unsafe {
                match case {
                    0 => {
                        byte_array_get(a, box_(1));
                    }
                    1 => {
                        byte_array_set(a, box_(7), 0);
                    }
                    _ => {
                        byte_array_get(a, far);
                    }
                }
            }));
            assert!(r.is_err(), "case {case}");
            unsafe {
                assert_eq!(bytes_of(a), [1], "case {case}");
                dec(a);
                dec(far);
            }
        }
    });
}

#[test]
fn byte_array_conversions_and_comparisons() {
    balanced(|| unsafe {
        let a = byte_array_from_vec(vec![1, 2, 3]);
        inc(a);
        let arr = byte_array_data(a);
        let back = byte_array_mk(arr);
        assert_eq!(bytes_of(back), [1, 2, 3]);
        assert_eq!(sarray_dec_eq(a, back), 1);
        let bigger = byte_array_from_vec(vec![1, 2, 4]);
        assert_eq!(byte_array_dec_lt(a, bigger), 1);
        assert_eq!(byte_array_compare(a, bigger), 0);
        assert_eq!(byte_array_compare(bigger, a), 2);
        assert_eq!(byte_array_compare(a, back), 1);
        let empty = mk_empty_byte_array(box_(100));
        assert_eq!(sarray_size(empty), 0);
        assert_eq!(byte_array_into_vec(empty), Vec::<u8>::new());
        for o in [a, back, bigger] {
            dec(o);
        }
    });
}

#[test]
fn byte_array_into_vec_moves_when_unshared() {
    balanced(|| unsafe {
        let v = vec![5u8; 1000];
        let address = v.as_ptr();
        let a = byte_array_from_vec(v);
        let back = byte_array_into_vec(a);
        assert_eq!(back.as_ptr(), address);
        let a = byte_array_from_vec(back);
        inc(a);
        let copy = byte_array_into_vec(a);
        assert_ne!(copy.as_ptr(), address);
        assert_eq!(bytes_of(a), copy);
        dec(a);
    });
}

#[test]
fn float_array_operations() {
    balanced(|| unsafe {
        let f = float_array_from_vec(vec![1.5, -0.0]);
        let f = float_array_push(f, f64::INFINITY);
        let f = float_array_set(f, box_(0), 2.5);
        assert_eq!(float_array_get(f, box_(2)), f64::INFINITY);
        assert_eq!(float_array_uget(f, 0), 2.5);
        assert_eq!(unbox(float_array_size(f)), 3);
        assert_eq!(sarray_size(f), 3);
        inc(f);
        let g = float_array_push(f, 1.0);
        assert_ne!(f, g);
        let arr = float_array_data(g);
        let back = float_array_mk(arr);
        assert_eq!(float_array_into_vec(back), [2.5, -0.0, f64::INFINITY, 1.0]);
        assert_eq!(float_array_into_vec(f), [2.5, -0.0, f64::INFINITY]);
        let empty = mk_empty_float_array(box_(3));
        assert_eq!(sarray_size(empty), 0);
        dec(empty);
    });
}

/// `lean_sarray_dec_eq` compares the whole buffers bit for bit, whatever the element size.
#[test]
fn sarray_dec_eq_compares_every_byte_of_float_arrays() {
    balanced(|| unsafe {
        let a = float_array_from_vec(vec![1.0, 2.0]);
        let b = float_array_from_vec(vec![1.0, 3.0]);
        let c = float_array_from_vec(vec![1.0, 2.0]);
        assert_eq!(sarray_dec_eq(a, c), 1);
        assert_eq!(sarray_dec_eq(a, b), 0, "[1.0, 2.0] and [1.0, 3.0] differ");
        for o in [a, b, c] {
            dec(o);
        }
    });
}

#[test]
fn copy_slice() {
    // Lean's definition: dest[0, destOff) ++ src[srcOff, srcOff + len) ++ dest[destOff + copied, ..).
    fn lean(src: &[u8], src_off: usize, dest: &[u8], dest_off: usize, len: usize) -> Vec<u8> {
        let from = src_off.min(src.len());
        let slice = &src[from..(from + len.min(src.len() - from))];
        let at = dest_off.min(dest.len());
        let mut out = dest[..at].to_vec();
        out.extend_from_slice(slice);
        let rest = (dest_off + slice.len()).min(dest.len());
        out.extend_from_slice(&dest[rest..]);
        out
    }
    balanced(|| unsafe {
        let src: Vec<u8> = (0..10).collect();
        let dest: Vec<u8> = (100..106).collect();
        for src_off in [0, 1, 9, 10, 15] {
            for dest_off in [0, 3, 6, 9] {
                for len in [0, 1, 4, 20] {
                    let s = byte_array_from_vec(src.clone());
                    let d = byte_array_from_vec(dest.clone());
                    let r = byte_array_copy_slice(s, box_(src_off), d, box_(dest_off), box_(len), 1);
                    assert_eq!(bytes_of(r), lean(&src, src_off, &dest, dest_off, len), "{src_off} {dest_off} {len}");
                    dec(r);
                    dec(s);
                }
            }
        }
    });
}

fn roundtrip<C: Codec>(value: &C::Rust) -> C::Rust {
    C::from_lean(C::to_lean(value))
}

#[test]
fn list_codec() {
    balanced(|| {
        type L = codec::List<codec::Nat>;
        for v in [vec![], vec![Nat::from(1u8)], (0..1000u32).map(Nat::from).collect::<Vec<_>>()] {
            assert_eq!(roundtrip::<L>(&v), v);
        }
        // A Lean `List` is cons cells: `List.nil` is the scalar 0.
        let o = <codec::List<codec::UInt8> as Codec>::to_lean(&vec![]);
        assert_eq!(o.as_raw(), box_(0));
        let o = <codec::List<codec::UInt8> as Codec>::to_lean(&vec![7, 8]);
        unsafe {
            assert_eq!(inlean_runtime::obj_tag(o.as_raw()), 1);
            assert_eq!(unbox(inlean_runtime::ctor_get(o.as_raw(), 0)), 7);
        }
        type Nested = codec::Array<codec::List<codec::Option<codec::Int>>>;
        let v = vec![vec![Some(Int::from(-1i8)), None], vec![]];
        assert_eq!(roundtrip::<Nested>(&v), v);
        type Other = codec::List<codec::Array<codec::UInt8>>;
        let v = vec![vec![1u8, 2], vec![]];
        assert_eq!(roundtrip::<Other>(&v), v);
    });
}

#[test]
fn byte_and_float_array_codecs() {
    balanced(|| {
        for v in [vec![], vec![0u8], vec![255u8; 5000]] {
            assert_eq!(roundtrip::<codec::ByteArray>(&v), v);
            // `Array UInt8` is a different Lean type with the same Rust type.
            assert_eq!(roundtrip::<codec::Array<codec::UInt8>>(&v), v);
        }
        let o = <codec::ByteArray as Codec>::to_lean(&vec![1, 2]);
        let p = <codec::Array<codec::UInt8> as Codec>::to_lean(&vec![1, 2]);
        unsafe {
            assert_ne!(inlean_runtime::ptr_tag(o.as_raw()), inlean_runtime::ptr_tag(p.as_raw()), "a ByteArray is not an Array");
        }
        for v in [vec![], vec![f64::NAN.copysign(-1.0)], vec![1.5; 300]] {
            let back = roundtrip::<codec::FloatArray>(&v);
            assert_eq!(back.iter().map(|x| x.to_bits()).collect::<Vec<_>>(), v.iter().map(|x| x.to_bits()).collect::<Vec<_>>());
        }
    });
}

#[test]
fn boxed_codec() {
    balanced(|| {
        let v = Box::new(Nat::from(u128::MAX));
        assert_eq!(roundtrip::<codec::Boxed<codec::Nat>>(&v), v);
        let v = Some(Box::new(vec!["a".to_owned()]));
        assert_eq!(roundtrip::<codec::Option<codec::Boxed<codec::List<codec::String>>>>(&v), v);
    });
}

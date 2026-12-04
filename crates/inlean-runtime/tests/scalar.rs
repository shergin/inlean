//! The scalar primitives against the C definitions in Lean's `lean.h`.
//!
//! Each expectation is the value the C function returns; comments quote the C rule where
//! it is not obvious.

use inlean_runtime::scalar::{self, resolve};

// ---------------------------------------------------------------------------------------
// Unsigned integers
// ---------------------------------------------------------------------------------------

macro_rules! unsigned_common {
    ($test:ident, $m:ident, $u:ty) => {
        #[test]
        fn $test() {
            use scalar::$m as m;
            const MAX: $u = <$u>::MAX;
            const BITS: $u = <$u>::BITS as $u;

            // Wrapping arithmetic.
            assert_eq!(m::add(MAX, 1), 0);
            assert_eq!(m::add(MAX, MAX), MAX - 1);
            assert_eq!(m::sub(0, 1), MAX);
            assert_eq!(m::sub(5, 7), MAX - 1);
            assert_eq!(m::mul(MAX, MAX), 1);
            assert_eq!(m::mul(1 << (BITS - 1), 2), 0);
            assert_eq!(m::neg(0), 0);
            assert_eq!(m::neg(1), MAX);
            assert_eq!(m::neg(MAX), 1);

            // Division and remainder: x / 0 = 0, x % 0 = x.
            assert_eq!(m::div(7, 2), 3);
            assert_eq!(m::div(7, 0), 0);
            assert_eq!(m::div(MAX, 0), 0);
            assert_eq!(m::div(0, 0), 0);
            assert_eq!(m::div(MAX, MAX), 1);
            assert_eq!(m::r#mod(7, 2), 1);
            assert_eq!(m::r#mod(7, 0), 7);
            assert_eq!(m::r#mod(MAX, 0), MAX);
            assert_eq!(m::r#mod(0, 0), 0);

            // Bitwise.
            assert_eq!(m::land(0b1100, 0b1010), 0b1000);
            assert_eq!(m::lor(0b1100, 0b1010), 0b1110);
            assert_eq!(m::xor(0b1100, 0b1010), 0b0110);
            assert_eq!(m::complement(0), MAX);
            assert_eq!(m::complement(MAX), 0);

            // Shifts take the amount modulo the width.
            assert_eq!(m::shift_left(1, 0), 1);
            assert_eq!(m::shift_left(1, BITS - 1), 1 << (BITS - 1));
            assert_eq!(m::shift_left(1, BITS), 1);
            assert_eq!(m::shift_left(1, BITS + 1), 2);
            assert_eq!(m::shift_left(3, 2 * BITS - 1), 1 << (BITS - 1));
            assert_eq!(m::shift_left(MAX, MAX), 1 << (BITS - 1));
            assert_eq!(m::shift_right(MAX, BITS - 1), 1);
            assert_eq!(m::shift_right(MAX, BITS), MAX);
            assert_eq!(m::shift_right(MAX, BITS + 3), MAX >> 3);
            assert_eq!(m::shift_right(MAX, MAX), 1);

            // log2(0) = 0, otherwise the floor of the binary logarithm.
            assert_eq!(m::log2(0), 0);
            assert_eq!(m::log2(1), 0);
            assert_eq!(m::log2(2), 1);
            assert_eq!(m::log2(3), 1);
            assert_eq!(m::log2(4), 2);
            assert_eq!(m::log2(MAX), BITS - 1);
            assert_eq!(m::log2(1 << (BITS - 1)), BITS - 1);

            // Decisions are 0 or 1.
            assert_eq!(m::dec_eq(3, 3), 1);
            assert_eq!(m::dec_eq(3, 4), 0);
            assert_eq!(m::dec_lt(3, 4), 1);
            assert_eq!(m::dec_lt(4, 4), 0);
            assert_eq!(m::dec_lt(MAX, 0), 0);
            assert_eq!(m::dec_le(4, 4), 1);
            assert_eq!(m::dec_le(5, 4), 0);
            assert_eq!(m::dec_le(0, MAX), 1);

            // Conversions truncate or zero-extend.
            assert_eq!(m::to_uint8(MAX), 0xff);
            assert_eq!(m::to_uint8(0x1234u64 as $u), 0x34);
            assert_eq!(m::to_uint16(MAX), MAX as u16);
            assert_eq!(m::to_uint32(MAX), MAX as u32);
            assert_eq!(m::to_uint64(MAX), MAX as u64);
            assert_eq!(m::to_usize(MAX), MAX as usize);
            assert_eq!(m::to_float(MAX), MAX as f64);
            assert_eq!(m::to_float(0), 0.0);
            assert_eq!(m::to_float32(MAX), MAX as f32);
        }
    };
}

unsigned_common!(uint8_common, uint8, u8);
unsigned_common!(uint16_common, uint16, u16);
unsigned_common!(uint32_common, uint32, u32);
unsigned_common!(uint64_common, uint64, u64);
unsigned_common!(usize_common, usize, usize);

#[test]
fn unsigned_specific_values() {
    assert_eq!(scalar::uint8::add(200, 100), 44);
    assert_eq!(scalar::uint8::mul(16, 17), 16);
    assert_eq!(scalar::uint8::shift_left(0x81, 1), 0x02);
    assert_eq!(scalar::uint8::shift_left(1, 8), 1);
    assert_eq!(scalar::uint8::shift_left(1, 9), 2);
    assert_eq!(scalar::uint8::shift_right(0x80, 15), 1);
    assert_eq!(scalar::uint16::to_uint8(0x1ff), 0xff);
    assert_eq!(scalar::uint32::shift_left(1, 32), 1);
    assert_eq!(scalar::uint32::shift_left(1, 33), 2);
    assert_eq!(scalar::uint32::log2(1000), 9);
    assert_eq!(scalar::uint32::to_uint64(u32::MAX), 0xffff_ffff);
    assert_eq!(scalar::uint32::to_uint16(0xdead_beef), 0xbeef);
    assert_eq!(scalar::uint64::shift_right(u64::MAX, 64), u64::MAX);
    assert_eq!(scalar::uint64::to_uint32(0x1_0000_0001), 1);
    // `(double)` of a 64-bit integer rounds to nearest.
    assert_eq!(scalar::uint64::to_float(u64::MAX), 18446744073709551616.0);
    assert_eq!(scalar::uint64::to_float32((1 << 24) + 1), 16777216.0);
    assert_eq!(scalar::usize::log2(usize::MAX), usize::BITS as usize - 1);
}

// ---------------------------------------------------------------------------------------
// Signed integers: unsigned bits reinterpreted
// ---------------------------------------------------------------------------------------

macro_rules! signed_common {
    ($test:ident, $m:ident, $u:ty, $i:ty) => {
        #[test]
        fn $test() {
            use scalar::$m as m;
            let u = |x: $i| x as $u;
            let s = |x: $u| x as $i;
            const BITS: $i = <$u>::BITS as $i;
            const MIN: $i = <$i>::MIN;
            const MAX: $i = <$i>::MAX;

            assert_eq!(s(m::add(u(MAX), u(1))), MIN);
            assert_eq!(s(m::sub(u(MIN), u(1))), MAX);
            assert_eq!(s(m::mul(u(MIN), u(-1))), MIN);
            assert_eq!(s(m::mul(u(-3), u(5))), -15);
            assert_eq!(s(m::neg(u(MIN))), MIN);
            assert_eq!(s(m::neg(u(5))), -5);

            // Division truncates toward zero; x / 0 = 0; MIN / -1 = MIN.
            assert_eq!(s(m::div(u(7), u(2))), 3);
            assert_eq!(s(m::div(u(-7), u(2))), -3);
            assert_eq!(s(m::div(u(7), u(-2))), -3);
            assert_eq!(s(m::div(u(-7), u(-2))), 3);
            assert_eq!(s(m::div(u(-7), u(0))), 0);
            assert_eq!(s(m::div(u(MIN), u(0))), 0);
            assert_eq!(s(m::div(u(MIN), u(-1))), MIN);
            assert_eq!(s(m::div(u(MAX), u(-1))), -MAX);
            // The remainder has the sign of the dividend; x % 0 = x; MIN % -1 = 0.
            assert_eq!(s(m::r#mod(u(7), u(2))), 1);
            assert_eq!(s(m::r#mod(u(-7), u(2))), -1);
            assert_eq!(s(m::r#mod(u(7), u(-2))), 1);
            assert_eq!(s(m::r#mod(u(-7), u(-2))), -1);
            assert_eq!(s(m::r#mod(u(-7), u(0))), -7);
            assert_eq!(s(m::r#mod(u(MIN), u(0))), MIN);
            assert_eq!(s(m::r#mod(u(MIN), u(-1))), 0);

            assert_eq!(s(m::land(u(-1), u(6))), 6);
            assert_eq!(s(m::lor(u(MIN), u(1))), MIN + 1);
            assert_eq!(s(m::xor(u(-1), u(0))), -1);
            assert_eq!(s(m::complement(u(0))), -1);
            assert_eq!(s(m::complement(u(MIN))), MAX);

            // Shift amounts are reduced with a Euclidean modulo: -1 means BITS - 1.
            assert_eq!(s(m::shift_left(u(1), u(0))), 1);
            assert_eq!(s(m::shift_left(u(1), u(BITS - 1))), MIN);
            assert_eq!(s(m::shift_left(u(1), u(BITS))), 1);
            assert_eq!(s(m::shift_left(u(1), u(BITS + 2))), 4);
            assert_eq!(s(m::shift_left(u(1), u(-1))), MIN);
            assert_eq!(s(m::shift_left(u(1), u(-BITS))), 1);
            assert_eq!(s(m::shift_left(u(3), u(-BITS + 1))), 6);
            assert_eq!(s(m::shift_left(u(-1), u(MIN))), -1);
            assert_eq!(s(m::shift_left(u(1), u(MAX))), MIN);
            // Arithmetic right shift.
            assert_eq!(s(m::shift_right(u(-8), u(1))), -4);
            assert_eq!(s(m::shift_right(u(MIN), u(BITS - 1))), -1);
            assert_eq!(s(m::shift_right(u(MIN), u(BITS))), MIN);
            assert_eq!(s(m::shift_right(u(MIN), u(-1))), -1);
            assert_eq!(s(m::shift_right(u(MAX), u(-1))), 0);
            assert_eq!(s(m::shift_right(u(-1), u(MAX))), -1);
            assert_eq!(s(m::shift_right(u(64), u(BITS + 3))), 8);

            // abs wraps at MIN.
            assert_eq!(s(m::abs(u(-5))), 5);
            assert_eq!(s(m::abs(u(5))), 5);
            assert_eq!(s(m::abs(u(0))), 0);
            assert_eq!(s(m::abs(u(MIN))), MIN);
            assert_eq!(s(m::abs(u(MIN + 1))), MAX);

            // Signed comparisons.
            assert_eq!(m::dec_eq(u(-1), u(-1)), 1);
            assert_eq!(m::dec_eq(u(-1), u(1)), 0);
            assert_eq!(m::dec_lt(u(-1), u(0)), 1);
            assert_eq!(m::dec_lt(u(0), u(-1)), 0);
            assert_eq!(m::dec_lt(u(MIN), u(MAX)), 1);
            assert_eq!(m::dec_lt(u(MAX), u(MAX)), 0);
            assert_eq!(m::dec_le(u(MAX), u(MAX)), 1);
            assert_eq!(m::dec_le(u(MAX), u(MIN)), 0);

            // Conversions between signed widths sign-extend or truncate.
            assert_eq!(m::to_int8(u(-1)) as i8, -1);
            assert_eq!(m::to_int16(u(-1)) as i16, -1);
            assert_eq!(m::to_int32(u(-1)) as i32, -1);
            assert_eq!(m::to_int64(u(-1)) as i64, -1);
            assert_eq!(m::to_isize(u(-1)) as isize, -1);
            assert_eq!(m::to_int64(u(MIN)) as i64, MIN as i64);
            assert_eq!(m::to_int64(u(MAX)) as i64, MAX as i64);
            assert_eq!(m::to_int8(u(MIN)) as i8, MIN as i8);
            assert_eq!(m::to_int8(u(127)) as i8, 127);
            assert_eq!(m::to_int8(u(-128)) as i8, -128);

            assert_eq!(m::to_float(u(-3)), -3.0);
            assert_eq!(m::to_float(u(MIN)), MIN as f64);
            assert_eq!(m::to_float32(u(-3)), -3.0f32);
        }
    };
}

signed_common!(int8_common, int8, u8, i8);
signed_common!(int16_common, int16, u16, i16);
signed_common!(int32_common, int32, u32, i32);
signed_common!(int64_common, int64, u64, i64);
signed_common!(isize_common, isize, usize, isize);

#[test]
fn signed_truncation_and_extension() {
    // `(uint8_t)(int8_t)(int32_t)a`: truncation keeps the low bits.
    assert_eq!(scalar::int32::to_int8(0x0000_0180) as i8, -128);
    assert_eq!(scalar::int32::to_int8(0x0000_0080) as i8, -128);
    assert_eq!(scalar::int32::to_int8(0x0000_017f) as i8, 127);
    assert_eq!(scalar::int16::to_int8(0x00ff) as i8, -1);
    assert_eq!(scalar::int64::to_int32(0x0000_0001_8000_0000) as i32, i32::MIN);
    // Sign extension.
    assert_eq!(scalar::int8::to_int32(0x80), 0xffff_ff80);
    assert_eq!(scalar::int8::to_int64(0xff), u64::MAX);
    assert_eq!(scalar::int8::to_int16(0x7f), 0x7f);
    assert_eq!(scalar::int16::to_int32(0x8000), 0xffff_8000);
    assert_eq!(scalar::int32::to_int64(0x8000_0000), 0xffff_ffff_8000_0000);
    assert_eq!(scalar::int8::to_isize(0x80), (-128isize) as usize);
    assert_eq!(scalar::isize::to_int32(usize::MAX), u32::MAX);
    assert_eq!(scalar::int8::to_float(0x80), -128.0);
    assert_eq!(scalar::int64::to_float(1 << 63), -9223372036854775808.0);
    assert_eq!(scalar::int32::to_float32(0x8000_0000), -2147483648.0f32);
}

#[test]
fn signed_shift_specific() {
    // int8: (((int8_t)b % 8) + 8) % 8
    assert_eq!(scalar::int8::shift_left(1, (-9i8) as u8), 0x80);
    assert_eq!(scalar::int8::shift_left(1, (-8i8) as u8), 1);
    assert_eq!(scalar::int8::shift_left(1, 200), 1); // -56 mod 8 = 0
    assert_eq!(scalar::int8::shift_left(1, 201), 2); // -55 mod 8 = 1
    assert_eq!(scalar::int8::shift_left(0x81, 1), 0x02);
    assert_eq!(scalar::int8::shift_right(0x80, 7) as i8, -1);
    assert_eq!(scalar::int8::shift_right(0x80, 200) as i8, -128);
    assert_eq!(scalar::int32::shift_right((-1000i32) as u32, 3) as i32, -125);
    assert_eq!(scalar::int32::shift_right((-1000i32) as u32, (-29i32) as u32) as i32, -125);
    assert_eq!(scalar::int64::shift_left(1, (-1i64) as u64), 1 << 63);
}

// ---------------------------------------------------------------------------------------
// Floats
// ---------------------------------------------------------------------------------------

#[test]
fn float_arithmetic_and_predicates() {
    use scalar::float as f;
    assert_eq!(f::add(0.1, 0.2), 0.1 + 0.2);
    assert_eq!(f::sub(1.0, 3.0), -2.0);
    assert_eq!(f::mul(1.5, -2.0), -3.0);
    assert_eq!(f::div(1.0, 0.0), f64::INFINITY);
    assert_eq!(f::div(-1.0, 0.0), f64::NEG_INFINITY);
    assert!(f::div(0.0, 0.0).is_nan());
    assert_eq!(f::negate(0.0).to_bits(), (-0.0f64).to_bits());
    assert_eq!(f::negate(-2.5), 2.5);

    assert_eq!(f::beq(f64::NAN, f64::NAN), 0);
    assert_eq!(f::beq(0.0, -0.0), 1);
    assert_eq!(f::decLt(f64::NAN, 1.0), 0);
    assert_eq!(f::decLt(1.0, f64::NAN), 0);
    assert_eq!(f::decLt(1.0, 2.0), 1);
    assert_eq!(f::decLe(2.0, 2.0), 1);
    assert_eq!(f::decLe(f64::NAN, f64::NAN), 0);
    assert_eq!(f::isnan(f64::NAN), 1);
    assert_eq!(f::isnan(f64::INFINITY), 0);
    assert_eq!(f::isfinite(1.0), 1);
    assert_eq!(f::isfinite(f64::INFINITY), 0);
    assert_eq!(f::isfinite(f64::NAN), 0);
    assert_eq!(f::isinf(f64::NEG_INFINITY), 1);
    assert_eq!(f::isinf(f64::NAN), 0);
    assert_eq!(f::isinf(f64::MAX), 0);

    assert_eq!(f::to_bits(1.0), 0x3ff0_0000_0000_0000);
    assert_eq!(f::of_bits(0x3ff0_0000_0000_0000), 1.0);
    assert_eq!(f::to_bits(f::of_bits(0x7ff8_0000_0000_0001)), 0x7ff8_0000_0000_0001);
    assert_eq!(f::to_float32(1.0e300), f32::INFINITY);
    assert_eq!(f::to_float32(0.1), 0.1f32);
}

#[test]
fn float32_arithmetic_and_predicates() {
    use scalar::float32 as f;
    assert_eq!(f::add(0.1, 0.2), 0.1f32 + 0.2f32);
    assert_eq!(f::div(1.0, 0.0), f32::INFINITY);
    assert_eq!(f::beq(f32::NAN, f32::NAN), 0);
    assert_eq!(f::decLt(-1.0, 0.0), 1);
    assert_eq!(f::isnan(f32::NAN), 1);
    assert_eq!(f::isinf(f32::INFINITY), 1);
    assert_eq!(f::isfinite(f32::MAX), 1);
    assert_eq!(f::to_bits(1.0), 0x3f80_0000);
    assert_eq!(f::of_bits(0x3f80_0000), 1.0);
    assert_eq!(f::to_float(0.5), 0.5f64);
    assert_eq!(f::to_float(f32::MAX), f32::MAX as f64);
    assert_eq!(f::negate(1.0), -1.0);
}

macro_rules! float_to_unsigned {
    ($test:ident, $m:ident, $f:ty) => {
        #[test]
        fn $test() {
            use scalar::$m as f;
            // `0. <= a ? (a < 2^N ? (uintN_t)a : UINTN_MAX) : 0`; NaN fails `0. <= a`.
            assert_eq!(f::to_uint8(<$f>::NAN), 0);
            assert_eq!(f::to_uint8(-1.0), 0);
            assert_eq!(f::to_uint8(-0.5), 0);
            assert_eq!(f::to_uint8(<$f>::NEG_INFINITY), 0);
            assert_eq!(f::to_uint8(255.9), 255);
            assert_eq!(f::to_uint8(256.0), 255);
            assert_eq!(f::to_uint8(<$f>::INFINITY), 255);
            assert_eq!(f::to_uint8(3.99), 3);
            assert_eq!(f::to_uint16(<$f>::NAN), 0);
            assert_eq!(f::to_uint16(65536.0), u16::MAX);
            assert_eq!(f::to_uint16(1.0e9), u16::MAX);
            assert_eq!(f::to_uint32(<$f>::NAN), 0);
            assert_eq!(f::to_uint32(-1.0e9), 0);
            assert_eq!(f::to_uint32(1.0e10), u32::MAX);
            assert_eq!(f::to_uint32(<$f>::INFINITY), u32::MAX);
            assert_eq!(f::to_uint64(<$f>::NAN), 0);
            assert_eq!(f::to_uint64(1.0e20), u64::MAX);
            assert_eq!(f::to_uint64(-1.0e20), 0);
            assert_eq!(f::to_uint64(12345.0), 12345);
            assert_eq!(f::to_usize(<$f>::NAN), 0);
            assert_eq!(f::to_usize(<$f>::INFINITY), usize::MAX);
            assert_eq!(f::to_usize(7.5), 7);
        }
    };
}

float_to_unsigned!(float_to_unsigned, float, f64);
float_to_unsigned!(float32_to_unsigned, float32, f32);

macro_rules! float_to_signed {
    ($test:ident, $m:ident, $f:ty) => {
        #[test]
        fn $test() {
            use scalar::$m as f;
            // NaN -> 0; `-2^(N-1)-1 < a ? (a < 2^(N-1) ? (intN_t)a : MAX) : MIN`; truncates toward zero.
            assert_eq!(f::to_int8(<$f>::NAN) as i8, 0);
            assert_eq!(f::to_int8(-0.0) as i8, 0);
            assert_eq!(f::to_int8(-3.7) as i8, -3);
            assert_eq!(f::to_int8(3.7) as i8, 3);
            assert_eq!(f::to_int8(127.5) as i8, 127);
            assert_eq!(f::to_int8(128.0) as i8, i8::MAX);
            assert_eq!(f::to_int8(-128.5) as i8, -128);
            assert_eq!(f::to_int8(-129.0) as i8, i8::MIN);
            assert_eq!(f::to_int8(-1.0e30) as i8, i8::MIN);
            assert_eq!(f::to_int8(<$f>::INFINITY) as i8, i8::MAX);
            assert_eq!(f::to_int8(<$f>::NEG_INFINITY) as i8, i8::MIN);
            assert_eq!(f::to_int16(<$f>::NAN) as i16, 0);
            assert_eq!(f::to_int16(40000.0) as i16, i16::MAX);
            assert_eq!(f::to_int16(-40000.0) as i16, i16::MIN);
            assert_eq!(f::to_int32(<$f>::NAN) as i32, 0);
            assert_eq!(f::to_int32(3.0e9) as i32, i32::MAX);
            assert_eq!(f::to_int32(-3.0e9) as i32, i32::MIN);
            assert_eq!(f::to_int32(-123.9) as i32, -123);
            assert_eq!(f::to_int64(<$f>::NAN) as i64, 0);
            assert_eq!(f::to_int64(1.0e19) as i64, i64::MAX);
            assert_eq!(f::to_int64(-1.0e19) as i64, i64::MIN);
            assert_eq!(f::to_int64(<$f>::INFINITY) as i64, i64::MAX);
            assert_eq!(f::to_isize(<$f>::NAN) as isize, 0);
            assert_eq!(f::to_isize(<$f>::NEG_INFINITY) as isize, isize::MIN);
            assert_eq!(f::to_isize(-2.5) as isize, -2);
        }
    };
}

float_to_signed!(float_to_signed, float, f64);
float_to_signed!(float32_to_signed, float32, f32);

#[test]
fn float_to_int64_boundaries() {
    // The largest double below 2^63 converts exactly; 2^63 saturates.
    let below = f64::from_bits((9223372036854775808.0f64).to_bits() - 1);
    assert_eq!(scalar::float::to_int64(below) as i64, below as i64);
    assert_eq!(scalar::float::to_int64(9223372036854775808.0) as i64, i64::MAX);
    assert_eq!(scalar::float::to_int64(-9223372036854775808.0) as i64, i64::MIN);
    assert_eq!(scalar::float::to_uint64(18446744073709551616.0), u64::MAX);
    let below = f64::from_bits((18446744073709551616.0f64).to_bits() - 1);
    assert_eq!(scalar::float::to_uint64(below), below as u64);
}

// ---------------------------------------------------------------------------------------
// Bool
// ---------------------------------------------------------------------------------------

#[test]
fn bool_conversions() {
    use scalar::bool as b;
    for v in [0u8, 1] {
        assert_eq!(b::to_uint8(v), v);
        assert_eq!(b::to_uint16(v), v as u16);
        assert_eq!(b::to_uint32(v), v as u32);
        assert_eq!(b::to_uint64(v), v as u64);
        assert_eq!(b::to_usize(v), v as usize);
        // `(uintN_t)(intN_t)a`: true is 1, not -1.
        assert_eq!(b::to_int8(v), v);
        assert_eq!(b::to_int16(v), v as u16);
        assert_eq!(b::to_int32(v), v as u32);
        assert_eq!(b::to_int64(v), v as u64);
        assert_eq!(b::to_isize(v), v as usize);
    }
}

// ---------------------------------------------------------------------------------------
// The runtime's other entry points
// ---------------------------------------------------------------------------------------

#[test]
fn char_of_u32_accepts_scalar_values() {
    assert_eq!(inlean_runtime::char_of_u32(0x41), 'A');
    assert_eq!(inlean_runtime::char_of_u32(0x10ffff), '\u{10ffff}');
}

#[test]
#[should_panic(expected = "invalid Char")]
fn char_of_u32_rejects_surrogates() {
    let _ = inlean_runtime::char_of_u32(0xd800);
}

#[test]
#[should_panic(expected = "unreachable")]
fn unreachable_panics() {
    inlean_runtime::unreachable();
}

// ---------------------------------------------------------------------------------------
// resolve
// ---------------------------------------------------------------------------------------

#[test]
fn resolve_known_symbols() {
    let cases = [
        ("lean_uint32_shift_left", "scalar::uint32::shift_left"),
        ("lean_uint8_mod", "scalar::uint8::r#mod"),
        ("lean_int64_mod", "scalar::int64::r#mod"),
        ("lean_uint8_add", "scalar::uint8::add"),
        ("lean_uint16_dec_le", "scalar::uint16::dec_le"),
        ("lean_uint64_to_float32", "scalar::uint64::to_float32"),
        ("lean_usize_log2", "scalar::usize::log2"),
        ("lean_int8_div", "scalar::int8::div"),
        ("lean_int16_abs", "scalar::int16::abs"),
        ("lean_int32_to_int64", "scalar::int32::to_int64"),
        ("lean_isize_to_int8", "scalar::isize::to_int8"),
        ("lean_float_add", "scalar::float::add"),
        ("lean_float32_add", "scalar::float32::add"),
        ("lean_float_to_float32", "scalar::float::to_float32"),
        ("lean_float32_to_float", "scalar::float32::to_float"),
        ("lean_float_decLt", "scalar::float::decLt"),
        ("lean_float32_of_bits", "scalar::float32::of_bits"),
        ("lean_float_to_isize", "scalar::float::to_isize"),
        ("lean_bool_to_uint64", "scalar::bool::to_uint64"),
        ("lean_bool_to_int8", "scalar::bool::to_int8"),
    ];
    for (symbol, path) in cases {
        assert_eq!(resolve(symbol).as_deref(), Some(path), "{symbol}");
    }
}

#[test]
fn resolve_distinguishes_prefixes() {
    // `float32` must not be read as `float` + `32_add`, nor `int8` as part of `uint8`.
    assert_ne!(resolve("lean_float32_add"), resolve("lean_float_add"));
    assert_eq!(resolve("lean_int8_add").as_deref(), Some("scalar::int8::add"));
    assert_eq!(resolve("lean_uint8_add").as_deref(), Some("scalar::uint8::add"));
    assert_eq!(resolve("lean_isize_add").as_deref(), Some("scalar::isize::add"));
    assert_eq!(resolve("lean_usize_add").as_deref(), Some("scalar::usize::add"));
}

#[test]
fn resolve_unknown_symbols() {
    for symbol in [
        "",
        "lean_",
        "uint32_add",
        "lean_uint32",
        "lean_uint32_",
        "lean_uint32add",
        "lean_uint32_frobnicate",
        "lean_uint32_r#mod",
        "lean_uint32_abs",       // only signed types have `abs`
        "lean_int32_log2",       // only unsigned types have `log2`
        "lean_uint32_of_nat",    // needs a `Nat` object
        "lean_float_to_string",  // needs a string object
        "lean_float_sin",
        "lean_nat_add",
        "lean_string_length",
        "lean_bool_add",
        "lean_uint128_add",
        "LEAN_UINT32_ADD",
        "lean_uint32_add ",
    ] {
        assert_eq!(resolve(symbol), None, "{symbol:?}");
    }
}

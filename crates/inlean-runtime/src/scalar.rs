//! Fixed-width integers, `Bool` and floats: Lean's unboxed scalar types.
//!
//! In Lean's IR a value of `UIntN`, `IntN`, `Char` or `Bool` is an unsigned machine integer;
//! the signed types reinterpret the same bits. The functions here therefore take and return
//! unsigned integers, as the C runtime does, and match its results bit for bit: division by
//! zero yields zero, a remainder by zero yields the dividend, shift amounts wrap at the bit
//! width, and float-to-integer conversions saturate with NaN mapped to zero.

macro_rules! ops {
    ($module:ident { $( fn $name:ident ( $($arg:ident : $ty:ty),* ) -> $ret:ty $body:block )* }) => {
        #[allow(non_snake_case)]
        pub mod $module {
            $(
                #[inline(always)]
                #[must_use]
                pub fn $name($($arg: $ty),*) -> $ret $body
            )*
            pub(super) const OPS: &[&str] = &[$(stringify!($name)),*];
        }
    };
}

macro_rules! unsigned {
    ($module:ident, $u:ty) => {
        ops! { $module {
            fn add(a: $u, b: $u) -> $u { a.wrapping_add(b) }
            fn sub(a: $u, b: $u) -> $u { a.wrapping_sub(b) }
            fn mul(a: $u, b: $u) -> $u { a.wrapping_mul(b) }
            fn div(a: $u, b: $u) -> $u { if b == 0 { 0 } else { a / b } }
            fn r#mod(a: $u, b: $u) -> $u { if b == 0 { a } else { a % b } }
            fn land(a: $u, b: $u) -> $u { a & b }
            fn lor(a: $u, b: $u) -> $u { a | b }
            fn xor(a: $u, b: $u) -> $u { a ^ b }
            fn shift_left(a: $u, b: $u) -> $u { a << (b % (<$u>::BITS as $u)) }
            fn shift_right(a: $u, b: $u) -> $u { a >> (b % (<$u>::BITS as $u)) }
            fn complement(a: $u) -> $u { !a }
            fn neg(a: $u) -> $u { a.wrapping_neg() }
            fn log2(a: $u) -> $u { if a == 0 { 0 } else { a.ilog2() as $u } }
            fn dec_eq(a: $u, b: $u) -> u8 { (a == b) as u8 }
            fn dec_lt(a: $u, b: $u) -> u8 { (a < b) as u8 }
            fn dec_le(a: $u, b: $u) -> u8 { (a <= b) as u8 }
            fn to_uint8(a: $u) -> u8 { a as u8 }
            fn to_uint16(a: $u) -> u16 { a as u16 }
            fn to_uint32(a: $u) -> u32 { a as u32 }
            fn to_uint64(a: $u) -> u64 { a as u64 }
            fn to_usize(a: $u) -> usize { a as usize }
            fn to_float(a: $u) -> f64 { a as f64 }
            fn to_float32(a: $u) -> f32 { a as f32 }
        } }
    };
}

macro_rules! signed {
    ($module:ident, $u:ty, $i:ty) => {
        ops! { $module {
            fn add(a: $u, b: $u) -> $u { a.wrapping_add(b) }
            fn sub(a: $u, b: $u) -> $u { a.wrapping_sub(b) }
            fn mul(a: $u, b: $u) -> $u { a.wrapping_mul(b) }
            fn div(a: $u, b: $u) -> $u {
                if b == 0 { 0 } else { (a as $i).wrapping_div(b as $i) as $u }
            }
            fn r#mod(a: $u, b: $u) -> $u {
                if b == 0 { a } else { (a as $i).wrapping_rem(b as $i) as $u }
            }
            fn land(a: $u, b: $u) -> $u { a & b }
            fn lor(a: $u, b: $u) -> $u { a | b }
            fn xor(a: $u, b: $u) -> $u { a ^ b }
            fn shift_left(a: $u, b: $u) -> $u {
                a << ((b as $i).rem_euclid(<$u>::BITS as $i) as u32)
            }
            fn shift_right(a: $u, b: $u) -> $u {
                ((a as $i) >> ((b as $i).rem_euclid(<$u>::BITS as $i) as u32)) as $u
            }
            fn complement(a: $u) -> $u { !a }
            fn neg(a: $u) -> $u { a.wrapping_neg() }
            fn abs(a: $u) -> $u { (a as $i).wrapping_abs() as $u }
            fn dec_eq(a: $u, b: $u) -> u8 { (a == b) as u8 }
            fn dec_lt(a: $u, b: $u) -> u8 { ((a as $i) < (b as $i)) as u8 }
            fn dec_le(a: $u, b: $u) -> u8 { ((a as $i) <= (b as $i)) as u8 }
            fn to_int8(a: $u) -> u8 { a as $i as i8 as u8 }
            fn to_int16(a: $u) -> u16 { a as $i as i16 as u16 }
            fn to_int32(a: $u) -> u32 { a as $i as i32 as u32 }
            fn to_int64(a: $u) -> u64 { a as $i as i64 as u64 }
            fn to_isize(a: $u) -> usize { a as $i as isize as usize }
            fn to_float(a: $u) -> f64 { a as $i as f64 }
            fn to_float32(a: $u) -> f32 { a as $i as f32 }
        } }
    };
}

macro_rules! float {
    ($module:ident, $f:ty, $bits:ty, $other:ident : $g:ty) => {
        ops! { $module {
            fn add(a: $f, b: $f) -> $f { a + b }
            fn sub(a: $f, b: $f) -> $f { a - b }
            fn mul(a: $f, b: $f) -> $f { a * b }
            fn div(a: $f, b: $f) -> $f { a / b }
            fn negate(a: $f) -> $f { -a }
            fn beq(a: $f, b: $f) -> u8 { (a == b) as u8 }
            fn decLt(a: $f, b: $f) -> u8 { (a < b) as u8 }
            fn decLe(a: $f, b: $f) -> u8 { (a <= b) as u8 }
            fn isnan(a: $f) -> u8 { a.is_nan() as u8 }
            fn isfinite(a: $f) -> u8 { a.is_finite() as u8 }
            fn isinf(a: $f) -> u8 { a.is_infinite() as u8 }
            fn of_bits(a: $bits) -> $f { <$f>::from_bits(a) }
            fn to_bits(a: $f) -> $bits { a.to_bits() }
            fn to_uint8(a: $f) -> u8 { a as u8 }
            fn to_uint16(a: $f) -> u16 { a as u16 }
            fn to_uint32(a: $f) -> u32 { a as u32 }
            fn to_uint64(a: $f) -> u64 { a as u64 }
            fn to_usize(a: $f) -> usize { a as usize }
            fn to_int8(a: $f) -> u8 { a as i8 as u8 }
            fn to_int16(a: $f) -> u16 { a as i16 as u16 }
            fn to_int32(a: $f) -> u32 { a as i32 as u32 }
            fn to_int64(a: $f) -> u64 { a as i64 as u64 }
            fn to_isize(a: $f) -> usize { a as isize as usize }
            fn $other(a: $f) -> $g { a as $g }
        } }
    };
}

unsigned!(uint8, u8);
unsigned!(uint16, u16);
unsigned!(uint32, u32);
unsigned!(uint64, u64);
unsigned!(usize, usize);
signed!(int8, u8, i8);
signed!(int16, u16, i16);
signed!(int32, u32, i32);
signed!(int64, u64, i64);
signed!(isize, usize, isize);
float!(float, f64, u64, to_float32: f32);
float!(float32, f32, u32, to_float: f64);

ops! { bool {
    fn to_uint8(a: u8) -> u8 { a }
    fn to_uint16(a: u8) -> u16 { a as u16 }
    fn to_uint32(a: u8) -> u32 { a as u32 }
    fn to_uint64(a: u8) -> u64 { a as u64 }
    fn to_usize(a: u8) -> usize { a as usize }
    fn to_int8(a: u8) -> u8 { a }
    fn to_int16(a: u8) -> u16 { a as u16 }
    fn to_int32(a: u8) -> u32 { a as u32 }
    fn to_int64(a: u8) -> u64 { a as u64 }
    fn to_isize(a: u8) -> usize { a as usize }
} }

/// Module name and operations of every scalar module, longest module names first so that a
/// C symbol can be split by prefix (`float32_add` is `float32::add`, not `float::32_add`).
const MODULES: &[(&str, &[&str])] = &[
    ("float32", float32::OPS),
    ("uint16", uint16::OPS),
    ("uint32", uint32::OPS),
    ("uint64", uint64::OPS),
    ("uint8", uint8::OPS),
    ("usize", usize::OPS),
    ("int16", int16::OPS),
    ("int32", int32::OPS),
    ("int64", int64::OPS),
    ("isize", isize::OPS),
    ("float", float::OPS),
    ("int8", int8::OPS),
    ("bool", bool::OPS),
];

/// Resolves the name of a C runtime function, such as `lean_uint32_shift_left`, to the Rust
/// path of its port relative to this crate, such as `scalar::uint32::shift_left`.
///
/// Returns `None` for a function this crate does not provide.
pub fn resolve(c_symbol: &str) -> Option<String> {
    let rest = c_symbol.strip_prefix("lean_")?;
    for (module, ops) in MODULES {
        let Some(op) = rest.strip_prefix(module).and_then(|r| r.strip_prefix('_')) else {
            continue;
        };
        return ops
            .iter()
            .find(|name| name.strip_prefix("r#").unwrap_or(name) == op)
            .map(|name| format!("scalar::{module}::{name}"));
    }
    None
}

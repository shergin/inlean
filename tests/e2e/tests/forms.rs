//! Behaviour of the functions translated in `src/lib.rs`, one test per macro form or
//! feature. Expected values follow Lean's semantics (wrapping, `x / 0 = 0`, ...).

use inlean_e2e::*;

#[test]
fn token_form_unsigned() {
    use tokens::*;
    assert_eq!(saturating_double(21), 42);
    assert_eq!(saturating_double(2147483647), 4294967294);
    assert_eq!(saturating_double(2147483648), u32::MAX);
    assert_eq!(saturating_double(u32::MAX), u32::MAX);
    assert_eq!(answer(), 42);
    assert_eq!(avg_u8(255, 253), 254);
    assert_eq!(avg_u8(0, 255), 127);
    assert_eq!(mix_u16(1000, 7), 1000u16.wrapping_mul(31).wrapping_add(7).wrapping_sub(125));
    assert_eq!(mix_u16(u16::MAX, u16::MAX), u16::MAX.wrapping_mul(31).wrapping_add(u16::MAX).wrapping_sub(u16::MAX >> 3));
    assert_eq!(wrap_u64(1), 6364136223846793005u64.wrapping_add(1442695040888963407));
    assert_eq!(wrap_u64(u64::MAX), 1442695040888963407u64.wrapping_sub(6364136223846793005));
    assert_eq!(usize_rot(1, 1), 2);
    assert_eq!(usize_rot(1usize << 63, 1), 1);
    // `64 - 0 = 64`, and a shift by 64 is a shift by 0: `a | a`.
    assert_eq!(usize_rot(5, 0), 5);
}

#[test]
fn token_form_signed() {
    use tokens::*;
    assert_eq!(i8_ops(7, 2), 3 + 1);
    assert_eq!(i8_ops(-7, 2), -3 - 1);
    assert_eq!(i8_ops(5, 0), 0 + 5);
    assert_eq!(i8_ops(i8::MIN, -1), i8::MIN);
    assert_eq!(i16_neg(5), -6);
    assert_eq!(i16_neg(i16::MIN), i16::MAX);
    assert_eq!(i32_abs_diff(-5, 5), 10);
    assert_eq!(i32_abs_diff(i32::MIN, i32::MAX), -1);
    assert_eq!(i64_shr(-1024, 3), -128);
    assert_eq!(i64_shr(-1024, 67), -128);
    assert_eq!(i64_shr(-1024, -61), -128);
    assert_eq!(i64_shr(i64::MIN, 63), -1);
    assert_eq!(isize_mul(-3, 7), -21);
    assert_eq!(isize_mul(isize::MIN, -1), isize::MIN);
}

#[test]
fn token_form_bool_and_char() {
    use tokens::*;
    for (a, b, c) in [(false, false, false), (true, false, false), (true, true, false), (true, true, true)] {
        assert_eq!(bool_xor3(a, b, c), a ^ b ^ c, "{a} {b} {c}");
    }
    assert!(is_vowel('a'));
    assert!(is_vowel('u'));
    assert!(!is_vowel('b'));
    assert!(!is_vowel('A'));
    assert!(!is_vowel('é'));
    assert_eq!(char_or(true, 'x', '🦀'), 'x');
    assert_eq!(char_or(false, 'x', '🦀'), '🦀');
}

#[test]
fn token_form_join_points() {
    use tokens::*;
    assert_eq!(grade(100), 41);
    assert_eq!(grade(95), 40);
    assert_eq!(grade(90), 41);
    assert_eq!(grade(89), 30);
    assert_eq!(grade(80), 31);
    assert_eq!(grade(75), 20);
    assert_eq!(grade(60), 11);
    assert_eq!(grade(59), 0);
    assert_eq!(grade(0), 1);
    assert_eq!(grade(255), 40);
    assert_eq!(weekday_kind(0), 2);
    assert_eq!(weekday_kind(6), 2);
    assert_eq!(weekday_kind(7), 0);
    for d in 1..6 {
        assert_eq!(weekday_kind(d), 1);
    }
    for d in 8..=255 {
        assert_eq!(weekday_kind(d), 0);
    }
}

#[test]
fn token_form_loops_and_helpers() {
    use tokens::*;
    assert_eq!(count_bits(0, 0), 0);
    assert_eq!(count_bits(0b1011, 0), 3);
    assert_eq!(count_bits(u64::MAX, 0), 64);
    assert_eq!(count_bits(u64::MAX, 10), 74);
    // Mutual recursion is real recursion: keep the depth small.
    assert!(is_even(0));
    assert!(!is_even(1));
    assert!(is_even(500));
    assert!(!is_even(777));
    assert_eq!(sum_of_squares(3, 4), 25);
    assert_eq!(sum_of_squares(65536, 0), 0);
    assert_eq!(triangle(0, 0), 0);
    assert_eq!(triangle(4, 0), 10);
    assert_eq!(triangle(255, 0), 255 * 256 / 2);
    assert_eq!(triangle(3, u32::MAX), 5);
}

#[test]
fn raw_string_form() {
    use raw::*;
    assert_eq!(clamp_i32(-10, 10, 5), 5);
    assert_eq!(clamp_i32(-10, 10, -50), -10);
    assert_eq!(clamp_i32(-10, 10, 50), 10);
    assert_eq!(clamp_i32(i32::MIN, i32::MAX, 0), 0);
    assert_eq!(clamp_ten(11), 10);
    assert_eq!(clamp_ten(-11), -10);
    assert_eq!(clamp_ten(3), 3);
    assert_eq!(fold_u8(0), 0);
    assert_eq!(fold_u8(1), 1);
    assert_eq!(fold_u8(3), 3 ^ 2 ^ 1);
    assert_eq!(fold_u8(255), (1..=255u8).fold(0, |a, i| a ^ i));
}

#[test]
fn file_form() {
    use from_file::*;
    assert_eq!(max_u8(3, 7), 7);
    assert_eq!(max_u8(200, 7), 200);
    assert_eq!(sign_i64(i64::MIN), -1);
    assert_eq!(sign_i64(0), 0);
    assert_eq!(sign_i64(9), 1);
    assert_eq!(fahrenheit(100.0, 9.0, 5.0, 32.0), 212.0);
    assert_eq!(fahrenheit(-40.0, 9.0, 5.0, 32.0), -40.0);
    assert_eq!(to_unit(10.0), 100);
    assert_eq!(to_unit(100.0), 255);
    assert_eq!(to_unit(f32::NAN), 0);
}

#[test]
fn nested_module() {
    assert_eq!(outer::inner::nested_inc(1), 2);
    assert_eq!(outer::inner::nested_inc(u16::MAX), 0);
    assert_eq!(outer::call_inner(41), 42);
}

#[test]
fn two_blocks_in_one_module() {
    assert_eq!(two_blocks::first_block(1), 101);
    assert_eq!(two_blocks::second_block(1), 100);
}

#[test]
fn block_through_macro_rules() {
    assert_eq!(via_macro::via_macro_triple(2), 6);
    assert_eq!(via_macro::via_macro_triple(21845), 65535);
    assert_eq!(via_macro::via_macro_triple(21846), 0);
}

#[test]
fn plain_string_form() {
    assert_eq!(plain_string::plain_string_neg(5), -5);
    assert_eq!(plain_string::plain_string_neg(i64::MIN), i64::MIN);
}

#[test]
fn types_of_exports() {
    // The wrappers have the Rust types the documentation promises.
    let _: fn(u32) -> u32 = tokens::saturating_double;
    let _: fn() -> u64 = tokens::answer;
    let _: fn(usize, usize) -> usize = tokens::usize_rot;
    let _: fn(i8, i8) -> i8 = tokens::i8_ops;
    let _: fn(i16) -> i16 = tokens::i16_neg;
    let _: fn(isize, isize) -> isize = tokens::isize_mul;
    let _: fn(bool, bool, bool) -> bool = tokens::bool_xor3;
    let _: fn(bool, char, char) -> char = tokens::char_or;
    let _: fn(f64, f64, f64, f64) -> f64 = from_file::fahrenheit;
    let _: fn(f32) -> u8 = from_file::to_unit;
}

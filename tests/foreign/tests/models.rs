//! Trusted functions over primitive types, each against its model: for every bound declaration
//! written with `def`, the block exports the model on its own (`<name>_model`) next to an
//! export that runs the Rust function (`<name>`), and the two must agree on every argument.

use inlean::{Int, Nat};
use inlean_foreign::lean::*;

/// Numbers around the edges of 64 bits, and a few in between.
const WORDS: [u64; 12] = [0, 1, 2, 3, 7, 255, 1 << 20, (1 << 32) - 1, 1 << 32, 1 << 63, u64::MAX - 1, u64::MAX];

fn nat(text: &str) -> Nat {
    text.parse().unwrap()
}

/// Natural numbers from zero to several limbs.
fn nats() -> Vec<Nat> {
    let mut out: Vec<Nat> = ["0", "1", "9", "10", "99", "100", "18446744073709551615", "18446744073709551616"].iter().map(|t| nat(t)).collect();
    out.push(nat(&"9".repeat(60)));
    out.push(nat(&format!("1{}", "0".repeat(100))));
    out
}

/// Strings, empty, ASCII and not.
const TEXTS: [&str; 7] = ["", "a", "Hello, World", "ß straße", "日本語", "mixed ÄbC 123", "tab\tand\nnewline"];

#[test]
fn scalars() {
    let chars = ['\0', 'a', 'é', '日', '\u{10FFFF}'];
    for a in [0u32, 1, 0xFFFF, u32::MAX] {
        for b in [0u8, 1, 255] {
            for flip in [false, true] {
                for c in chars {
                    assert_eq!(mix(a, b, flip, c), mix_model(a, b, flip, c), "{a} {b} {flip} {c:?}");
                }
            }
        }
    }
    for x in [0.0, -0.0, 1.0, -3.5, f64::MIN_POSITIVE, f64::MAX, f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
        assert_eq!(halve(x).to_bits(), halve_model(x).to_bits(), "{x}");
    }
}

#[test]
fn bit_vectors_and_an_option_result() {
    for a in WORDS {
        for b in WORDS {
            for c in WORDS {
                assert_eq!(mul_div(a, b, c), mul_div_model(a, b, c), "{a} * {b} / {c}");
            }
        }
    }
    assert_eq!(mul_div(u64::MAX, 6, 3), None);
    assert_eq!(mul_div(1 << 40, 1 << 20, 1 << 10), Some(1 << 50));
    assert_eq!(mul_div(5, 5, 0), None);
    for a in WORDS {
        assert_eq!(high_half(a), high_half_model(a), "{a}");
    }
    assert_eq!(high_half(0xDEAD_BEEF_0000_0001), 0xDEAD_BEEF);
}

#[test]
fn natural_numbers_given_up_and_lent() {
    for n in nats() {
        assert_eq!(shift_word(&n), shift_word_model(&n), "{n}");
        assert_eq!(digit_count(&n), digit_count_model(&n), "{n}");
        assert_eq!(shift_word(n.clone()), shift_word_model(n.clone()), "{n}");
        assert_eq!(digit_count(n.clone()), digit_count_model(n), "lent");
    }
    assert_eq!(shift_word(nat("3")), nat("55340232221128654848"));
    assert_eq!(digit_count(nat(&"9".repeat(60))), Nat::from(60u8));
}

#[test]
fn an_integer_lent() {
    let mut ints: Vec<Int> = ["0", "1", "-1", "9223372036854775807", "-9223372036854775808"].iter().map(|t| t.parse().unwrap()).collect();
    ints.push(format!("-{}", "7".repeat(50)).parse().unwrap());
    ints.push("8".repeat(50).parse().unwrap());
    for i in ints {
        assert_eq!(int_abs(&i), int_abs_model(&i), "{i}");
    }
}

#[test]
fn strings_given_up_and_lent() {
    for text in TEXTS {
        assert_eq!(reverse(text), reverse_model(text), "{text:?}");
        for times in [0u8, 1, 3] {
            assert_eq!(shout(text, times), shout_model(text, times), "{text:?} {times}");
        }
    }
    assert_eq!(reverse("abc"), "cba");
    // Only ASCII letters change, as in Lean.
    assert_eq!(shout("ab ß", 2), "AB ßAB ß");
    let long = "x".repeat(10_000);
    assert_eq!(shout(&long, 2), shout_model(&long, 2));
}

#[test]
fn byte_and_float_arrays_lent() {
    let bytes: Vec<Vec<u8>> = vec![vec![], vec![0], vec![255; 3], (0..=255).collect(), vec![7; 10_000]];
    for b in &bytes {
        assert_eq!(checksum(b), checksum_model(b), "{} bytes", b.len());
    }
    assert_eq!(checksum(Vec::new()), 7);
    let floats: Vec<Vec<f64>> = vec![vec![], vec![1.5], vec![0.1, 0.2, 0.3], vec![1e308, 1e308, -1e308], vec![f64::NAN, 1.0], vec![-0.0]];
    for xs in &floats {
        assert_eq!(float_sum(xs).to_bits(), float_sum_model(xs).to_bits(), "{xs:?}");
    }
}

#[test]
fn arrays_given_up_and_lent() {
    let words: Vec<Vec<u64>> = vec![vec![], vec![0], WORDS.to_vec(), (0..1000).collect()];
    for xs in &words {
        assert_eq!(double_all(xs), double_all_model(xs), "{xs:?}");
    }
    assert_eq!(double_all(vec![1, u64::MAX]), vec![2, u64::MAX - 1]);
    let texts: Vec<Vec<String>> = vec![vec![], vec![String::new()], TEXTS.iter().map(|t| t.to_string()).collect(), vec!["日本".into(), "abc".into()]];
    for xs in &texts {
        assert_eq!(longest(xs), longest_model(xs), "{xs:?}");
    }
    assert_eq!(longest(vec!["日本".to_owned(), "a".to_owned()]), Nat::from(2u8), "counted in characters");
}

#[test]
fn an_except_result() {
    for a in WORDS {
        for b in WORDS {
            assert_eq!(checked_sub(a, b), checked_sub_model(a, b), "{a} - {b}");
        }
    }
    assert_eq!(checked_sub(5, 3), Ok(2));
    assert_eq!(checked_sub(3, 5), Err("3 < 5".to_owned()));
}

#[test]
fn a_structure_of_the_block_as_argument_and_result() {
    let values = [0, 1, -1, 1000, i32::MAX, i32::MIN];
    for x in values {
        for y in values {
            let p = Point { x, y };
            assert_eq!(point_swap(&p), point_swap_model(&p), "{p:?}");
            for q in [Point { x: 3, y: -4 }, Point { x: i32::MAX, y: i32::MAX }] {
                assert_eq!(point_dot(&p, &q), point_dot_model(&p, &q), "{p:?} {q:?}");
            }
        }
    }
    assert_eq!(point_swap(Point { x: 1, y: 2 }), Point { x: 2, y: 1 });
}

#[test]
fn a_proof_parameter_is_not_passed() {
    let mut ks = nats();
    ks.push(nat("18446744073709551619"));
    for x in WORDS {
        for k in &ks {
            assert_eq!(scale(x, k), scale_model(x, k), "{x} * {k}");
        }
        assert_eq!(scaled_by_three(x), scale_model(x, Nat::from(3u8)));
    }
    assert_eq!(scale(5, nat("0")), 0, "the export does not call the Rust function for 0");
}

#[test]
fn a_declaration_with_no_parameters() {
    assert_eq!(answer(), answer_model());
    assert_eq!(answer(), Nat::from(42u8));
    for n in [0u128, 1, u64::MAX as u128, u64::MAX as u128 + 1] {
        assert_eq!(answer_plus(Nat::from(n)), Nat::from(n + 42), "{n}");
    }
}

#[test]
fn a_bound_declaration_passed_as_a_function() {
    let words: Vec<Vec<u64>> = vec![vec![], vec![1], WORDS.to_vec(), (0..500).map(|i| i * 7919).collect()];
    for xs in &words {
        assert_eq!(fold_step(xs), fold_step_model(xs), "{xs:?}");
    }
    let texts: Vec<String> = TEXTS.iter().map(|t| t.to_string()).collect();
    let expected: Vec<String> = TEXTS.iter().map(|t| shout_model(*t, 2)).collect();
    assert_eq!(shouted_all(&texts), expected);
    assert_eq!(shouted_all(Vec::<String>::new()), Vec::<String>::new());
}

/// No Lean object is left by any of the functions above, past the constants Lean keeps.
#[test]
fn nothing_is_left_behind() {
    let round = || {
        mix(1, 2, true, 'x');
        mul_div(3, 4, 5);
        shift_word(nat(&"9".repeat(40)));
        digit_count(nat(&"9".repeat(40)));
        int_abs(Int::from(-5i128));
        reverse("abc");
        shout("abc", 3);
        checksum(vec![1, 2, 3]);
        float_sum(vec![1.0, 2.0]);
        double_all(vec![1, 2]);
        longest(vec!["a".to_owned()]);
        let _ = checked_sub(1, 2);
        point_swap(Point { x: 1, y: 2 });
        point_dot(Point { x: 1, y: 2 }, Point { x: 3, y: 4 });
        scale(3, nat("5"));
        answer();
        answer_plus(nat("1"));
        fold_step(vec![1, 2, 3]);
        shouted_all(vec!["a".to_owned()]);
    };
    round();
    let live = inlean::__rt::live_objects();
    round();
    assert_eq!(inlean::__rt::live_objects(), live, "Lean objects left");
}

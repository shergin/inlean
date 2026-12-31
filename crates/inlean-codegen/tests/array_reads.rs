//! Reads of an array at a machine integer, `xs[i.toNat]!`, through `inlean_codegen::expand` with
//! real Lean: that Lean's compiler still writes them the way the generator looks for, so that the
//! array is read at the integer with no `Nat` made and no default loaded, and that the code
//! compiles and runs. `tests/emit.rs` checks the generator on IR written by hand.

use inlean_codegen::{expand, Failure, Options};

mod support;

fn code(snippet: &str) -> String {
    match expand(snippet, "m", "::inlean_runtime", &Options::default()) {
        Ok(expansion) => expansion.code,
        Err(Failure::Rejected(diagnostics)) => panic!("rejected: {diagnostics:#?}"),
        Err(Failure::Unavailable(e)) => panic!("Lean is not available: {e}"),
    }
}

/// The function of the block that Lean calls `name`.
fn body<'a>(code: &'a str, name: &str) -> &'a str {
    let start = code.find(&format!("pub unsafe fn l_{name}(")).unwrap_or_else(|| panic!("no {name} in:\n{code}"));
    &code[start..start + code[start..].find("\n    }\n").unwrap()]
}

const READS: &str = r#"structure Row where
  name : String
  n : UInt32
  deriving Inhabited

@[export at_u8] def atU8 (xs : Array UInt64) (i : UInt8) : UInt64 := xs[i.toNat]!
@[export at_u16] def atU16 (xs : Array UInt64) (i : UInt16) : UInt64 := xs[i.toNat]!
@[export at_u32] def atU32 (xs : Array UInt64) (i : UInt32) : UInt64 := xs[i.toNat]!
@[export at_u64] def atU64 (xs : Array UInt64) (i : UInt64) : UInt64 := xs[i.toNat]!
@[export at_usize] def atUSize (xs : Array UInt64) (i : USize) : UInt64 := xs[i.toNat]!

@[export word] def word (xs : Array String) (i : UInt64) : String := xs[i.toNat]!
@[export row] def row (xs : Array Row) (i : UInt64) : Row := xs[i.toNat]!
@[noinline] def lengths (xs : @& Array String) (i j : UInt64) : Nat := xs[i.toNat]!.length + xs[j.toNat]!.length
@[export both_lengths] def bothLengths (xs : Array String) (i j : UInt64) : Nat := lengths xs i j

def sumFrom (xs : Array UInt64) (i : UInt64) (acc : UInt64) : Nat → UInt64
  | 0 => acc
  | n + 1 => sumFrom xs (i + 1) (acc * 31 + xs[i.toNat]!) n
@[export sum_from] def sumFromExport (xs : Array UInt64) (i : UInt64) (n : Nat) : UInt64 := sumFrom xs i 0 n

@[export with_index] def withIndex (xs : Array String) (i : UInt64) : String × Nat := (xs[i.toNat]!, i.toNat)
@[export row_or] def rowOr (xs : Array Row) (i : UInt64) (b : Bool) : Row := if b then xs[i.toNat]! else default
"#;

#[test]
fn a_read_makes_no_nat() {
    let code = code(READS);
    for name in ["atU8", "atU16", "atU32", "atU64", "atUSize", "word", "row"] {
        let read = body(&code, name);
        assert!(read.contains("rt::array::array_get_at(x_1, x_2 as u64)"), "{read}");
        assert!(!read.contains("_to_nat") && !read.contains("= l_"), "a `Nat` or a default:\n{read}");
    }
    // An array that is lent, and an element that is only looked at.
    let lengths = body(&code, "lengths");
    assert!(lengths.contains("array_get_borrowed_at(x_1, x_2 as u64)") && lengths.contains("array_get_borrowed_at(x_1, x_3 as u64)"), "{lengths}");
    assert!(!lengths.contains("_to_nat") && !lengths.contains("= l_"), "{lengths}");
    // In a loop, whose index is another integer in each turn.
    let sum = body(&code, "sumFrom");
    assert!(sum.contains("continue 'start") && sum.contains("array_get_borrowed_at(x_1, x_2 as u64)"), "{sum}");
    assert!(!sum.contains("uint64_to_nat"), "{sum}");
    // The `Nat` is in the result as well.
    let with_index = body(&code, "withIndex");
    assert!(with_index.contains("rt::nat::uint64_to_nat(x_2)") && with_index.contains("rt::array::array_get(rt::box_(0), x_1, "), "{with_index}");
    // The default is the result of the other branch.
    let row_or = body(&code, "rowOr");
    assert_eq!(row_or.matches("= l_instInhabitedRow_default()").count(), 1, "{row_or}");
}

/// In range the element, and outside the array a panic whatever the index, also one that a `Nat`
/// in the pointer bits cannot hold.
#[test]
fn the_reads_run() {
    support::run(
        &code(READS),
        r#"
        use inlean_runtime::{live_objects, Nat};
        fn panics<T>(f: impl FnOnce() -> T) {
            let payload = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).err().expect("no panic");
            assert_eq!(payload.downcast_ref::<&str>(), Some(&"inlean: index out of bounds"));
        }
        let numbers: Vec<u64> = (0..300).map(|i| u64::MAX - i * i).collect();
        let words: Vec<String> = (0..5).map(|i| "é".repeat(i)).collect();
        let rows: Vec<Row> = words.iter().map(|w| Row { name: w.clone(), n: w.len() as u32 }).collect();
        let none = Row { name: String::new(), n: 0 };
        let round = || {
            for i in [0u8, 1, 200, 255] {
                let expected = numbers[i as usize];
                assert_eq!(at_u8(&numbers, i), expected);
                assert_eq!(at_u16(&numbers, i as u16), expected);
                assert_eq!(at_u32(&numbers, i as u32), expected);
                assert_eq!(at_u64(&numbers, i as u64), expected);
                assert_eq!(at_usize(&numbers, i as usize), expected);
            }
            assert_eq!(at_u16(&numbers, 299), numbers[299]);
            for i in 0..5 {
                assert_eq!(word(&words, i as u64), words[i]);
                assert_eq!(row(&rows, i as u64), rows[i]);
                assert_eq!(row_or(&rows, i as u64, true), rows[i]);
                assert_eq!(both_lengths(&words, i as u64, 4), Nat::from(i as u64 + 4));
                assert_eq!(with_index(&words, i as u64), (words[i].clone(), Nat::from(i as u64)));
            }
            assert_eq!(row_or(&rows, u64::MAX, false), none);
            let sum = |xs: &[u64]| xs.iter().fold(0u64, |acc, x| acc.wrapping_mul(31).wrapping_add(*x));
            assert_eq!(sum_from(&numbers, 0, 300u32), sum(&numbers));
            assert_eq!(sum_from(&numbers, 7, 2u32), sum(&numbers[7..9]));
        };
        round();
        let start = live_objects();
        round();
        assert_eq!(live_objects(), start);

        panics(|| at_u8(&numbers[..255], 255));
        panics(|| at_u16(&numbers, 300));
        panics(|| at_u32(&numbers, u32::MAX));
        for i in [300, 1 << 32, (1 << 63) - 1, 1 << 63, (1 << 63) + 1, u64::MAX] {
            panics(|| at_u64(&numbers, i));
            panics(|| at_usize(&numbers, i as usize));
            panics(|| word(&words, i));
            panics(|| row(&rows, i));
            panics(|| both_lengths(&words, 0, i));
            panics(|| both_lengths(&words, i, 0));
            panics(|| with_index(&words, i));
            panics(|| row_or(&rows, i, true));
            panics(|| sum_from(&numbers, i, 1u8));
        }
        panics(|| sum_from(&numbers, 299, 2u8));
        panics(|| word(Vec::<String>::new(), 0));
        "#,
    );
}

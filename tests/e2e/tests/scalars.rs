//! Types Lean passes as scalars cross as those scalars, with no object: an enumeration (a
//! `u8`) and a single-constructor inductive type of one `UInt32` field (a `u32`), as
//! parameters, results, structure fields, array elements and inside `Option`, and the
//! enumeration as a map key. Results are checked against Lean, with a leak check per call.

use inlean::__rt::{codec, Codec};
use inlean::Nat;
use inlean_e2e::scalars::*;
use std::collections::HashMap;
use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::Command;

/// Compiles only if `C` passes its values as `R`.
fn repr_is<C: Codec, R>()
where
    C: Codec<Repr = R>,
{
}

#[test]
fn the_codecs_are_scalars() {
    repr_is::<__SuitCodec, u8>();
    repr_is::<__WrapCodec, u32>();
    // A value is the scalar itself, and making one creates no object.
    let start = inlean::__rt::live_objects();
    assert_eq!(__SuitCodec::into_lean(Suit::Clubs).into_raw(), 2u8);
    assert_eq!(__WrapCodec::to_lean(&Wrap::Mk { x: 77 }).into_raw(), 77u32);
    assert_eq!(__WrapCodec::from_lean(inlean::__rt::Value::from_scalar(5)), Wrap::Mk { x: 5 });
    assert_eq!(__SuitCodec::from_lean(inlean::__rt::Value::from_scalar(3)), Suit::Diamonds);
    assert_eq!(inlean::__rt::live_objects(), start);
    // Inside an option or an array, Lean boxes them, and they come back unchanged.
    let wraps = vec![Wrap::Mk { x: 0 }, Wrap::Mk { x: u32::MAX }];
    assert_eq!(codec::Array::<__WrapCodec>::from_lean(codec::Array::<__WrapCodec>::to_lean(&wraps)), wraps);
    let suit = Some(Suit::Spades);
    assert_eq!(codec::Option::<__SuitCodec>::from_lean(codec::Option::<__SuitCodec>::into_lean(suit.clone())), suit);
    assert_eq!(inlean::__rt::live_objects(), start);
}

fn no_leaks<T>(what: &str, f: impl Fn() -> T) -> T {
    f();
    let start = inlean::__rt::live_objects();
    let out = f();
    assert_eq!(inlean::__rt::live_objects() - start, 0, "{what} leaked");
    out
}

const SUITS: [Suit; 4] = [Suit::Hearts, Suit::Spades, Suit::Clubs, Suit::Diamonds];

fn code(s: &Suit) -> usize {
    SUITS.iter().position(|t| t == s).unwrap()
}

fn lean_suit(s: &Suit) -> &'static str {
    ["Suit.hearts", "Suit.spades", "Suit.clubs", "Suit.diamonds"][code(s)]
}

fn show_suits(xs: &[Suit]) -> String {
    format!("[{}]", xs.iter().map(|s| code(s).to_string()).collect::<Vec<_>>().join(","))
}

fn show_card(c: &Card) -> String {
    let Wrap::Mk { x } = c.wrap;
    format!("{}/{}/{}/{x}", code(&c.suit), c.rank, c.name)
}

fn show_wraps(ws: &[Wrap]) -> String {
    format!("[{}]", ws.iter().map(|Wrap::Mk { x }| x.to_string()).collect::<Vec<_>>().join(","))
}

fn show_option<T>(o: &Option<T>, f: impl Fn(&T) -> String) -> String {
    o.as_ref().map_or("none".to_owned(), f)
}

fn show_counts(m: &HashMap<Suit, Nat>) -> String {
    let mut entries: Vec<String> = m.iter().map(|(s, n)| format!("{}={n}", code(s))).collect();
    entries.sort();
    entries.join(",")
}

const PRELUDE: &str = r#"
def showSuits (xs : Array Suit) : String := "[" ++ ",".intercalate (xs.toList.map Suit.show) ++ "]"
def showWraps (xs : Array Wrap) : String := "[" ++ ",".intercalate (xs.toList.map (fun w => toString w.val)) ++ "]"
def showOpt {α : Type} (f : α → String) : Option α → String | some x => f x | none => "none"
def showCounts (m : Std.HashMap Suit Nat) : String :=
  ",".intercalate ((m.toList.map (fun p => p.1.show ++ "=" ++ toString p.2)).mergeSort (· ≤ ·))
"#;

fn lean_binary() -> PathBuf {
    let toolchain = match std::env::var_os("INLEAN_LEAN_TOOLCHAIN") {
        Some(dir) => PathBuf::from(dir),
        None => inlean_codegen::lean::toolchain()
            .unwrap_or_else(|e| panic!("no Lean toolchain: INLEAN_LEAN_TOOLCHAIN is not set, and inlean-codegen has none: {e}")),
    };
    toolchain.join("bin").join("lean")
}

/// What Lean prints for each expression, evaluated after `lean/scalars.lean`.
fn lean_eval(exprs: &[String]) -> Vec<String> {
    let mut source = std::fs::read_to_string(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lean/scalars.lean")).unwrap();
    source.push_str(PRELUDE);
    for e in exprs {
        let _ = writeln!(source, "#eval IO.println (\"@@\\n\" ++ ({e}))");
    }
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("scalars-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("Oracle.lean");
    std::fs::write(&file, &source).unwrap();
    let output = Command::new(lean_binary()).arg(&file).output().expect("cannot run lean");
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    assert!(output.status.success(), "lean failed on {}:\n{stdout}", file.display());
    let _ = std::fs::remove_dir_all(&dir);
    stdout.split("@@\n").skip(1).map(|s| s.trim_end_matches('\n').to_owned()).collect()
}

#[test]
fn scalar_types_agree_with_lean_without_leaks() {
    let mut exprs: Vec<String> = Vec::new();
    let mut rust: Vec<Box<dyn Fn() -> String>> = Vec::new();
    let mut case = |lean: String, f: Box<dyn Fn() -> String>| {
        exprs.push(lean);
        rust.push(f);
    };
    // The enumeration as a parameter and a result, by value and by reference.
    for s in SUITS {
        let t = s.clone();
        case(format!("(next {}).show", lean_suit(&s)), Box::new(move || {
            let by_value = sc_next(t.clone());
            assert_eq!(by_value, sc_next(&t));
            code(&by_value).to_string()
        }));
        for u in SUITS {
            let (a, b) = (s.clone(), u.clone());
            case(format!("toString (code {} {})", lean_suit(&s), lean_suit(&u)), Box::new(move || sc_code(&a, b.clone()).to_string()));
        }
    }
    for n in [0u64, 1, 2, 3, 4, 1 << 40, u64::MAX] {
        case(format!("(ofNat {n}).show"), Box::new(move || code(&sc_of_nat(n)).to_string()));
    }
    // In an array, in an option and as a map key.
    for len in [0usize, 1, 9] {
        let xs: Vec<Suit> = (0..len).map(|i| SUITS[(i * 7) % 4].clone()).collect();
        let lean_xs = format!("#[{}]", xs.iter().map(lean_suit).collect::<Vec<_>>().join(", "));
        let x2 = xs.clone();
        case(format!("showSuits (suits {lean_xs})"), Box::new(move || {
            let by_value = sc_suits(x2.clone());
            assert_eq!(by_value, sc_suits(&x2));
            show_suits(&by_value)
        }));
        let x2 = xs.clone();
        case(format!("showCounts (counts {lean_xs})"), Box::new(move || show_counts(&sc_counts(&x2))));
        let m: HashMap<Suit, Nat> = xs.iter().enumerate().map(|(i, s)| (s.clone(), Nat::from(i as u64 * 1000))).collect();
        let lean_m = format!(
            "(Std.HashMap.ofList [{}])",
            m.iter().map(|(s, n)| format!("({}, {n})", lean_suit(s))).collect::<Vec<_>>().join(", ")
        );
        case(format!("toString (countMap {lean_m})"), Box::new(move || {
            let by_value = sc_count_map(m.clone());
            assert_eq!(by_value, sc_count_map(&m));
            by_value.to_string()
        }));
    }
    for o in [None, Some(Suit::Hearts), Some(Suit::Diamonds)] {
        let lean_o = o.as_ref().map_or("none".to_owned(), |s| format!("(some {})", lean_suit(s)));
        case(format!("showOpt Suit.show (maybeSuit {lean_o})"), Box::new(move || {
            show_option(&sc_maybe_suit(o.clone()), |s| code(s).to_string())
        }));
    }
    // A structure with both as fields.
    for (i, s) in SUITS.iter().enumerate() {
        let c = Card { suit: s.clone(), rank: (i as u8).wrapping_mul(100), name: format!("c{i}é"), wrap: Wrap::Mk { x: u32::MAX - i as u32 } };
        let lean_c = format!("{{ suit := {}, rank := {}, name := {:?}, wrap := .mk {} }}", lean_suit(s), c.rank, c.name, u32::MAX - i as u32);
        case(format!("(card {lean_c}).show"), Box::new(move || {
            let by_value = sc_card(c.clone());
            assert_eq!(by_value, sc_card(&c));
            show_card(&by_value)
        }));
    }
    // The single-constructor inductive type as a parameter, a result, an array element and
    // inside an option.
    for x in [0u32, 1, 0xffff, u32::MAX] {
        case(format!("toString (wrap {x}).val"), Box::new(move || {
            let Wrap::Mk { x } = sc_wrap(x);
            x.to_string()
        }));
        case(format!("toString (unwrap (.mk {x}))"), Box::new(move || {
            let w = Wrap::Mk { x };
            assert_eq!(sc_unwrap(w.clone()), sc_unwrap(&w));
            sc_unwrap(w).to_string()
        }));
        case(format!("showOpt (fun w => toString w.val) (maybeWrap (some (.mk {x})))"), Box::new(move || {
            show_option(&sc_maybe_wrap(Some(Wrap::Mk { x })), |Wrap::Mk { x }| x.to_string())
        }));
    }
    case("showOpt (fun w => toString w.val) (maybeWrap none)".to_owned(), Box::new(|| show_option(&sc_maybe_wrap(None), |_| "some".to_owned())));
    for len in [0u32, 1, 6] {
        let ws: Vec<Wrap> = (0..len).map(|i| Wrap::Mk { x: u32::MAX - i * 3 }).collect();
        let lean_ws = format!("#[{}]", ws.iter().map(|Wrap::Mk { x }| format!(".mk {x}")).collect::<Vec<_>>().join(", "));
        case(format!("showWraps (wraps {lean_ws})"), Box::new(move || {
            let by_value = sc_wraps(ws.clone());
            assert_eq!(by_value, sc_wraps(&ws[..]));
            show_wraps(&by_value)
        }));
    }
    let lean = lean_eval(&exprs);
    assert_eq!(lean.len(), exprs.len());
    for ((expr, lean), rust) in exprs.iter().zip(&lean).zip(&rust) {
        assert_eq!(&no_leaks(expr, rust), lean, "{expr}");
    }
}

//! Strings and byte arrays move through Lean at every depth, and every form of `Pass` is
//! accepted, with a leak check per call.
//!
//! The functions of `lean/moves.lean` mostly return their argument unchanged. A value passed
//! by value then comes back in the same buffers: it moved into Lean, Lean held the only
//! reference, and it moved back out. A value passed by reference is copied into Lean, so the
//! result has buffers of its own and the caller keeps its value. The functions that change
//! their argument are checked against Lean itself.

use inlean_e2e::moves::*;
use std::borrow::Cow;
use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::Command;
use std::rc::Rc;
use std::sync::Arc;

/// Runs `f` twice and checks that the second run leaves the number of live objects unchanged
/// (the first may create constants that live forever).
fn no_leaks<T>(what: &str, f: impl Fn() -> T) -> T {
    f();
    let start = inlean::__rt::live_objects();
    let out = f();
    assert_eq!(inlean::__rt::live_objects() - start, 0, "{what} leaked");
    out
}

fn words(n: usize, seed: usize) -> Vec<String> {
    (0..n).map(|i| format!("word-{seed}-{i}-é🦀").repeat(1 + i % 3)).collect()
}

fn addresses(xs: &[String]) -> Vec<*const u8> {
    xs.iter().map(|s| s.as_ptr()).collect()
}

/// The buffers of `after` are those whose addresses `before` recorded.
fn assert_same_buffers(what: &str, before: &[*const u8], after: &[String]) {
    assert_eq!(before, addresses(after).as_slice(), "{what}: the buffers were copied");
}

fn assert_new_buffers(what: &str, mine: &[String], back: &[String]) {
    assert_eq!(mine, back, "{what}");
    for (a, b) in mine.iter().zip(back) {
        if !a.is_empty() {
            assert_ne!(a.as_ptr(), b.as_ptr(), "{what}: a copy shares the caller's buffer");
        }
    }
}

#[test]
fn array_of_strings_moves_both_ways() {
    for n in [0usize, 1, 5, 200] {
        let xs = words(n, 1);
        let before = addresses(&xs);
        let back = mv_strings(xs);
        assert_same_buffers("Array String by value", &before, &back);
        // By reference the caller keeps its strings, and the result is a copy.
        let back2 = mv_strings(&back);
        assert_new_buffers("Array String by reference", &back, &back2);
        assert_same_buffers("Array String kept by the caller", &before, &back);
        no_leaks("mv_strings", || mv_strings(words(n, 2)));
        no_leaks("mv_strings by reference", || mv_strings(&back));
    }
}

#[test]
fn nested_arrays_and_lists_move_both_ways() {
    let xss: Vec<Vec<String>> = (0..6).map(|i| words(i, i)).collect();
    let before: Vec<Vec<*const u8>> = xss.iter().map(|xs| addresses(xs)).collect();
    let back = mv_nested(xss);
    for (b, xs) in before.iter().zip(&back) {
        assert_same_buffers("Array (Array String)", b, xs);
    }
    let copy = mv_nested(&back);
    for (a, b) in back.iter().zip(&copy) {
        assert_new_buffers("Array (Array String) by reference", a, b);
    }
    no_leaks("mv_nested", || mv_nested(&back));
    no_leaks("mv_nested by value", || mv_nested(back.clone()));

    let xs = words(50, 3);
    let before = addresses(&xs);
    let back = mv_list(xs);
    assert_same_buffers("List String", &before, &back);
    assert_new_buffers("List String by reference", &back, &mv_list(&back));
    no_leaks("mv_list", || mv_list(&back));

    let blobs: Vec<Vec<u8>> = (0..20).map(|i| vec![i as u8; 10 + i]).collect();
    let before: Vec<*const u8> = blobs.iter().map(|b| b.as_ptr()).collect();
    let back = mv_list_bytes(blobs);
    assert_eq!(before, back.iter().map(|b| b.as_ptr()).collect::<Vec<_>>(), "List ByteArray: the buffers were copied");
    let copy = mv_list_bytes(&back);
    assert_eq!(copy, back);
    assert!(copy.iter().zip(&back).all(|(a, b)| a.as_ptr() != b.as_ptr()));
    no_leaks("mv_list_bytes", || mv_list_bytes(&back));
}

#[test]
fn option_pair_and_except_move_both_ways() {
    let s = "optional".repeat(10);
    let at = s.as_ptr();
    let back = mv_option(Some(s)).unwrap();
    assert_eq!(back.as_ptr(), at, "Option String: copied");
    let copy = mv_option(&Some(back.clone())).unwrap();
    assert_eq!(copy, back);
    assert_eq!(mv_option(None), None);
    no_leaks("mv_option", || mv_option(Some(back.clone())));

    let (s, b) = ("first".repeat(9), vec![3u8; 77]);
    let (sa, ba) = (s.as_ptr(), b.as_ptr());
    let (s2, b2) = mv_pair((s, b));
    assert_eq!((s2.as_ptr(), b2.as_ptr()), (sa, ba), "String × ByteArray: copied");
    let mine = (s2, b2);
    let (s3, b3) = mv_pair(&mine);
    assert_eq!((&s3, &b3), (&mine.0, &mine.1));
    assert_ne!(s3.as_ptr(), mine.0.as_ptr());
    assert_ne!(b3.as_ptr(), mine.1.as_ptr());
    no_leaks("mv_pair", || mv_pair(&mine));

    let b = vec![9u8; 300];
    let at = b.as_ptr();
    let back = mv_except(Ok(b)).unwrap();
    assert_eq!(back.as_ptr(), at, "Except ok: copied");
    let e = "error text".repeat(5);
    let at = e.as_ptr();
    let back_err = mv_except(Err(e)).unwrap_err();
    assert_eq!(back_err.as_ptr(), at, "Except error: copied");
    let mine: Result<Vec<u8>, String> = Err(back_err);
    let copy = mv_except(&mine);
    assert_eq!(copy, mine);
    assert_ne!(copy.as_ref().unwrap_err().as_ptr(), mine.as_ref().unwrap_err().as_ptr());
    no_leaks("mv_except", || {
        let _ = (mv_except(&mine), mv_except(Ok(back.clone())));
    });
}

fn bag(seed: usize) -> Bag {
    Bag {
        name: format!("bag {seed} ü").repeat(3),
        data: (0..100 + seed).map(|i| i as u8).collect(),
        tags: words(seed % 5, seed),
        count: seed as u32,
        note: if seed % 2 == 0 { Some(format!("note {seed}")) } else { None },
    }
}

/// The addresses of every buffer a bag owns.
fn bag_buffers(b: &Bag) -> Vec<*const u8> {
    let mut out = vec![b.name.as_ptr(), b.data.as_ptr()];
    out.extend(addresses(&b.tags));
    out.extend(b.note.iter().map(|n| n.as_ptr()));
    out
}

#[test]
fn structure_fields_move_both_ways() {
    for seed in 0..6 {
        let b = bag(seed);
        let before = bag_buffers(&b);
        let back = mv_bag(b);
        assert_eq!(back, bag(seed));
        assert_eq!(bag_buffers(&back), before, "Bag {seed}: copied");
        let copy = mv_bag(&back);
        assert_eq!(copy, back);
        assert!(bag_buffers(&copy).iter().zip(bag_buffers(&back)).all(|(a, b)| *a != b), "a copy shares a buffer");
        no_leaks("mv_bag", || mv_bag(&back));
        no_leaks("mv_bag by value", || mv_bag(back.clone()));
    }
    // Structures inside an array.
    let bags: Vec<Bag> = (0..8).map(bag).collect();
    let before: Vec<Vec<*const u8>> = bags.iter().map(bag_buffers).collect();
    let back = mv_bags(bags);
    assert_eq!(back.iter().map(bag_buffers).collect::<Vec<_>>(), before, "Array Bag: copied");
    no_leaks("mv_bags", || mv_bags(&back));
}

#[test]
fn enum_variant_fields_move_both_ways() {
    let text = "variant".repeat(7);
    let at = text.as_ptr();
    match mv_item(Item::Text { s: text }) {
        Item::Text { s } => assert_eq!(s.as_ptr(), at, "Item.text: copied"),
        other => panic!("{other:?}"),
    }
    let (data, label) = (vec![1u8; 64], "label".repeat(4));
    let (da, la) = (data.as_ptr(), label.as_ptr());
    match mv_item(Item::Blob { data, label }) {
        Item::Blob { data, label } => assert_eq!((data.as_ptr(), label.as_ptr()), (da, la), "Item.blob: copied"),
        other => panic!("{other:?}"),
    }
    assert_eq!(mv_item(Item::Empty), Item::Empty);
    let mine = Item::Blob { data: vec![5; 9], label: "x".into() };
    let copy = mv_item(&mine);
    assert_eq!(copy, mine);
    if let (Item::Blob { data: a, .. }, Item::Blob { data: b, .. }) = (&copy, &mine) {
        assert_ne!(a.as_ptr(), b.as_ptr());
    }
    // Variants inside a list.
    let items: Vec<Item> = (0..30)
        .map(|i| match i % 3 {
            0 => Item::Text { s: format!("t{i}") },
            1 => Item::Blob { data: vec![i as u8; i], label: format!("l{i}") },
            _ => Item::Empty,
        })
        .collect();
    let before: Vec<*const u8> = items
        .iter()
        .map(|i| match i {
            Item::Text { s } => s.as_ptr(),
            Item::Blob { label, .. } => label.as_ptr(),
            Item::Empty => std::ptr::null(),
        })
        .collect();
    let back = mv_items(items);
    let after: Vec<*const u8> = back
        .iter()
        .map(|i| match i {
            Item::Text { s } => s.as_ptr(),
            Item::Blob { label, .. } => label.as_ptr(),
            Item::Empty => std::ptr::null(),
        })
        .collect();
    assert_eq!(before, after, "List Item: copied");
    no_leaks("mv_items", || mv_items(&back));
    no_leaks("mv_item", || (mv_item(&mine), mv_item(mine.clone())));
}

/// A string Lean holds twice in its result is two complete, separate Rust strings: one may
/// be the moved buffer, the other a copy of it.
#[test]
fn a_value_held_twice_comes_back_as_two_buffers() {
    for len in [0usize, 1, 100] {
        let s = "z".repeat(len);
        let both = mv_both(s.clone());
        assert_eq!((both.first.as_str(), both.second.as_str()), (s.as_str(), s.as_str()));
        if len > 0 {
            assert_ne!(both.first.as_ptr(), both.second.as_ptr());
        }
        let three = mv_thrice(s.as_str());
        assert_eq!(three, [s.clone(), s.clone(), s.clone()]);
        if len > 0 {
            let mut at = addresses(&three);
            at.sort();
            at.dedup();
            assert_eq!(at.len(), 3, "the copies share a buffer");
        }
        let b = vec![4u8; len];
        let (x, y) = mv_dup(b.clone());
        assert_eq!((&x, &y), (&b, &b));
        if len > 0 {
            assert_ne!(x.as_ptr(), y.as_ptr());
        }
        no_leaks("held twice", || (mv_both(s.clone()), mv_thrice(&s), mv_dup(&b)));
    }
}

/// Every form `Pass` takes, for a `String`, a `Vec` and a generated structure.
#[test]
fn every_form_of_pass_gives_the_same_result() {
    let s = String::from("héllo");
    let n = inlean::Nat::from(5u8);
    assert_eq!(mv_length(s.clone()), n);
    assert_eq!(mv_length(&s), n);
    assert_eq!(mv_length("héllo"), n);
    assert_eq!(mv_length(s.as_str()), n);
    assert_eq!(mv_length(Box::new(s.clone())), n);
    assert_eq!(mv_length(&Box::new(s.clone())), n);
    assert_eq!(mv_length(&Rc::new(s.clone())), n);
    assert_eq!(mv_length(&Arc::new(s.clone())), n);
    assert_eq!(mv_length(Cow::Borrowed("héllo")), n);
    assert_eq!(mv_length(Cow::<str>::Owned(s.clone())), n);
    assert_eq!(mv_length(Cow::Borrowed(&s)), n);
    assert_eq!(mv_length(Cow::<String>::Owned(s.clone())), n);

    let xs = vec!["ab".to_owned(), "cde".to_owned()];
    let five = inlean::Nat::from(5u8);
    let zero = inlean::Nat::from(0u8);
    assert_eq!(mv_total(xs.clone()), five);
    assert_eq!(mv_total(&xs), five);
    assert_eq!(mv_total(xs.as_slice()), five);
    assert_eq!(mv_total(&xs[..]), five);
    assert_eq!(mv_total(["ab".to_owned(), "cde".to_owned()]), five);
    assert_eq!(mv_total(&["ab".to_owned(), "cde".to_owned()]), five);
    assert_eq!(mv_total(Box::new(xs.clone())), five);
    assert_eq!(mv_total(&Box::new(xs.clone())), five);
    assert_eq!(mv_total(&Rc::new(xs.clone())), five);
    assert_eq!(mv_total(&Arc::new(xs.clone())), five);
    assert_eq!(mv_total(Cow::Borrowed(xs.as_slice())), five);
    assert_eq!(mv_total(Cow::<[String]>::Owned(xs.clone())), five);
    assert_eq!(mv_total(Cow::Borrowed(&xs)), five);
    assert_eq!(mv_total(&[]), zero);
    assert_eq!(mv_total([]), zero);
    assert_eq!(mv_total(vec![]), zero);
    assert_eq!(mv_total(Vec::new()), zero);

    // An array of scalars.
    assert_eq!(mv_sum([1u32, 2, 3]), 6);
    assert_eq!(mv_sum(&[u32::MAX, 1]), u32::MAX as u64 + 1);
    assert_eq!(mv_sum(&[]), 0);
    assert_eq!(mv_sum(vec![]), 0);
    assert_eq!(mv_sum(vec![7u32]), 7);
    assert_eq!(mv_sum(&vec![7u32][..]), 7);

    let b = bag(3);
    let size = mv_bag_size(&b);
    assert_eq!(size, inlean::Nat::from((b.name.chars().count() + b.data.len() + b.tags.len() + b.count as usize) as u64));
    assert_eq!(mv_bag_size(b.clone()), size);
    assert_eq!(mv_bag_size(Box::new(b.clone())), size);
    assert_eq!(mv_bag_size(&Box::new(b.clone())), size);
    assert_eq!(mv_bag_size(&Rc::new(b.clone())), size);
    assert_eq!(mv_bag_size(&Arc::new(b.clone())), size);
    assert_eq!(mv_bag_size(Cow::Borrowed(&b)), size);
    assert_eq!(mv_bag_size(Cow::<Bag>::Owned(b.clone())), size);

    no_leaks("forms", || {
        mv_length("x");
        mv_length(&Rc::new(s.clone()));
        mv_total(&[]);
        mv_total(["a".to_owned()]);
        mv_sum([1u32]);
        mv_bag_size(Box::new(b.clone()));
        mv_bag_size(&Box::new(b.clone()));
    });
}

// ---------------------------------------------------------------------------------------
// The functions that change their argument, against Lean
// ---------------------------------------------------------------------------------------

fn lean_binary() -> PathBuf {
    let toolchain = match std::env::var_os("INLEAN_LEAN_TOOLCHAIN") {
        Some(dir) => PathBuf::from(dir),
        None => inlean_codegen::lean::toolchain()
            .unwrap_or_else(|e| panic!("no Lean toolchain: INLEAN_LEAN_TOOLCHAIN is not set, and inlean-codegen has none: {e}")),
    };
    toolchain.join("bin").join("lean")
}

/// What Lean prints for each expression, evaluated after `lean/moves.lean`.
fn lean_eval(prelude: &str, exprs: &[String]) -> Vec<String> {
    let mut source = std::fs::read_to_string(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lean/moves.lean")).unwrap();
    source.push_str(prelude);
    for e in exprs {
        let _ = writeln!(source, "#eval IO.println (\"@@\\n\" ++ ({e}))");
    }
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("moves-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("Oracle.lean");
    std::fs::write(&file, &source).unwrap();
    let output = Command::new(lean_binary()).arg(&file).output().expect("cannot run lean");
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    assert!(output.status.success(), "lean failed on {}:\n{stdout}", file.display());
    let _ = std::fs::remove_dir_all(&dir);
    stdout.split("@@\n").skip(1).map(|s| s.trim_end_matches('\n').to_owned()).collect()
}

const PRELUDE: &str = r#"
def showS (xs : Array String) : String := "[" ++ ",".intercalate xs.toList ++ "]"
def showB (b : ByteArray) : String := "[" ++ ",".intercalate (b.toList.map toString) ++ "]"
def showBag (b : Bag) : String :=
  b.name ++ ";" ++ showB b.data ++ ";" ++ showS b.tags ++ ";" ++ toString b.count ++ ";" ++ (b.note.getD "none")
def showItem : Item → String
  | .text s => "text " ++ s
  | .blob d l => "blob " ++ showB d ++ " " ++ l
  | .empty => "empty"
"#;

fn show_s(xs: &[String]) -> String {
    format!("[{}]", xs.join(","))
}

fn show_b(b: &[u8]) -> String {
    format!("[{}]", b.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","))
}

fn show_bag(b: &Bag) -> String {
    format!("{};{};{};{};{}", b.name, show_b(&b.data), show_s(&b.tags), b.count, b.note.clone().unwrap_or_else(|| "none".into()))
}

fn show_item(i: &Item) -> String {
    match i {
        Item::Text { s } => format!("text {s}"),
        Item::Blob { data, label } => format!("blob {} {label}", show_b(data)),
        Item::Empty => "empty".to_owned(),
    }
}

fn lean_bag(b: &Bag) -> String {
    format!(
        "{{ name := {:?}, data := ⟨#[{}]⟩, tags := #[{}], count := {}, note := {} }}",
        b.name,
        b.data.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", "),
        b.tags.iter().map(|t| format!("{t:?}")).collect::<Vec<_>>().join(", "),
        b.count,
        b.note.as_ref().map_or("none".to_owned(), |n| format!("some {n:?}"))
    )
}

fn lean_item(i: &Item) -> String {
    match i {
        Item::Text { s } => format!("(Item.text {s:?})"),
        Item::Blob { data, label } => {
            format!("(Item.blob ⟨#[{}]⟩ {label:?})", data.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", "))
        }
        Item::Empty => "Item.empty".to_owned(),
    }
}

#[test]
fn changed_values_agree_with_lean() {
    let mut exprs = Vec::new();
    let mut rust: Vec<Box<dyn Fn() -> String>> = Vec::new();
    for n in [0usize, 1, 4] {
        let xs = words(n, 7);
        exprs.push(format!("showS (touchStrings #[{}])", xs.iter().map(|s| format!("{s:?}")).collect::<Vec<_>>().join(", ")));
        rust.push(Box::new(move || {
            let by_value = mv_touch_strings(xs.clone());
            assert_eq!(by_value, mv_touch_strings(&xs));
            show_s(&by_value)
        }));
    }
    for seed in [0usize, 1, 2, 5] {
        let b = bag(seed);
        exprs.push(format!("showBag (touchBag {})", lean_bag(&b)));
        rust.push(Box::new(move || {
            let by_value = mv_touch_bag(b.clone());
            assert_eq!(by_value, mv_touch_bag(&b));
            show_bag(&by_value)
        }));
    }
    for i in [Item::Text { s: "héllo".into() }, Item::Blob { data: vec![1, 2, 3], label: "lab".into() }, Item::Empty] {
        exprs.push(format!("showItem (touchItem {})", lean_item(&i)));
        rust.push(Box::new(move || {
            let by_value = mv_touch_item(i.clone());
            assert_eq!(by_value, mv_touch_item(&i));
            show_item(&by_value)
        }));
    }
    let lean = lean_eval(PRELUDE, &exprs);
    assert_eq!(lean.len(), exprs.len());
    for ((expr, lean), rust) in exprs.iter().zip(&lean).zip(&rust) {
        assert_eq!(&no_leaks(expr, rust), lean, "{expr}");
    }
}

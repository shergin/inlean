//! Rust definitions generated for the snippet's structures and inductive types: names,
//! shapes, boxing, the special representations, the rejections, and conversions that
//! round-trip through the runtime without leaks.

use inlean_codegen::emit::{emit, Unsupported};
use inlean_codegen::ir::Module;
use inlean_codegen::json::Json;

mod support;

/// Compiles and runs generated code with warnings as errors, except the two that macro
/// expansions do not report (checked separately in `definitions_compile_without_warnings`).
fn run(code: &str, main_body: &str) {
    let code = format!("{code}\n{ROUNDTRIP}");
    support::run_with(&code, main_body, &["-A", "unused_imports", "-A", "unused_parens"]);
}

/// Into a Lean object and back through the codec generated code names.
const ROUNDTRIP: &str = "
#[allow(unused_imports)]
use ::inlean_runtime::codec::{Array, Plain};
fn roundtrip<C: ::inlean_runtime::Codec>(value: &C::Rust) -> C::Rust {
    unsafe { C::from_lean(C::to_lean(value)) }
}
";

fn lean_ty(name: &str) -> String {
    match name {
        "PROOF" => r#"{"kind": "proof"}"#.to_owned(),
        _ => format!(r#"{{"kind": "const", "name": "{name}", "args": []}}"#),
    }
}

/// `Array <name>` as a Lean type.
fn array_of(name: &str) -> String {
    format!(r#"{{"kind": "const", "name": "Array", "args": [{}]}}"#, lean_ty(name))
}

/// A field: name, Lean type (JSON), layout (JSON).
fn field(name: &str, ty: &str, layout: &str) -> String {
    format!(r#"{{"name": "{name}", "type": {ty}, "pp": "{name}_ty", "layout": {layout}}}"#)
}

fn ctor(name: &str, cidx: u32, size: u32, usize: u32, ssize: u32, fields: &[String]) -> String {
    format!(
        r#"{{"name": "{name}", "ctor": [{cidx}, {size}, {usize}, {ssize}, "{name}"], "arity": {}, "fields": [{}]}}"#,
        fields.len(),
        fields.join(", ")
    )
}

fn type_def(name: &str, ir: &str, structure: bool, trivial: Option<u32>, ctors: &[String]) -> String {
    let trivial = trivial.map_or("null".to_owned(), |t| t.to_string());
    format!(
        r#"{{"name": "{name}", "ir": "{ir}", "structure": {structure}, "trivial": {trivial}, "doc": "", "ctors": [{}]}}"#,
        ctors.join(", ")
    )
}

/// An export `f (x : <ty>) : UInt32` whose IR takes a parameter of IR type `ir` and returns 0,
/// releasing the argument if it is an object.
fn consumer(ty: &str, ir: &str) -> (String, String) {
    let export = format!(
        r#"{{"decl": "f", "sym": "l_f", "export": "consume", "params": [{{"name": "x", "type": {}, "pp": "{ty}"}}], "ret": {}, "retPp": "UInt32", "doc": "", "line": 3, "col": 4, "endLine": 3, "endCol": 5}}"#,
        lean_ty(ty),
        lean_ty("UInt32")
    );
    let release = if matches!(ir, "obj" | "tobj") { r#"["dec", 1, 1, true, false], "# } else { "" };
    let decl = format!(
        r#"{{"name": "f", "sym": "l_f", "params": [[1, "{ir}", false]], "type": "u32", "body": [{release}["let", 2, "u32", ["num", "0"]], ["ret", 2]]}}"#
    );
    (export, decl)
}

fn module(types: &[String], exports: &[String], decls: &[String]) -> Module {
    let text = format!(r#"{{"types": [{}], "exports": [{}], "decls": [{}]}}"#, types.join(", "), exports.join(", "), decls.join(", "));
    let json = Json::parse(&text).unwrap_or_else(|e| panic!("bad test JSON: {e}\n{text}"));
    Module::from_json(&json).unwrap_or_else(|e| panic!("bad test IR: {e}\n{text}"))
}

fn module_using(types: &[String], ty: &str, ir: &str) -> Module {
    let (export, decl) = consumer(ty, ir);
    module(types, &[export], &[decl])
}

fn emit_ok(m: &Module) -> String {
    emit(m, "__m", "::inlean_runtime").unwrap_or_else(|e| panic!("emit failed: {e:?}"))
}

fn emit_err(m: &Module) -> Unsupported {
    match emit(m, "__m", "::inlean_runtime") {
        Ok(code) => panic!("emit should have failed, produced:\n{code}"),
        Err(mut errors) => {
            assert_eq!(errors.len(), 1, "{errors:?}");
            errors.remove(0)
        }
    }
}

fn object(i: u32) -> String {
    format!(r#"["object", {i}]"#)
}

fn scalar(offset: u32, ty: &str) -> String {
    format!(r#"["scalar", 0, {offset}, "{ty}"]"#)
}

/// `structure Geo.Point where xCoord : UInt32; label : String; isOn : Bool; weight : Float`
fn point() -> String {
    type_def(
        "Geo.Point",
        "obj",
        true,
        None,
        &[ctor(
            "Geo.Point.mk",
            0,
            1,
            0,
            13,
            &[
                field("xCoord", &lean_ty("UInt32"), &scalar(8, "u32")),
                field("label", &lean_ty("String"), &object(0)),
                field("isOn", &lean_ty("Bool"), &scalar(12, "u8")),
                field("weight", &lean_ty("Float"), &scalar(0, "f64")),
            ],
        )],
    )
}

#[test]
fn structure_becomes_struct_with_snake_case_fields() {
    let code = emit_ok(&module_using(&[point()], "Geo.Point", "obj"));
    assert!(code.contains("#[derive(Clone, Debug, PartialEq)]\npub struct Point {"), "{code}");
    for f in ["pub x_coord: u32,", "pub label: ::std::string::String,", "pub is_on: bool,", "pub weight: f64,"] {
        assert!(code.contains(f), "{f}\n{code}");
    }
    assert!(code.contains("pub fn consume(x: &Point) -> u32"), "{code}");
    run(
        &code,
        r#"
        use inlean_runtime::live_objects;
        let start = live_objects();
        let p = Point { x_coord: 0xdead_beef, label: "héllo".into(), is_on: true, weight: -2.5 };
        let back = roundtrip::<__PointCodec>(&p);
        assert_eq!(back, p);
        assert_eq!(consume(&p), 0);
        drop((p, back));
        assert_eq!(live_objects(), start);
        "#,
    );
}

/// `inductive Shape | circle (r : Float) | bigBox (w : UInt8) (tag : String) | none`
fn shape() -> String {
    type_def(
        "Shape",
        "obj",
        false,
        None,
        &[
            ctor("Shape.circle", 0, 0, 0, 8, &[field("r", &lean_ty("Float"), &scalar(0, "f64"))]),
            ctor(
                "Shape.big_box",
                1,
                1,
                0,
                1,
                &[field("w", &lean_ty("UInt8"), &scalar(0, "u8")), field("tagName", &lean_ty("String"), &object(0))],
            ),
            ctor("Shape.none", 2, 0, 0, 0, &[]),
        ],
    )
}

#[test]
fn inductive_becomes_enum_with_named_fields() {
    let code = emit_ok(&module_using(&[shape()], "Shape", "obj"));
    assert!(code.contains("pub enum Shape {"), "{code}");
    assert!(code.contains("Circle { r: f64 },"), "{code}");
    assert!(code.contains("BigBox { w: u8, tag_name: ::std::string::String },"), "{code}");
    assert!(code.contains("    None,"), "{code}");
    run(
        &code,
        r#"
        use inlean_runtime::live_objects;
        let start = live_objects();
        for s in [Shape::Circle { r: 1.5 }, Shape::BigBox { w: 255, tag_name: "日本".into() }, Shape::None] {
            let back = roundtrip::<__ShapeCodec>(&s);
            assert_eq!(back, s);
        }
        assert_eq!(live_objects(), start);
        "#,
    );
}

/// `inductive MyList | nil | cons (head : Nat) (tail : MyList)` and
/// `inductive Rose | rose (kids : Array Rose) (best : Option Rose)`.
#[test]
fn recursive_fields_are_boxed_unless_in_a_vec() {
    let list = type_def(
        "MyList",
        "obj",
        false,
        None,
        &[
            ctor("MyList.nil", 0, 0, 0, 0, &[]),
            ctor("MyList.cons", 1, 2, 0, 0, &[field("head", &lean_ty("Nat"), &object(0)), field("tail", &lean_ty("MyList"), &object(1))]),
        ],
    );
    let option_rose = format!(r#"{{"kind": "const", "name": "Option", "args": [{}]}}"#, lean_ty("Rose"));
    let rose = type_def(
        "Rose",
        "obj",
        false,
        None,
        &[ctor("Rose.rose", 0, 2, 0, 0, &[field("kids", &array_of("Rose"), &object(0)), field("best", &option_rose, &object(1))])],
    );
    let code = emit_ok(&module_using(&[list, rose], "MyList", "obj"));
    assert!(code.contains("Cons { head: ::inlean_runtime::Nat, tail: ::std::boxed::Box<MyList> }"), "{code}");
    assert!(code.contains("kids: ::std::vec::Vec<Rose>"), "{code}");
    assert!(code.contains("best: ::core::option::Option<::std::boxed::Box<Rose>>"), "{code}");
    run(
        &code,
        r#"
        use inlean_runtime::{live_objects, Nat};
        let start = live_objects();
        let mut l = MyList::Nil;
        for i in 0..1000u32 {
            l = MyList::Cons { head: Nat::from(i), tail: Box::new(l) };
        }
        let back = roundtrip::<__MyListCodec>(&l);
        assert_eq!(back, l);
        let r = Rose::Rose { kids: vec![Rose::Rose { kids: vec![], best: None }], best: Some(Box::new(Rose::Rose { kids: vec![], best: None })) };
        let back = roundtrip::<__RoseCodec>(&r);
        assert_eq!(back, r);
        drop((l, back, r));
        assert_eq!(live_objects(), start);
        "#,
    );
}

/// `structure Cents where amount : UInt64` is passed as a bare `u64`.
#[test]
fn trivial_structure_is_its_field() {
    let cents = type_def("Cents", "obj", true, Some(0), &[ctor("Cents.mk", 0, 0, 0, 8, &[field("amount", &lean_ty("UInt64"), &scalar(0, "u64"))])]);
    let code = emit_ok(&module_using(&[cents], "Cents", "u64"));
    assert!(code.contains("pub struct Cents {\n    pub amount: u64,\n}"), "{code}");
    assert!(code.contains("unbox_uint64(lean_0)"), "{code}");
    run(
        &code,
        r#"
        use inlean_runtime::live_objects;
        let start = live_objects();
        assert_eq!(consume(&Cents { amount: u64::MAX }), 0);
        let back = roundtrip::<__CentsCodec>(&Cents { amount: 7 });
        assert_eq!(back.amount, 7);
        assert_eq!(live_objects(), start);
        "#,
    );
}

/// `inductive Color | red | green | blue` is a `u8`.
#[test]
fn enum_like_type_is_a_small_integer() {
    let color = type_def(
        "Color",
        "u8",
        false,
        None,
        &[ctor("Color.red", 0, 0, 0, 0, &[]), ctor("Color.green", 1, 0, 0, 0, &[]), ctor("Color.blue", 2, 0, 0, 0, &[])],
    );
    let code = emit_ok(&module_using(&[color], "Color", "u8"));
    assert!(code.contains("pub enum Color {\n    Red,\n    Green,\n    Blue,\n}"), "{code}");
    assert!(code.contains("(::inlean_runtime::unbox(lean_0) as u8)"), "{code}");
    run(
        &code,
        r#"
        
        for c in [Color::Red, Color::Green, Color::Blue] {
            assert_eq!(roundtrip::<__ColorCodec>(&c), c);
            assert_eq!(consume(&c), 0);
        }
        "#,
    );
}

#[test]
fn rejects_proof_field() {
    let pos = type_def(
        "Pos",
        "obj",
        true,
        None,
        &[ctor(
            "Pos.mk",
            0,
            1,
            0,
            0,
            &[field("n", &lean_ty("Nat"), &object(0)), r#"{"name": "h", "type": {"kind": "proof"}, "pp": "n > 0", "layout": ["erased"]}"#.to_owned()],
        )],
    );
    let e = emit_err(&module_using(&[pos], "Pos", "obj"));
    assert_eq!(e.decl, "f");
    assert_eq!(e.range, ((3, 4), (3, 5)), "reported at the first export's name");
    assert_eq!(
        e.message,
        "cannot be exported: the type `Pos` has a proof as a field (`h : n > 0`), which a Rust value cannot carry"
    );
}

#[test]
fn rejects_field_of_unsupported_type() {
    let t = type_def("Wrap", "obj", true, None, &[ctor("Wrap.mk", 0, 2, 0, 0, &[field("i", &lean_ty("Thunk"), &object(0)), field("j", &lean_ty("Nat"), &object(1))])]);
    let e = emit_err(&module_using(&[t], "Wrap", "obj"));
    assert!(e.message.starts_with("cannot be exported: the type `Wrap` has a field `i : i_ty`, a type that cannot cross into Rust yet"), "{}", e.message);
}

#[test]
fn rejects_field_without_a_rust_counterpart() {
    let t = type_def(
        "Odd",
        "obj",
        true,
        None,
        &[ctor("Odd.mk", 0, 1, 0, 0, &[field("x", &lean_ty("Nat"), &object(0)), field("y", &lean_ty("Nat"), r#"["somethingElse"]"#)])],
    );
    let e = emit_err(&module_using(&[t], "Odd", "obj"));
    assert!(e.message.contains("has a field (`y : y_ty`) that has no Rust counterpart"), "{}", e.message);
}

#[test]
fn rejects_two_types_with_the_same_rust_name() {
    let a = type_def("A.Point", "obj", true, None, &[ctor("A.Point.mk", 0, 1, 0, 0, &[field("x", &lean_ty("Nat"), &object(0))])]);
    let b = type_def("B.Point", "obj", true, None, &[ctor("B.Point.mk", 0, 1, 0, 0, &[field("x", &lean_ty("Nat"), &object(0))])]);
    let e = emit_err(&module_using(&[a, b], "A.Point", "obj"));
    assert_eq!(e.message, "cannot be exported: two types of the block would both be the Rust type `Point`");
    // Names that differ only by case conversion collide too: `my_type` and `MyType`.
    let a = type_def("my_type", "obj", true, None, &[ctor("my_type.mk", 0, 1, 0, 0, &[field("x", &lean_ty("Nat"), &object(0))])]);
    let b = type_def("MyType", "obj", true, None, &[ctor("MyType.mk", 0, 1, 0, 0, &[field("x", &lean_ty("Nat"), &object(0))])]);
    let e = emit_err(&module_using(&[a, b], "MyType", "obj"));
    assert!(e.message.contains("both be the Rust type `MyType`"), "{}", e.message);
}

#[test]
fn rejects_names_that_are_not_rust_identifiers() {
    // A type named like a keyword after conversion, and a constructor that is one.
    let t = type_def("Self", "obj", true, None, &[ctor("Self.mk", 0, 1, 0, 0, &[field("x", &lean_ty("Nat"), &object(0))])]);
    let e = emit_err(&module_using(&[t], "Self", "obj"));
    assert!(e.message.contains("cannot be a Rust type name"), "{}", e.message);
}

#[test]
fn field_names_that_are_keywords_are_renamed() {
    let t = type_def(
        "Kw",
        "obj",
        true,
        None,
        &[ctor("Kw.mk", 0, 2, 0, 0, &[field("type", &lean_ty("Nat"), &object(0)), field("match", &lean_ty("Nat"), &object(1))])],
    );
    let code = emit_ok(&module_using(&[t], "Kw", "obj"));
    assert!(code.contains("pub field0: ::inlean_runtime::Nat") && code.contains("pub field1: ::inlean_runtime::Nat"), "{code}");
}

/// The definitions and wrappers live outside the generated module's `#[allow]`, so they must
/// not warn on their own. (Inside a macro expansion rustc does not report these lints.)
#[test]
fn definitions_compile_without_warnings() {
    let code = emit_ok(&module_using(&[point()], "Geo.Point", "obj"));
    support::run_with(&code, "let _ = consume(&Point { x_coord: 1, label: String::new(), is_on: false, weight: 0.0 });", &["-A", "unused_imports"]);
}

fn param(i: u32) -> String {
    format!(r#"{{"kind": "param", "index": {i}}}"#)
}

/// A type definition with type parameters.
fn generic_def(name: &str, params: &[&str], ir: &str, structure: bool, trivial: Option<u32>, ctors: &[String]) -> String {
    let def = type_def(name, ir, structure, trivial, ctors);
    let params: Vec<String> = params.iter().map(|p| format!("\"{p}\"")).collect();
    def.replacen('{', &format!(r#"{{"params": [{}], "#, params.join(", ")), 1)
}

/// `Pair UInt32 String` as a Lean type.
fn pair_ty(a: &str, b: &str) -> String {
    format!(r#"{{"kind": "const", "name": "Pair", "args": [{}, {}]}}"#, lean_ty(a), lean_ty(b))
}

/// `structure Pair (α β : Type) where fst : α; snd : β; tag : UInt8`, used as `Pair UInt32 String`.
#[test]
fn generic_structure_becomes_generic_struct() {
    let pair = generic_def(
        "Pair",
        &["α", "β"],
        "obj",
        true,
        None,
        &[ctor(
            "Pair.mk",
            0,
            2,
            0,
            1,
            &[field("fst", &param(0), &object(0)), field("snd", &param(1), &object(1)), field("tag", &lean_ty("UInt8"), &scalar(0, "u8"))],
        )],
    );
    let export = format!(
        r#"{{"decl": "f", "sym": "l_f", "export": "consume", "params": [{{"name": "x", "type": {}, "pp": "Pair UInt32 String"}}], "ret": {}, "retPp": "UInt32", "doc": ""}}"#,
        pair_ty("UInt32", "String"),
        lean_ty("UInt32")
    );
    let decl = r#"{"name": "f", "sym": "l_f", "params": [[1, "obj", false]], "type": "u32", "body": [["dec", 1, 1, true, false], ["let", 2, "u32", ["num", "0"]], ["ret", 2]]}"#;
    let code = emit_ok(&module(&[pair], &[export], &[decl.to_owned()]));
    assert!(code.contains("pub struct Pair<T0, T1> {"), "{code}");
    assert!(code.contains("pub fst: T0,") && code.contains("pub snd: T1,") && code.contains("pub tag: u8,"), "{code}");
    // The conversion is a codec generic in the codecs of the type arguments.
    assert!(code.contains("pub struct __PairCodec<C0, C1>"), "{code}");
    assert!(code.contains("impl<C0: ::inlean_runtime::Codec, C1: ::inlean_runtime::Codec> ::inlean_runtime::Codec for __PairCodec<C0, C1>"), "{code}");
    assert!(code.contains("pub fn consume(x: &Pair<u32, ::std::string::String>) -> u32"), "{code}");
    run(
        &code,
        r#"
        use inlean_runtime::live_objects;
        let start = live_objects();
        // The parameter fields hold boxed values whatever the argument.
        let p = Pair { fst: u64::MAX, snd: 2.5f64, tag: 7 };
        assert_eq!(roundtrip::<__PairCodec<Plain<u64>, Plain<f64>>>(&p), p);
        let q = Pair { fst: "x".to_owned(), snd: Pair { fst: 1u8, snd: vec![1u32], tag: 2 }, tag: 3 };
        assert_eq!(roundtrip::<__PairCodec<Plain<String>, __PairCodec<Plain<u8>, Array<Plain<u32>>>>>(&q), q);
        assert_eq!(consume(&Pair { fst: 1, snd: "s".into(), tag: 0 }), 0);
        drop((p, q));
        assert_eq!(live_objects(), start);
        "#,
    );
}

#[test]
fn rejects_unused_type_parameter() {
    let t = generic_def("Tagged", &["α"], "obj", true, None, &[ctor("Tagged.mk", 0, 1, 0, 0, &[field("n", &lean_ty("Nat"), &object(0))])]);
    let export = format!(
        r#"{{"decl": "f", "sym": "l_f", "export": "consume", "params": [{{"name": "x", "type": {{"kind": "const", "name": "Tagged", "args": [{}]}}, "pp": "Tagged String"}}], "ret": {}, "retPp": "UInt32", "doc": ""}}"#,
        lean_ty("String"),
        lean_ty("UInt32")
    );
    let decl = r#"{"name": "f", "sym": "l_f", "params": [[1, "obj", false]], "type": "u32", "body": [["dec", 1, 1, true, false], ["let", 2, "u32", ["num", "0"]], ["ret", 2]]}"#;
    let e = emit_err(&module(&[t], &[export], &[decl.to_owned()]));
    assert_eq!(e.message, "cannot be exported: the type `Tagged` does not use its parameter `α` in any field");
}

/// The `#[derive(...)]` line of the generated definition `item` (such as `struct Point`).
fn derives_of(code: &str, item: &str) -> String {
    let at = code.find(&format!("pub {item}")).unwrap_or_else(|| panic!("no `{item}` in\n{code}"));
    code[..at].lines().rev().find(|l| l.starts_with("#[derive(")).unwrap_or_default().to_owned()
}

const ALL: &str = "#[derive(Clone, Debug, PartialEq, Eq, Hash)]";
const NO_HASH: &str = "#[derive(Clone, Debug, PartialEq)]";

#[test]
fn eq_and_hash_only_without_floats_or_maps() {
    let plain = type_def(
        "Plain",
        "obj",
        true,
        None,
        &[ctor("Plain.mk", 0, 1, 0, 4, &[field("a", &lean_ty("UInt32"), &scalar(0, "u32")), field("s", &lean_ty("String"), &object(0))])],
    );
    let floaty = type_def(
        "Floaty",
        "obj",
        true,
        None,
        &[ctor("Floaty.mk", 0, 1, 0, 8, &[field("s", &lean_ty("String"), &object(0)), field("f", &lean_ty("Float"), &scalar(0, "f64"))])],
    );
    // A map field needs the conversion functions the driver adds, so it is covered end to end
    // (`Registry` in `tests/e2e/lean/boundary.lean` holds maps and is a field-for-field value).
    // A field whose type holds a float, one level down.
    let outer = type_def(
        "Outer",
        "obj",
        true,
        None,
        &[ctor("Outer.mk", 0, 2, 0, 0, &[field("inner", &lean_ty("Floaty"), &object(0)), field("n", &lean_ty("Nat"), &object(1))])],
    );
    let list = type_def(
        "MyList",
        "obj",
        false,
        None,
        &[
            ctor("MyList.nil", 0, 0, 0, 0, &[]),
            ctor("MyList.cons", 1, 2, 0, 0, &[field("head", &lean_ty("Nat"), &object(0)), field("tail", &lean_ty("MyList"), &object(1))]),
        ],
    );
    let pair = generic_def(
        "Pair",
        &["α", "β"],
        "obj",
        true,
        None,
        &[ctor("Pair.mk", 0, 2, 0, 0, &[field("fst", &param(0), &object(0)), field("snd", &param(1), &object(1))])],
    );
    let float32_array = type_def(
        "Samples",
        "obj",
        true,
        None,
        &[ctor("Samples.mk", 0, 2, 0, 0, &[field("xs", &lean_ty("FloatArray"), &object(0)), field("n", &lean_ty("Nat"), &object(1))])],
    );
    let m = module_using(&[plain, floaty, outer, list, pair, float32_array], "Plain", "obj");
    let code = match emit(&m, "__m", "::inlean_runtime") {
        Ok(code) => code,
        Err(e) => panic!("{e:?}"),
    };
    assert_eq!(derives_of(&code, "struct Plain"), ALL, "{code}");
    assert_eq!(derives_of(&code, "struct Floaty"), NO_HASH);
    assert_eq!(derives_of(&code, "struct Outer"), NO_HASH);
    assert_eq!(derives_of(&code, "enum MyList"), ALL);
    assert_eq!(derives_of(&code, "struct Pair"), ALL);
    assert_eq!(derives_of(&code, "struct Samples"), NO_HASH);
}

/// Wrapper parameters are `snake_case` whatever the Lean names.
#[test]
fn wrapper_parameters_are_snake_case() {
    let export = format!(
        r#"{{"decl": "f", "sym": "l_f", "export": "copy_slice", "params": [{{"name": "srcOff", "type": {}, "pp": "UInt32"}}, {{"name": "DestOffset", "type": {}, "pp": "UInt32"}}], "ret": {}, "retPp": "UInt32", "doc": ""}}"#,
        lean_ty("UInt32"),
        lean_ty("UInt32"),
        lean_ty("UInt32")
    );
    let decl = r#"{"name": "f", "sym": "l_f", "params": [[1, "u32", false], [2, "u32", false]], "type": "u32", "body": [["ret", 1]]}"#;
    let code = emit_ok(&module(&[], &[export], &[decl.to_owned()]));
    assert!(code.contains("pub fn copy_slice(src_off: u32, dest_offset: u32) -> u32"), "{code}");
}

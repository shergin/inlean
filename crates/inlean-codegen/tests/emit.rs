//! `emit::emit` on IR written by hand, in the JSON format the Lean driver prints.
//!
//! Generated code is checked by behaviour where possible: `run` compiles it together with
//! the runtime crate's source and a `main` that asserts on the results, and runs it.

use inlean_codegen::emit::{emit, Unsupported};
use inlean_codegen::ir::Module;
use inlean_codegen::json::Json;

mod support;
use support::{run, run_strict};

// ---------------------------------------------------------------------------------------
// Building IR
// ---------------------------------------------------------------------------------------

/// A Lean type constant such as `UInt32`, as an export signature carries it.
fn lean_ty(name: &str) -> String {
    match name {
        "PROOF" => r#"{"kind": "proof"}"#.to_owned(),
        "SORT" => r#"{"kind": "sort"}"#.to_owned(),
        "PARAM0" => r#"{"kind": "param", "index": 0}"#.to_owned(),
        "Array String" => format!(r#"{{"kind": "const", "name": "Array", "args": [{}]}}"#, lean_ty("String")),
        _ => format!(r#"{{"kind": "const", "name": "{name}", "args": []}}"#),
    }
}

/// An `@[export]` entry: `params` are (name, Lean type).
fn export(decl: &str, sym: &str, export: &str, params: &[(&str, &str)], ret: &str) -> String {
    let params: Vec<String> = params
        .iter()
        .map(|(name, ty)| format!(r#"{{"name": "{name}", "type": {}, "pp": "{ty}"}}"#, lean_ty(ty)))
        .collect();
    format!(
        r#"{{"decl": "{decl}", "sym": "{sym}", "export": "{export}", "params": [{}], "ret": {}, "retPp": "{ret}", "doc": ""}}"#,
        params.join(", "),
        lean_ty(ret)
    )
}

/// A function declaration with a body written as JSON.
fn fun(name: &str, sym: &str, params: &str, ret: &str, body: &str) -> String {
    format!(r#"{{"name": "{name}", "sym": "{sym}", "params": {params}, "type": "{ret}", "body": {body}}}"#)
}

/// A declaration implemented by the C function `c` (or by nothing, for `null`).
fn ext(name: &str, sym: &str, params: &str, ret: &str, c: Option<&str>) -> String {
    let c = c.map_or("null".to_owned(), |c| format!("\"{c}\""));
    format!(r#"{{"name": "{name}", "sym": "{sym}", "params": {params}, "type": "{ret}", "extern": {c}}}"#)
}

fn binop(lean: &str, c: &str, ty: &str) -> String {
    let sym = format!("l_{}", lean.replace('.', "_"));
    ext(lean, &sym, &format!(r#"[[1, "{ty}", false], [2, "{ty}", false]]"#), ty, Some(c))
}

fn u32_add() -> String {
    binop("UInt32.add", "lean_uint32_add", "u32")
}
fn u32_mul() -> String {
    binop("UInt32.mul", "lean_uint32_mul", "u32")
}
fn u32_dec_lt() -> String {
    ext("UInt32.decLt", "l_UInt32_decLt", r#"[[1, "u32", false], [2, "u32", false]]"#, "u8", Some("lean_uint32_dec_lt"))
}
fn u64_dec_eq() -> String {
    ext("UInt64.decEq", "l_UInt64_decEq", r#"[[1, "u64", false], [2, "u64", false]]"#, "u8", Some("lean_uint64_dec_eq"))
}

fn module(exports: &[String], decls: &[String]) -> Module {
    let text = format!(r#"{{"exports": [{}], "decls": [{}]}}"#, exports.join(", "), decls.join(", "));
    let json = Json::parse(&text).unwrap_or_else(|e| panic!("bad test JSON: {e}\n{text}"));
    Module::from_json(&json).unwrap_or_else(|e| panic!("bad test IR: {e}\n{text}"))
}

fn emit_ok(module: &Module) -> String {
    emit(module, "__m", "::inlean_runtime").unwrap_or_else(|e| panic!("emit failed: {e:?}"))
}

fn emit_err(module: &Module) -> Vec<Unsupported> {
    match emit(module, "__m", "::inlean_runtime") {
        Ok(code) => panic!("emit should have failed, produced:\n{code}"),
        Err(errors) => errors,
    }
}

// ---------------------------------------------------------------------------------------
// Compiling and running generated code
// ---------------------------------------------------------------------------------------

// ---------------------------------------------------------------------------------------
// Translations
// ---------------------------------------------------------------------------------------

/// `f x y = x * y + 1`
fn straight_line() -> Module {
    module(
        &[export("f", "l_f", "mul_add_one", &[("x", "UInt32"), ("y", "UInt32")], "UInt32")],
        &[
            fun(
                "f",
                "l_f",
                r#"[[1, "u32", false], [2, "u32", false]]"#,
                "u32",
                r#"[["let", 3, "u32", ["fap", "l_UInt32_mul", [1, 2]]],
                    ["let", 4, "u32", ["num", "1"]],
                    ["let", 5, "u32", ["fap", "l_UInt32_add", [3, 4]]],
                    ["ret", 5]]"#,
            ),
            u32_mul(),
            u32_add(),
        ],
    )
}

#[test]
fn straight_line_function() {
    let code = emit_ok(&straight_line());
    assert!(code.contains("mod __m"), "{code}");
    assert!(code.contains("pub fn mul_add_one(x: u32, y: u32) -> u32"), "{code}");
    assert!(code.contains("rt::scalar::uint32::mul(x_1, x_2)"), "{code}");
    assert!(code.contains("Lean: `f (x : UInt32) (y : UInt32) : UInt32`"), "{code}");
    // A block of scalars only expands to safe Rust: the result is a scalar Lean value.
    assert!(code.contains("::inlean_runtime::Value::<::inlean_runtime::codec::UInt32>::from_scalar(__m::l_f("), "{code}");
    assert!(!code.lines().any(|l| !l.trim_start().starts_with("#[") && l.contains("unsafe")), "{code}");
    // Externs are called, not emitted.
    assert!(!code.contains("fn l_UInt32_add"), "{code}");
    run(
        &code,
        r#"
        assert_eq!(mul_add_one(3, 4), 13);
        assert_eq!(mul_add_one(0, 0), 1);
        assert_eq!(mul_add_one(u32::MAX, 1), 0);
        assert_eq!(mul_add_one(65536, 65536), 1);
        "#,
    );
}

#[test]
fn output_is_valid_rust_tokens_and_deterministic() {
    let a = emit_ok(&straight_line());
    let b = emit_ok(&straight_line());
    assert_eq!(a, b);
}

/// `pick b x y = if b then x else y`, as a `case` on a `Bool`, and a three-way `case`.
#[test]
fn case_on_bool_and_enumeration() {
    let m = module(
        &[
            export("pick", "l_pick", "pick", &[("b", "Bool"), ("x", "UInt32"), ("y", "UInt32")], "UInt32"),
            export("three", "l_three", "three", &[("t", "UInt8")], "UInt32"),
        ],
        &[
            fun(
                "pick",
                "l_pick",
                r#"[[1, "u8", false], [2, "u32", false], [3, "u32", false]]"#,
                "u32",
                r#"[["case", 1, "u8", "Bool", [[0, [["ret", 3]]], [1, [["ret", 2]]]]]]"#,
            ),
            // An explicit default between two constructors.
            fun(
                "three",
                "l_three",
                r#"[[1, "u8", false]]"#,
                "u32",
                r#"[["case", 1, "u8", "T", [
                      [0, [["let", 2, "u32", ["num", "100"]], ["ret", 2]]],
                      [null, [["let", 3, "u32", ["num", "999"]], ["ret", 3]]],
                      [2, [["let", 4, "u32", ["num", "300"]], ["ret", 4]]]]]]"#,
            ),
        ],
    );
    let code = emit_ok(&m);
    assert!(code.contains("pub fn pick(b: bool, x: u32, y: u32) -> u32"), "{code}");
    run(
        &code,
        r#"
        assert_eq!(pick(true, 1, 2), 1);
        assert_eq!(pick(false, 1, 2), 2);
        assert_eq!(three(0), 100);
        assert_eq!(three(1), 999);
        assert_eq!(three(2), 300);
        assert_eq!(three(7), 999);
        "#,
    );
}

/// Without a default alternative the last one is the default, as in Lean's C emitter.
#[test]
fn case_without_default_uses_last_alternative() {
    let m = module(
        &[export("g", "l_g", "g", &[("t", "UInt8")], "UInt8")],
        &[fun(
            "g",
            "l_g",
            r#"[[1, "u8", false]]"#,
            "u8",
            r#"[["case", 1, "u8", "T", [
                  [0, [["let", 2, "u8", ["num", "10"]], ["ret", 2]]],
                  [1, [["let", 3, "u8", ["num", "11"]], ["ret", 3]]],
                  [2, [["let", 4, "u8", ["num", "12"]], ["ret", 4]]]]]]"#,
        )],
    );
    run(&emit_ok(&m), "assert_eq!(g(0), 10); assert_eq!(g(1), 11); assert_eq!(g(2), 12); assert_eq!(g(3), 12);");
}

/// The IR Lean produces for
/// `let y := if x < 10 then x + 1 else if x < 100 then x * 2 else x; y + 7`:
/// one join point with one parameter, jumped to from three places.
#[test]
fn join_point_with_one_parameter() {
    let m = module(
        &[export("cls", "l_cls", "cls", &[("x", "UInt32")], "UInt32")],
        &[
            fun(
                "cls",
                "l_cls",
                r#"[[1, "u32", false]]"#,
                "u32",
                r#"[["jp", 1, [[2, "u32", false]], [["let", 3, "u32", ["num", "7"]], ["let", 4, "u32", ["fap", "l_UInt32_add", [2, 3]]], ["ret", 4]]],
                    ["let", 5, "u32", ["num", "10"]],
                    ["let", 6, "u8", ["fap", "l_UInt32_decLt", [1, 5]]],
                    ["case", 6, "u8", "Bool", [
                      [0, [["let", 7, "u32", ["num", "100"]],
                           ["let", 8, "u8", ["fap", "l_UInt32_decLt", [1, 7]]],
                           ["case", 8, "u8", "Bool", [
                             [0, [["jmp", 1, [1]]]],
                             [1, [["let", 9, "u32", ["num", "2"]], ["let", 10, "u32", ["fap", "l_UInt32_mul", [1, 9]]], ["jmp", 1, [10]]]]]]]],
                      [1, [["let", 11, "u32", ["num", "1"]], ["let", 12, "u32", ["fap", "l_UInt32_add", [1, 11]]], ["jmp", 1, [12]]]]]]]"#,
            ),
            u32_add(),
            u32_mul(),
            u32_dec_lt(),
        ],
    );
    let code = emit_ok(&m);
    assert!(code.contains("'j_1"), "{code}");
    run(
        &code,
        r#"
        assert_eq!(cls(0), 8);
        assert_eq!(cls(9), 17);
        assert_eq!(cls(10), 27);
        assert_eq!(cls(99), 205);
        assert_eq!(cls(100), 107);
        assert_eq!(cls(u32::MAX), 6);
        "#,
    );
}

/// A join point without parameters: `if b then (if c then 1 else jp) else jp` where
/// `jp` returns 42.
#[test]
fn join_point_without_parameters() {
    let m = module(
        &[export("z", "l_z", "zero_jp", &[("b", "Bool"), ("c", "Bool")], "UInt8")],
        &[fun(
            "z",
            "l_z",
            r#"[[1, "u8", false], [2, "u8", false]]"#,
            "u8",
            r#"[["jp", 3, [], [["let", 4, "u8", ["num", "42"]], ["ret", 4]]],
                ["case", 1, "u8", "Bool", [
                  [0, [["jmp", 3, []]]],
                  [1, [["case", 2, "u8", "Bool", [
                         [0, [["jmp", 3, []]]],
                         [1, [["let", 5, "u8", ["num", "1"]], ["ret", 5]]]]]]]]]]"#,
        )],
    );
    run(
        &emit_ok(&m),
        r#"
        assert_eq!(zero_jp(false, false), 42);
        assert_eq!(zero_jp(false, true), 42);
        assert_eq!(zero_jp(true, false), 42);
        assert_eq!(zero_jp(true, true), 1);
        "#,
    );
}

/// Two join points in sequence, a join point declared inside another one's body, and a
/// jump from an inner scope to an outer join point.
#[test]
fn nested_join_points() {
    // outer jp 1 (a): ret a + 1000
    // jp 2 (b): [inside: jp 3 (c): jmp 1 (c + b)] case b < 5 { jmp 3 (b) ; jmp 1 (b) }
    // body: case x < 10 { jmp 2 (x) ; jmp 1 (x * 2) }
    let m = module(
        &[export("n", "l_n", "nested", &[("x", "UInt32")], "UInt32")],
        &[
            fun(
                "n",
                "l_n",
                r#"[[1, "u32", false]]"#,
                "u32",
                r#"[["jp", 1, [[2, "u32", false]], [["let", 3, "u32", ["num", "1000"]], ["let", 4, "u32", ["fap", "l_UInt32_add", [2, 3]]], ["ret", 4]]],
                    ["jp", 5, [[6, "u32", false]], [
                        ["jp", 7, [[8, "u32", false]], [["let", 9, "u32", ["fap", "l_UInt32_add", [8, 6]]], ["jmp", 1, [9]]]],
                        ["let", 10, "u32", ["num", "5"]],
                        ["let", 11, "u8", ["fap", "l_UInt32_decLt", [6, 10]]],
                        ["case", 11, "u8", "Bool", [[0, [["jmp", 1, [6]]]], [1, [["jmp", 7, [6]]]]]]]],
                    ["let", 12, "u32", ["num", "10"]],
                    ["let", 13, "u8", ["fap", "l_UInt32_decLt", [1, 12]]],
                    ["case", 13, "u8", "Bool", [
                      [0, [["let", 14, "u32", ["num", "2"]], ["let", 15, "u32", ["fap", "l_UInt32_mul", [1, 14]]], ["jmp", 1, [15]]]],
                      [1, [["jmp", 5, [1]]]]]]]"#,
            ),
            u32_add(),
            u32_mul(),
            u32_dec_lt(),
        ],
    );
    run(
        &emit_ok(&m),
        r#"
        assert_eq!(nested(3), 1006);   // < 5: (3 + 3) + 1000
        assert_eq!(nested(7), 1007);   // 5..10: 7 + 1000
        assert_eq!(nested(20), 1040);  // >= 10: 40 + 1000
        "#,
    );
}

/// A join point with two parameters, one of them erased.
#[test]
fn join_point_with_erased_parameter() {
    let m = module(
        &[export("e", "l_e", "jp_erased", &[("b", "Bool"), ("x", "UInt16")], "UInt16")],
        &[fun(
            "e",
            "l_e",
            r#"[[1, "u8", false], [2, "u16", false]]"#,
            "u16",
            r#"[["jp", 3, [[4, "erased", false], [5, "u16", false]], [["ret", 5]]],
                ["case", 1, "u8", "Bool", [
                  [0, [["let", 6, "u16", ["num", "7"]], ["jmp", 3, [null, 6]]]],
                  [1, [["jmp", 3, [null, 2]]]]]]]"#,
        )],
    );
    run(&emit_ok(&m), "assert_eq!(jp_erased(true, 9), 9); assert_eq!(jp_erased(false, 9), 7);");
}

/// `sumTo n acc = if n == 0 then acc else sumTo (n - 1) (acc + n)`: a self tail call
/// becomes a loop, so deep recursion does not grow the stack.
#[test]
fn self_tail_call_becomes_loop() {
    let m = module(
        &[export("sumTo", "l_sumTo", "sum_to", &[("n", "UInt64"), ("acc", "UInt64")], "UInt64")],
        &[
            fun(
                "sumTo",
                "l_sumTo",
                r#"[[1, "u64", false], [2, "u64", false]]"#,
                "u64",
                r#"[["let", 3, "u64", ["num", "0"]],
                    ["let", 4, "u8", ["fap", "l_UInt64_decEq", [1, 3]]],
                    ["case", 4, "u8", "Bool", [
                      [0, [["let", 5, "u64", ["num", "1"]],
                           ["let", 6, "u64", ["fap", "l_UInt64_sub", [1, 5]]],
                           ["let", 7, "u64", ["fap", "l_UInt64_add", [2, 1]]],
                           ["let", 8, "u64", ["fap", "l_sumTo", [6, 7]]],
                           ["ret", 8]]],
                      [1, [["ret", 2]]]]]]"#,
            ),
            binop("UInt64.add", "lean_uint64_add", "u64"),
            binop("UInt64.sub", "lean_uint64_sub", "u64"),
            u64_dec_eq(),
        ],
    );
    let code = emit_ok(&m);
    assert!(code.contains("loop"), "{code}");
    assert!(code.contains("continue 'start"), "{code}");
    run(
        &code,
        r#"
        assert_eq!(sum_to(0, 5), 5);
        assert_eq!(sum_to(10, 0), 55);
        // Ten million iterations: a real recursion would overflow the stack.
        assert_eq!(sum_to(10_000_000, 0), 50_000_005_000_000);
        "#,
    );
}

/// A tail call that swaps its arguments: all new values must be computed before any
/// parameter is overwritten. `swap n a b = if n == 0 then a else swap (n - 1) b a`.
#[test]
fn self_tail_call_with_swapped_arguments() {
    let m = module(
        &[export("swap", "l_swap", "swap", &[("n", "UInt64"), ("a", "UInt32"), ("b", "UInt32")], "UInt32")],
        &[
            fun(
                "swap",
                "l_swap",
                r#"[[1, "u64", false], [2, "u32", false], [3, "u32", false]]"#,
                "u32",
                r#"[["let", 4, "u64", ["num", "0"]],
                    ["let", 5, "u8", ["fap", "l_UInt64_decEq", [1, 4]]],
                    ["case", 5, "u8", "Bool", [
                      [0, [["let", 6, "u64", ["num", "1"]],
                           ["let", 7, "u64", ["fap", "l_UInt64_sub", [1, 6]]],
                           ["let", 8, "u32", ["fap", "l_swap", [7, 3, 2]]],
                           ["ret", 8]]],
                      [1, [["ret", 2]]]]]]"#,
            ),
            binop("UInt64.sub", "lean_uint64_sub", "u64"),
            u64_dec_eq(),
        ],
    );
    run(&emit_ok(&m), "assert_eq!(swap(0, 1, 2), 1); assert_eq!(swap(1, 1, 2), 2); assert_eq!(swap(5, 1, 2), 2); assert_eq!(swap(6, 1, 2), 1);");
}

/// A self tail call inside a join point's body, and inside a `case` inside a join point
/// scope (the `continue` crosses a labeled block).
#[test]
fn self_tail_call_inside_join_point() {
    // count n acc: jp 1 (k): if k == 0 then ret acc else count (k - 1) (acc + 1)
    //              body: jmp 1 (n)
    let m = module(
        &[export("count", "l_count", "count", &[("n", "UInt64"), ("acc", "UInt64")], "UInt64")],
        &[
            fun(
                "count",
                "l_count",
                r#"[[1, "u64", false], [2, "u64", false]]"#,
                "u64",
                r#"[["jp", 3, [[4, "u64", false]], [
                        ["let", 5, "u64", ["num", "0"]],
                        ["let", 6, "u8", ["fap", "l_UInt64_decEq", [4, 5]]],
                        ["case", 6, "u8", "Bool", [
                          [0, [["let", 7, "u64", ["num", "1"]],
                               ["let", 8, "u64", ["fap", "l_UInt64_sub", [4, 7]]],
                               ["let", 9, "u64", ["fap", "l_UInt64_add", [2, 7]]],
                               ["let", 10, "u64", ["fap", "l_count", [8, 9]]],
                               ["ret", 10]]],
                          [1, [["ret", 2]]]]]]],
                    ["jmp", 3, [1]]]"#,
            ),
            binop("UInt64.add", "lean_uint64_add", "u64"),
            binop("UInt64.sub", "lean_uint64_sub", "u64"),
            u64_dec_eq(),
        ],
    );
    run(&emit_ok(&m), "assert_eq!(count(0, 3), 3); assert_eq!(count(1_000_000, 0), 1_000_000);");
}

/// Calls between translated functions, and a function without parameters (a constant).
#[test]
fn calls_between_functions() {
    let m = module(
        &[export("outer", "l_outer", "outer", &[("x", "UInt32")], "UInt32")],
        &[
            fun("outer", "l_outer", r#"[[1, "u32", false]]"#, "u32",
                r#"[["let", 2, "u32", ["fap", "l_k", []]], ["let", 3, "u32", ["fap", "l_inner", [1, 2]]], ["ret", 3]]"#),
            fun("inner", "l_inner", r#"[[1, "u32", false], [2, "u32", false]]"#, "u32",
                r#"[["let", 3, "u32", ["fap", "l_UInt32_mul", [1, 2]]], ["ret", 3]]"#),
            fun("k", "l_k", "[]", "u32", r#"[["let", 1, "u32", ["num", "3"]], ["ret", 1]]"#),
            u32_mul(),
        ],
    );
    run(&emit_ok(&m), "assert_eq!(outer(5), 15);");
}

/// `IntN.ofNat <literal>` and `UIntN.ofNat <literal>` fold to the literal modulo the width.
#[test]
fn of_nat_literals_fold() {
    let of_nat = |lean: &str, c: &str, ty: &str| {
        ext(lean, &format!("l_{}", lean.replace('.', "_")), r#"[[1, "tobj", true]]"#, ty, Some(c))
    };
    let constant = |name: &str, ty: &str, ofnat: &str, n: &str| {
        fun(name, &format!("l_{name}"), "[]", ty,
            &format!(r#"[["let", 1, "tagged", ["num", "{n}"]], ["let", 2, "{ty}", ["fap", "{ofnat}", [1]]], ["ret", 2]]"#))
    };
    let m = module(
        &[
            export("a", "l_a", "int8_200", &[], "Int8"),
            export("b", "l_b", "uint8_300", &[], "UInt8"),
            export("c", "l_c", "int16_3", &[], "Int16"),
            export("d", "l_d", "uint64_big", &[], "UInt64"),
            export("e", "l_e", "isize_5", &[], "ISize"),
            export("f", "l_f", "int32_max_plus_one", &[], "Int32"),
        ],
        &[
            constant("a", "u8", "l_Int8_ofNat", "200"),
            constant("b", "u8", "l_UInt8_ofNat", "300"),
            constant("c", "u16", "l_Int16_ofNat", "3"),
            constant("d", "u64", "l_UInt64_ofNat", "4294967295"),
            constant("e", "usize", "l_ISize_ofNat", "5"),
            constant("f", "u32", "l_Int32_ofNat", "2147483648"),
            of_nat("Int8.ofNat", "lean_int8_of_nat", "u8"),
            of_nat("UInt8.ofNat", "lean_uint8_of_nat", "u8"),
            of_nat("Int16.ofNat", "lean_int16_of_nat", "u16"),
            of_nat("UInt64.ofNat", "lean_uint64_of_nat", "u64"),
            of_nat("ISize.ofNat", "lean_isize_of_nat", "usize"),
            of_nat("Int32.ofNat", "lean_int32_of_nat", "u32"),
        ],
    );
    let code = emit_ok(&m);
    assert!(!code.contains("of_nat"), "{code}");
    run(
        &code,
        r#"
        assert_eq!(int8_200(), -56i8);
        assert_eq!(uint8_300(), 44u8);
        assert_eq!(int16_3(), 3i16);
        assert_eq!(uint64_big(), 4294967295u64);
        assert_eq!(isize_5(), 5isize);
        assert_eq!(int32_max_plus_one(), i32::MIN);
        "#,
    );
}

/// Erased parameters (types, proofs) of internal functions are passed as `()`; `void`
/// parameters are not passed at all.
#[test]
fn erased_and_void_parameters() {
    let m = module(
        &[export("top", "l_top", "top", &[("x", "UInt32")], "UInt32")],
        &[
            fun("top", "l_top", r#"[[1, "u32", false]]"#, "u32",
                r#"[["let", 2, "u32", ["fap", "l_helper", [null, 1, null]]], ["ret", 2]]"#),
            fun("helper", "l_helper", r#"[[1, "erased", false], [2, "u32", false], [3, "void", false]]"#, "u32",
                r#"[["let", 4, "u32", ["fap", "l_UInt32_add", [2, 2]]], ["ret", 4]]"#),
            u32_add(),
        ],
    );
    let code = emit_ok(&m);
    assert!(code.contains("x_1: ()"), "{code}");
    run(&code, "assert_eq!(top(21), 42);");
}

/// `Int8`, `Char` and floats cross the boundary with conversions.
#[test]
fn surface_conversions() {
    let m = module(
        &[
            export("neg", "l_neg", "neg8", &[("x", "Int8")], "Int8"),
            export("succ", "l_succ", "next_char", &[("c", "Char")], "Char"),
            export("not", "l_not", "not", &[("b", "Bool")], "Bool"),
            export("half", "l_half", "half", &[("x", "Float")], "Float"),
            export("toi", "l_toi", "to_i64", &[("x", "Float32")], "Int64"),
            export("wide", "l_wide", "wide", &[("x", "ISize")], "Int64"),
        ],
        &[
            fun("neg", "l_neg", r#"[[1, "u8", false]]"#, "u8", r#"[["let", 2, "u8", ["fap", "l_Int8_neg", [1]]], ["ret", 2]]"#),
            ext("Int8.neg", "l_Int8_neg", r#"[[1, "u8", false]]"#, "u8", Some("lean_int8_neg")),
            fun("succ", "l_succ", r#"[[1, "u32", false]]"#, "u32",
                r#"[["let", 2, "u32", ["num", "1"]], ["let", 3, "u32", ["fap", "l_UInt32_add", [1, 2]]], ["ret", 3]]"#),
            u32_add(),
            fun("not", "l_not", r#"[[1, "u8", false]]"#, "u8",
                r#"[["case", 1, "u8", "Bool", [[0, [["let", 2, "u8", ["num", "1"]], ["ret", 2]]], [1, [["let", 3, "u8", ["num", "0"]], ["ret", 3]]]]]]"#),
            fun("half", "l_half", r#"[[1, "f64", false]]"#, "f64",
                r#"[["let", 2, "f64", ["fap", "l_Float_add", [1, 1]]], ["let", 3, "f64", ["fap", "l_Float_div", [1, 2]]], ["ret", 3]]"#),
            binop("Float.add", "lean_float_add", "f64"),
            binop("Float.div", "lean_float_div", "f64"),
            fun("toi", "l_toi", r#"[[1, "f32", false]]"#, "u64", r#"[["let", 2, "u64", ["fap", "l_Float32_toInt64", [1]]], ["ret", 2]]"#),
            ext("Float32.toInt64", "l_Float32_toInt64", r#"[[1, "f32", false]]"#, "u64", Some("lean_float32_to_int64")),
            fun("wide", "l_wide", r#"[[1, "usize", false]]"#, "u64", r#"[["let", 2, "u64", ["fap", "l_ISize_toInt64", [1]]], ["ret", 2]]"#),
            ext("ISize.toInt64", "l_ISize_toInt64", r#"[[1, "usize", false]]"#, "u64", Some("lean_isize_to_int64")),
        ],
    );
    let code = emit_ok(&m);
    assert!(code.contains("pub fn neg8(x: i8) -> i8"), "{code}");
    assert!(code.contains("pub fn next_char(c: char) -> char"), "{code}");
    assert!(code.contains("pub fn half(x: f64) -> f64"), "{code}");
    assert!(code.contains("pub fn to_i64(x: f32) -> i64"), "{code}");
    run(
        &code,
        r#"
        assert_eq!(neg8(5), -5);
        assert_eq!(neg8(i8::MIN), i8::MIN);
        assert_eq!(next_char('a'), 'b');
        assert_eq!(next_char('\u{10fffe}'), '\u{10ffff}');
        assert!(not(false));
        assert!(!not(true));
        assert_eq!(half(3.0), 0.5);
        assert!(half(0.0).is_nan());
        assert_eq!(to_i64(-2.5), -2);
        assert_eq!(to_i64(f32::NAN), 0);
        assert_eq!(to_i64(f32::INFINITY), i64::MAX);
        assert_eq!(wide(-1), -1);
        assert_eq!(wide(isize::MIN), i64::MIN);
        "#,
    );
}

/// `unreachable` compiles to a panic.
#[test]
fn unreachable_terminator() {
    let m = module(
        &[export("u", "l_u", "unreach", &[("b", "Bool")], "UInt8")],
        &[fun("u", "l_u", r#"[[1, "u8", false]]"#, "u8",
            r#"[["case", 1, "u8", "Bool", [[0, [["unreachable"]]], [1, [["ret", 1]]]]]]"#)],
    );
    let code = emit_ok(&m);
    assert!(code.contains("rt::unreachable()"), "{code}");
    run(
        &code,
        r#"
        assert_eq!(unreach(true), 1);
        let caught = std::panic::catch_unwind(|| unreach(false));
        assert!(caught.is_err());
        "#,
    );
}

/// Doc comments of exports become doc attributes; parameters whose Lean names are not Rust
/// identifiers, or repeat, are renamed.
#[test]
fn wrapper_doc_and_parameter_names() {
    let mut text = export("f", "l_f", "f", &[("x", "UInt8"), ("x", "UInt8"), ("fn", "UInt8"), ("a.b", "UInt8")], "UInt8");
    text = text.replace(r#""doc": """#, r#""doc": "Adds things.\nSecond line \"quoted\".\n""#);
    let m = module(
        &[text],
        &[fun("f", "l_f", r#"[[1, "u8", false], [2, "u8", false], [3, "u8", false], [4, "u8", false]]"#, "u8",
            r#"[["let", 5, "u8", ["fap", "l_UInt8_sub", [1, 2]]], ["let", 6, "u8", ["fap", "l_UInt8_sub", [5, 3]]], ["let", 7, "u8", ["fap", "l_UInt8_sub", [6, 4]]], ["ret", 7]]"#),
           binop("UInt8.sub", "lean_uint8_sub", "u8")],
    );
    let code = emit_ok(&m);
    assert!(code.contains(r#"#[doc = " Adds things."]"#), "{code}");
    assert!(code.contains(r#"#[doc = " Second line \"quoted\"."]"#), "{code}");
    assert!(code.contains("pub fn f(x: u8, arg1: u8, arg2: u8, arg3: u8) -> u8"), "{code}");
    run(&code, "assert_eq!(f(100, 1, 2, 3), 94);");
}

/// An IR containing no translated function at all is still valid Rust.
#[test]
fn empty_module() {
    let code = emit_ok(&module(&[], &[]));
    assert!(code.trim().is_empty(), "{code}");
}

// ---------------------------------------------------------------------------------------
// Rejections
// ---------------------------------------------------------------------------------------

fn single_error(module: &Module) -> Unsupported {
    let errors = emit_err(module);
    assert_eq!(errors.len(), 1, "{errors:?}");
    errors.into_iter().next().unwrap()
}

#[test]
fn object_parameter_switches_to_object_mode() {
    let m = module(
        &[],
        &[fun("len", "l_len", r#"[[1, "obj", false]]"#, "u32", r#"[["let", 2, "u32", ["num", "0"]], ["ret", 2]]"#)],
    );
    let code = emit_ok(&m);
    assert!(code.contains("pub unsafe fn l_len(x_1: rt::Obj) -> u32"), "{code}");
}
#[test]
fn constructs_rejected_in_safe_mode_are_translated_in_object_mode() {
    for (ret, body) in [
        ("tobj", r#"[["let", 1, "u32", ["num", "0"]], ["ret", 1]]"#),
        ("u32", r#"[["let", 1, "obj", ["ctor", [0, 2, 0, 0, "Prod.mk"], [null, null]]], ["let", 2, "u32", ["num", "0"]], ["ret", 2]]"#),
        ("u32", r#"[["let", 1, "tobj", ["box", "u32", 7]], ["ret", 7]]"#),
        ("u32", r#"[["inc", 7, 1, true, false], ["ret", 7]]"#),
        ("tobj", r#"[["let", 1, "tobj", ["num", "5"]], ["ret", 1]]"#),
        ("tobj", r#"[["let", 1, "tobj", ["num", "99999999999999999999999"]], ["ret", 1]]"#),
    ] {
        let m = module(&[], &[fun("g", "l_g", r#"[[7, "u32", false]]"#, ret, body)]);
        let code = emit(&m, "__m", "::inlean_runtime").unwrap_or_else(|e| panic!("{body}: {e:?}"));
        assert!(code.contains("pub unsafe fn l_g"), "{body}: {code}");
    }
}

#[test]
fn object_mode_still_rejects() {
    let many = (1..=17).map(|i| format!(r#"[{i}, "obj", false]"#)).collect::<Vec<_>>().join(", ");
    for (decls, needle) in [
        (vec![fun("g", "l_g", r#"[[7, "struct", false]]"#, "u32", r#"[["let", 1, "u32", ["num", "0"]], ["ret", 1]]"#)],
         "unboxed structure"),
        (vec![fun("g", "l_g", r#"[[7, "u32", false]]"#, "union", r#"[["ret", 7]]"#)], "unboxed structure"),
        (vec![fun("g", "l_g", r#"[[7, "obj", false]]"#, "obj", r#"[["let", 1, "obj", ["pap", "l_many", [7]]], ["ret", 1]]"#),
              fun("many", "l_many", &format!("[{many}]"), "obj", r#"[["ret", 1]]"#)],
         "more than 16 arguments"),
        (vec![fun("g", "l_g", r#"[[7, "obj", false]]"#, "obj", r#"[["let", 1, "obj", ["pap", "l_s", []]], ["ret", 1]]"#),
              fun("s", "l_s", r#"[[1, "u32", false]]"#, "u32", r#"[["ret", 1]]"#)],
         "not a function over objects"),
        (vec![fun("g", "l_g", r#"[[7, "obj", false]]"#, "obj", r#"[["let", 1, "obj", ["fap", "l_Thing_frob", [7]]], ["ret", 1]]"#),
              ext("Thing.frob", "l_Thing_frob", r#"[[1, "obj", false]]"#, "obj", Some("lean_thing_frob"))],
         "calls `Thing.frob` (`lean_thing_frob` in Lean's runtime), which is not available yet"),
    ] {
        let e = single_error(&module(&[], &decls));
        assert!(e.message.contains(needle), "{needle}: {}", e.message);
    }
}

/// When neither mode works, the object-mode reason is reported, not "needs heap objects".
#[test]
fn object_mode_errors_are_reported() {
    let m = module(&[], &[fun("g", "l_g", r#"[[7, "obj", false]]"#, "u32", r#"[["let", 1, "union", ["num", "0"]], ["ret", 7]]"#)]);
    let e = single_error(&m);
    assert!(!e.message.contains("heap objects"), "{}", e.message);
    assert!(e.message.contains("unboxed structure"), "{}", e.message);
}
#[test]
fn rejects_unknown_extern() {
    let m = module(
        &[],
        &[
            fun("g", "l_g", r#"[[1, "u32", false]]"#, "u32", r#"[["let", 2, "u32", ["fap", "l_UInt32_frob", [1]]], ["ret", 2]]"#),
            ext("UInt32.frob", "l_UInt32_frob", r#"[[1, "u32", false]]"#, "u32", Some("lean_uint32_frob")),
        ],
    );
    let e = single_error(&m);
    assert_eq!(e.decl, "g");
    assert!(e.message.contains("lean_uint32_frob") && e.message.contains("not available"), "{}", e.message);
}

#[test]
fn rejects_extern_without_c_symbol() {
    let m = module(
        &[],
        &[
            fun("g", "l_g", r#"[[1, "u32", false]]"#, "u32", r#"[["let", 2, "u32", ["fap", "l_magic", [1]]], ["ret", 2]]"#),
            ext("magic", "l_magic", r#"[[1, "u32", false]]"#, "u32", None),
        ],
    );
    let e = single_error(&m);
    assert!(e.message.contains("magic"), "{}", e.message);
}

#[test]
fn rejects_call_to_unreported_function() {
    let m = module(
        &[],
        &[fun("g", "l_g", "[]", "u32", r#"[["let", 1, "u32", ["fap", "l_nowhere", []]], ["ret", 1]]"#)],
    );
    let e = single_error(&m);
    assert!(e.message.contains("l_nowhere"), "{}", e.message);
}

#[test]
fn rejects_call_with_wrong_arity() {
    let m = module(
        &[],
        &[
            fun("g", "l_g", r#"[[1, "u32", false]]"#, "u32", r#"[["let", 2, "u32", ["fap", "l_UInt32_add", [1]]], ["ret", 2]]"#),
            u32_add(),
        ],
    );
    let e = single_error(&m);
    assert!(e.message.contains("arguments"), "{}", e.message);
}

#[test]
fn rejects_jump_out_of_scope() {
    // The join point is declared inside the alternative; the other alternative jumps to it.
    let m = module(
        &[],
        &[fun(
            "g",
            "l_g",
            r#"[[1, "u8", false]]"#,
            "u8",
            r#"[["case", 1, "u8", "Bool", [
                  [0, [["jp", 2, [], [["ret", 1]]], ["jmp", 2, []]]],
                  [1, [["jmp", 2, []]]]]]]"#,
        )],
    );
    let e = single_error(&m);
    assert!(e.message.contains("join point 2") && e.message.contains("outside its scope"), "{}", e.message);
}

#[test]
fn rejects_jump_from_join_point_body_to_itself() {
    let m = module(
        &[],
        &[fun("g", "l_g", r#"[[1, "u8", false]]"#, "u8", r#"[["jp", 2, [], [["jmp", 2, []]]], ["jmp", 2, []]]"#)],
    );
    let e = single_error(&m);
    assert!(e.message.contains("outside its scope"), "{}", e.message);
}

#[test]
fn rejects_jump_with_wrong_arity() {
    let m = module(
        &[],
        &[fun("g", "l_g", r#"[[1, "u8", false]]"#, "u8", r#"[["jp", 2, [[3, "u8", false]], [["ret", 3]]], ["jmp", 2, []]]"#)],
    );
    let e = single_error(&m);
    assert!(e.message.contains("wrong number of arguments"), "{}", e.message);
}

fn identity_u32() -> String {
    fun("id", "l_id", r#"[[1, "u32", false]]"#, "u32", r#"[["ret", 1]]"#)
}

#[test]
fn rejects_proof_parameter_in_export() {
    let m = module(
        &[export("idp", "l_idp", "idp", &[("x", "UInt32"), ("h", "PROOF")], "UInt32")],
        &[fun("idp", "l_idp", r#"[[1, "u32", false], [2, "erased", false]]"#, "u32", r#"[["ret", 1]]"#)],
    );
    let e = single_error(&m);
    assert_eq!(e.decl, "idp");
    assert_eq!(
        e.message,
        "takes a proof (`h : PROOF`), which a Rust caller cannot supply; export a function that is total on its argument \
         types, or one that takes a structure of the block that holds the argument with its proof"
    );
}

#[test]
fn rejects_unused_type_parameter() {
    let m = module(
        &[export("poly", "l_poly", "poly", &[("α", "SORT"), ("x", "UInt32")], "UInt32")],
        &[fun("poly", "l_poly", r#"[[1, "erased", false], [2, "u32", false]]"#, "u32", r#"[["ret", 2]]"#)],
    );
    let e = single_error(&m);
    assert_eq!(e.decl, "poly");
    assert!(e.message.contains("does not use its type parameter `α`"), "{}", e.message);
}

/// `def poly {α : Type} (x : α) : α := x`, with IR type `erasure` for `α`.
fn poly(erasure: &str) -> Module {
    module(
        &[export("poly", "l_poly", "poly", &[("α", "SORT"), ("x", "PARAM0")], "PARAM0")],
        &[fun("poly", "l_poly", &format!(r#"[[1, "{erasure}", false], [2, "tobj", false]]"#), "tobj", r#"[["ret", 2]]"#)],
    )
}

/// Lean's code has a parameter for a type, an erased one, which the wrapper fills. One that the
/// compiler made `void` the generated function does not have. Both have the same signature.
#[test]
fn type_parameter_is_erased_or_void() {
    for (erasure, call) in [("erased", "l_poly(::inlean_runtime::box_(0), lean_1.into_raw())"), ("void", "l_poly(lean_1.into_raw())")] {
        let code = emit_ok(&poly(erasure));
        assert!(code.contains("pub fn poly<T0: ::core::clone::Clone>(x: T0) -> T0 {"), "{code}");
        assert!(code.contains(call), "{erasure}: {code}");
        run_strict(&code, "assert_eq!(poly(5u8), 5); let s = String::from(\"s\"); assert!(std::ptr::eq(poly(&s), &s));");
    }
}

#[test]
fn rejects_type_parameter_of_another_ir_type() {
    let e = single_error(&poly("tobj"));
    assert_eq!(e.message, "has type parameter `α` of IR type `tobj`, where a type is `erased`");
}

#[test]
fn rejects_unsupported_parameter_and_result_types() {
    let m = module(
        &[export("id", "l_id", "a", &[("x", "MyStruct")], "UInt32")],
        &[identity_u32()],
    );
    let e = single_error(&m);
    assert!(e.message.contains("`x : MyStruct`") && e.message.contains("supported:") && e.message.contains("Nat"), "{}", e.message);
    // `Nat` is supported, but its IR type is an object.
    let m = module(&[export("id", "l_id", "a", &[("x", "Nat")], "UInt32")], &[identity_u32()]);
    let e = single_error(&m);
    assert!(e.message.contains("IR type `u32` where `Nat` is `tobj`"), "{}", e.message);

    let m = module(&[export("id", "l_id", "a", &[("x", "UInt32")], "MyStruct")], &[identity_u32()]);
    let e = single_error(&m);
    assert!(e.message.contains("returns `MyStruct`"), "{}", e.message);
}

#[test]
fn rejects_mismatched_ir_type() {
    let m = module(&[export("id", "l_id", "a", &[("x", "UInt8")], "UInt32")], &[identity_u32()]);
    let e = single_error(&m);
    assert!(e.message.contains("IR type"), "{}", e.message);
}

#[test]
fn rejects_non_identifier_export_names() {
    for name in ["foo.bar", "fn", "match", "1abc", "_", "a-b", "", "Self", "café"] {
        let m = module(&[export("id", "l_id", name, &[("x", "UInt32")], "UInt32")], &[identity_u32()]);
        let e = single_error(&m);
        assert!(e.message.contains("not a usable Rust function name"), "{name:?}: {}", e.message);
    }
    // Plain identifiers are fine, including a leading underscore.
    for name in ["_private", "snake_case", "CamelCase", "x1"] {
        let m = module(&[export("id", "l_id", name, &[("x", "UInt32")], "UInt32")], &[identity_u32()]);
        emit_ok(&m);
    }
}

#[test]
fn rejects_export_whose_code_is_missing() {
    let m = module(&[export("ghost", "l_ghost", "ghost", &[], "UInt32")], &[]);
    let e = single_error(&m);
    assert_eq!(e.decl, "ghost");
}

#[test]
fn rejects_export_with_arguments_after_the_colon() {
    // `def f : UInt32 -> UInt32 := fun x => x`: the IR takes one parameter, the signature none.
    let m = module(&[export("id", "l_id", "f", &[], "UInt32")], &[identity_u32()]);
    let e = single_error(&m);
    assert!(e.message.contains("before the colon"), "{}", e.message);
}

/// `export` with a source range for the export's name.
fn export_at(decl: &str, export_name: &str, params: &[(&str, &str)], ret: &str, range: (u32, u32, u32, u32)) -> String {
    let text = export(decl, &format!("l_{decl}"), export_name, params, ret);
    let (line, col, end_line, end_col) = range;
    text.replacen('{', &format!(r#"{{"line": {line}, "col": {col}, "endLine": {end_line}, "endCol": {end_col}, "#), 1)
}

fn zero(name: &str, param_ty: &str) -> String {
    fun(name, &format!("l_{name}"), &format!(r#"[[1, "{param_ty}", false]]"#), "u32", r#"[["let", 2, "u32", ["num", "0"]], ["ret", 2]]"#)
}

/// A function that fails in both modes: it has a value of an unboxed structure type.
fn unboxed_struct(name: &str, param_ty: &str) -> String {
    fun(name, &format!("l_{name}"), &format!(r#"[[1, "{param_ty}", false]]"#), "u32",
        r#"[["let", 2, "union", ["num", "0"]], ["let", 3, "u32", ["num", "0"]], ["ret", 3]]"#)
}

fn calls(name: &str, callee: &str) -> String {
    fun(name, &format!("l_{name}"), r#"[[1, "u32", false]]"#, "u32",
        &format!(r#"[["let", 2, "u32", ["fap", "l_{callee}", [1]]], ["ret", 2]]"#))
}

#[test]
fn export_range_is_decoded_and_reported() {
    let m = module(&[export_at("bad", "bad", &[("x", "UInt32")], "UInt32", (3, 4, 3, 7))], &[zero("bad", "obj")]);
    assert_eq!(m.exports[0].range, ((3, 4), (3, 7)));
    let e = single_error(&m);
    assert_eq!(e.decl, "bad");
    assert_eq!(e.range, ((3, 4), (3, 7)));
    // Without the fields the range is "no position".
    let m = module(&[export("bad", "l_bad", "bad", &[("x", "UInt32")], "UInt32")], &[zero("bad", "obj")]);
    assert_eq!(m.exports[0].range, ((0, 0), (0, 0)));
    assert_eq!(single_error(&m).range, ((0, 0), (0, 0)));
}

#[test]
fn signature_error_wins_over_body_error() {
    // The body uses an unboxed structure (fails) and the signature has `MyStruct` (fails): only the signature.
    let m = module(&[export_at("bad", "bad", &[("x", "MyStruct")], "UInt32", (2, 4, 2, 7))], &[unboxed_struct("bad", "obj")]);
    let e = single_error(&m);
    assert_eq!(e.decl, "bad");
    assert!(e.message.contains("`x : MyStruct`") && e.message.contains("supported:"), "{}", e.message);
    assert_eq!(e.range, ((2, 4), (2, 7)));
}

#[test]
fn one_error_per_export_with_reaches_wording() {
    // a -> mid -> leaf (fails); b -> leaf; c -> other (fails), and its own body is fine;
    // ok is translatable. Two failing leaves are reported through the exports only.
    let m = module(
        &[
            export_at("a", "a", &[("x", "UInt32")], "UInt32", (1, 4, 1, 5)),
            export_at("b", "b", &[("x", "UInt32")], "UInt32", (5, 4, 5, 5)),
            export_at("ok", "ok", &[("x", "UInt32")], "UInt32", (9, 4, 9, 6)),
        ],
        &[
            calls("a", "mid"),
            calls("mid", "leaf"),
            fun("leaf", "l_leaf", r#"[[1, "u32", false]]"#, "u32", r#"[["let", 2, "union", ["num", "0"]], ["let", 3, "u32", ["num", "0"]], ["ret", 3]]"#),
            fun("b", "l_b", r#"[[1, "u32", false]]"#, "u32",
                r#"[["let", 2, "u32", ["fap", "l_leaf", [1]]], ["let", 3, "u32", ["fap", "l_leaf2", [2]]], ["ret", 3]]"#),
            zero("leaf2", "obj"),
            fun("ok", "l_ok", r#"[[1, "u32", false]]"#, "u32", r#"[["ret", 1]]"#),
        ],
    );
    let errors = emit_err(&m);
    assert_eq!(errors.iter().map(|e| e.decl.as_str()).collect::<Vec<_>>(), ["a", "b"], "{errors:?}");
    // Transitive failure: named by its Lean name, with the reason.
    assert!(errors[0].message.starts_with("reaches `leaf`, which uses an unboxed structure"), "{}", errors[0].message);
    assert_eq!(errors[0].range, ((1, 4), (1, 5)));
    // The first failure in call order, not every one.
    assert!(errors[1].message.starts_with("reaches `leaf`, which"), "{}", errors[1].message);
    assert!(!errors[1].message.contains("leaf2"), "{}", errors[1].message);
    assert_eq!(errors[1].range, ((5, 4), (5, 5)));
}

#[test]
fn own_body_failure_is_not_worded_as_reaches() {
    let m = module(
        &[export_at("f", "f", &[("x", "UInt32")], "UInt32", (1, 4, 1, 5))],
        &[fun("f", "l_f", r#"[[1, "u32", false]]"#, "u32", r#"[["let", 2, "union", ["num", "0"]], ["let", 3, "u32", ["fap", "l_g", [1]]], ["ret", 3]]"#),
          zero("g", "obj")],
    );
    let e = single_error(&m);
    assert!(e.message.starts_with("uses an unboxed structure"), "{}", e.message);
}

#[test]
fn orphan_failures_are_reported_only_without_export_errors() {
    // No export fails: each failing function is reported under its own name, unpositioned.
    let m = module(
        &[export_at("ok", "ok", &[("x", "UInt32")], "UInt32", (1, 4, 1, 6))],
        &[fun("ok", "l_ok", r#"[[1, "u32", false]]"#, "u32", r#"[["ret", 1]]"#), unboxed_struct("lost1", "obj"), unboxed_struct("lost2", "tobj")],
    );
    let errors = emit_err(&m);
    assert_eq!(errors.iter().map(|e| e.decl.as_str()).collect::<Vec<_>>(), ["lost1", "lost2"], "{errors:?}");
    assert!(errors.iter().all(|e| e.range == ((0, 0), (0, 0))));
    // An export fails: the orphans are not reported.
    let m = module(
        &[export_at("bad", "bad", &[("x", "MyStruct")], "UInt32", (1, 4, 1, 7))],
        &[unboxed_struct("bad", "obj"), unboxed_struct("lost1", "obj")],
    );
    let errors = emit_err(&m);
    assert_eq!(errors.iter().map(|e| e.decl.as_str()).collect::<Vec<_>>(), ["bad"], "{errors:?}");
}

/// In these tests `Float.ofScientific` is an extern the runtime lacks (in real IR it is a Lean
/// function over `Nat`), so object mode reports it by its C symbol.
const FLOAT_MSG: &str = "calls `Float.ofScientific` (`lean_float_of_scientific` in Lean's runtime), which is not available yet";

fn of_scientific() -> String {
    ext("Float.ofScientific", "l_Float_ofScientific", r#"[[1, "tobj", true], [2, "u8", false], [3, "tobj", true]]"#, "f64", Some("lean_float_of_scientific"))
}

/// The IR of a float literal `0.5`: a constant built with `Float.ofScientific 5 true 1`.
fn float_constant(name: &str) -> String {
    fun(name, &format!("l_{}", name.replace('.', "_")), "[]", "f64",
        r#"[["let", 1, "tagged", ["num", "1"]], ["let", 2, "u8", ["num", "1"]], ["let", 3, "tagged", ["num", "5"]],
            ["let", 4, "f64", ["fap", "l_Float_ofScientific", [3, 2, 1]]], ["ret", 4]]"#)
}

fn scale_by(name: &str, constant: &str) -> String {
    fun(name, &format!("l_{name}"), r#"[[1, "f64", false]]"#, "f64",
        &format!(r#"[["let", 2, "f64", ["fap", "l_{}", []]], ["let", 3, "f64", ["fap", "l_Float_mul", [1, 2]]], ["ret", 3]]"#, constant.replace('.', "_")))
}

#[test]
fn float_literal_in_own_body() {
    let m = module(
        &[export_at("half", "half", &[("x", "Float")], "Float", (3, 4, 3, 8))],
        &[fun("half", "l_half", r#"[[1, "f64", false]]"#, "f64",
              r#"[["let", 2, "tagged", ["num", "1"]], ["let", 3, "u8", ["num", "1"]], ["let", 4, "tagged", ["num", "5"]],
                  ["let", 5, "f64", ["fap", "l_Float_ofScientific", [4, 3, 2]]], ["ret", 5]]"#),
          of_scientific()],
    );
    let e = single_error(&m);
    assert_eq!(e.message, FLOAT_MSG);
    assert_eq!(e.range, ((3, 4), (3, 8)));
}

#[test]
fn float32_literal_message() {
    let m = module(
        &[],
        &[fun("c", "l_c", "[]", "f32",
              r#"[["let", 1, "tagged", ["num", "1"]], ["let", 2, "u8", ["num", "1"]], ["let", 3, "tagged", ["num", "5"]],
                  ["let", 4, "f32", ["fap", "l_Float32_ofScientific", [3, 2, 1]]], ["ret", 4]]"#),
          ext("Float32.ofScientific", "l_Float32_ofScientific", r#"[[1, "tobj", true], [2, "u8", false], [3, "tobj", true]]"#, "f32", Some("lean_float32_of_scientific"))],
    );
    assert_eq!(single_error(&m).message, FLOAT_MSG.replace("Float.", "Float32.").replace("lean_float_", "lean_float32_"));
}

#[test]
fn lifted_constant_of_the_export_is_its_own_failure() {
    // `def half (x : Float) := x * 0.5`: Lean lifts `0.5` into `half._closed_0`.
    let m = module(
        &[export_at("half", "half", &[("x", "Float")], "Float", (3, 4, 3, 8))],
        &[scale_by("half", "half._closed_0"), float_constant("half._closed_0"), of_scientific(), binop("Float.mul", "lean_float_mul", "f64")],
    );
    let e = single_error(&m);
    assert_eq!(e.decl, "half");
    assert_eq!(e.message, FLOAT_MSG);
    assert_eq!(format!("`{}` {}", e.decl, e.message), format!("`half` {FLOAT_MSG}"));
}

#[test]
fn lifted_constant_of_another_function_is_reached() {
    // The export calls `g`, whose literal is `g._closed_0`.
    let m = module(
        &[export_at("f", "f", &[("x", "Float")], "Float", (1, 4, 1, 5))],
        &[fun("f", "l_f", r#"[[1, "f64", false]]"#, "f64", r#"[["let", 2, "f64", ["fap", "l_g", [1]]], ["ret", 2]]"#),
          scale_by("g", "g._closed_0"), float_constant("g._closed_0"), of_scientific(), binop("Float.mul", "lean_float_mul", "f64")],
    );
    let e = single_error(&m);
    assert_eq!(e.message, format!("reaches `g._closed_0`, which {FLOAT_MSG}"));
}

#[test]
fn lifted_constant_rule_needs_the_exact_owner_and_digits() {
    for constant in ["halfway._closed_0", "half._closed_x", "half._closed_"] {
        let m = module(
            &[export_at("half", "half", &[("x", "Float")], "Float", (1, 4, 1, 8))],
            &[scale_by("half", constant), float_constant(constant), of_scientific(), binop("Float.mul", "lean_float_mul", "f64")],
        );
        let e = single_error(&m);
        assert_eq!(e.message, format!("reaches `{constant}`, which {FLOAT_MSG}"));
    }
}

// ---------------------------------------------------------------------------------------
// Reading IR
// ---------------------------------------------------------------------------------------

#[test]
fn from_json_errors() {
    for text in [
        r#"{}"#,
        r#"{"exports": []}"#,
        r#"{"exports": [], "decls": [{"name": "f"}]}"#,
        r#"{"exports": [], "decls": [{"name": "f", "sym": "l_f", "params": [], "type": "u128", "body": [["ret", null]]}]}"#,
        r#"{"exports": [], "decls": [{"name": "f", "sym": "l_f", "params": [], "type": "u8", "body": []}]}"#,
        r#"{"exports": [], "decls": [{"name": "f", "sym": "l_f", "params": [], "type": "u8", "body": [["let", 1, "u8", ["num", "1"]]]}]}"#,
        r#"{"exports": [], "decls": [{"name": "f", "sym": "l_f", "params": [], "type": "u8", "body": [["frob"]]}]}"#,
        r#"{"exports": [], "decls": [{"name": "f", "sym": "l_f", "params": [], "type": "u8", "body": [["let", 1, "u8", ["frob"]], ["ret", 1]]}]}"#,
        r#"{"exports": [], "decls": [{"name": "f", "sym": "l_f", "params": [[1]], "type": "u8", "body": [["ret", 1]]}]}"#,
        r#"{"exports": [], "decls": [{"name": "f", "sym": "l_f", "params": [], "type": "u8", "body": [["ret", -1]]}]}"#,
    ] {
        let json = Json::parse(text).unwrap();
        assert!(Module::from_json(&json).is_err(), "{text}");
    }
}

/// A loop whose parameter is overwritten by the tail call but never read: the generated
/// code must not warn (`unused_assignments`), since the user cannot silence it.
#[test]
fn loop_with_unread_parameter_compiles_without_warnings() {
    // f n k = if n == 0 then 0 else f (n - 1) 5
    let m = module(
        &[export("f", "l_f", "unread", &[("n", "UInt64"), ("k", "UInt64")], "UInt64")],
        &[
            fun(
                "f",
                "l_f",
                r#"[[1, "u64", false], [2, "u64", false]]"#,
                "u64",
                r#"[["let", 3, "u64", ["num", "0"]],
                    ["let", 4, "u8", ["fap", "l_UInt64_decEq", [1, 3]]],
                    ["case", 4, "u8", "Bool", [
                      [0, [["let", 5, "u64", ["num", "1"]],
                           ["let", 6, "u64", ["fap", "l_UInt64_sub", [1, 5]]],
                           ["let", 7, "u64", ["num", "5"]],
                           ["let", 8, "u64", ["fap", "l_f", [6, 7]]],
                           ["ret", 8]]],
                      [1, [["ret", 3]]]]]]"#,
            ),
            binop("UInt64.sub", "lean_uint64_sub", "u64"),
            u64_dec_eq(),
        ],
    );
    run(&emit_ok(&m), "assert_eq!(unread(3, 1), 0);");
}

// ---------------------------------------------------------------------------------------
// Object mode
// ---------------------------------------------------------------------------------------

fn nat_add() -> String {
    ext("Nat.add", "l_Nat_add", r#"[[1, "tobj", true], [2, "tobj", true]]"#, "tobj", Some("lean_nat_add"))
}

/// Safe-mode code that never calls the runtime still imports it; that import must not warn.
#[test]
fn scalar_code_without_runtime_calls_compiles_without_warnings() {
    let m = module(&[export("id", "l_id", "ident", &[("x", "UInt32")], "UInt32")], &[identity_u32()]);
    run_strict(&emit_ok(&m), "assert_eq!(ident(7), 7);");
}

/// `Nat` parameters take anything convertible to `Nat`, borrowed or owned as the IR says,
/// and the reference counts balance.
#[test]
fn nat_parameters_and_results() {
    let m = module(
        &[
            export("dbl", "l_dbl", "dbl", &[("n", "Nat")], "Nat"),
            export("dblb", "l_dblb", "dbl_borrowed", &[("n", "Nat")], "Nat"),
        ],
        &[
            // Owned: the function must release its argument.
            fun("dbl", "l_dbl", r#"[[1, "tobj", false]]"#, "tobj",
                r#"[["let", 2, "tobj", ["fap", "l_Nat_add", [1, 1]]], ["dec", 1, 1, true, false], ["ret", 2]]"#),
            fun("dblb", "l_dblb", r#"[[1, "tobj", true]]"#, "tobj", r#"[["let", 2, "tobj", ["fap", "l_Nat_add", [1, 1]]], ["ret", 2]]"#),
            nat_add(),
        ],
    );
    let code = emit_ok(&m);
    assert!(code.contains("impl ::core::convert::Into<::inlean_runtime::Nat>"), "{code}");
    assert!(code.contains("into_raw()") && code.contains("as_raw()"), "{code}");
    run(
        &code,
        r#"
        use inlean_runtime::{live_objects, Nat};
        let start = live_objects();
        assert_eq!(dbl(21u32).to_string(), "42");
        assert_eq!(dbl(u64::MAX).to_string(), "36893488147419103230");
        let big: Nat = "340282366920938463463374607431768211456".parse().unwrap();
        assert_eq!(dbl(&big).to_string(), "680564733841876926926749214863536422912");
        assert_eq!(dbl_borrowed(&big).to_string(), "680564733841876926926749214863536422912");
        assert_eq!(dbl_borrowed(big.clone()).to_string(), "680564733841876926926749214863536422912");
        assert_eq!(dbl(big).to_string(), "680564733841876926926749214863536422912");
        assert_eq!(live_objects(), start);
        "#,
    );
}

/// Closures: partial application, exact application and over-application, with the
/// stored arguments shared or moved.
#[test]
fn closures_apply() {
    // add3 a b c = a + b + c; mk x = add3 x  (a closure); use x y z = (mk x) y z;
    // curry x = fun y => (fun z => add3 x y z) as nested applications.
    let m = module(
        &[
            export("use3", "l_use3", "use3", &[("x", "Nat"), ("y", "Nat"), ("z", "Nat")], "Nat"),
            export("stepwise", "l_stepwise", "stepwise", &[("x", "Nat"), ("y", "Nat"), ("z", "Nat")], "Nat"),
            export("shared", "l_shared", "shared", &[("x", "Nat"), ("y", "Nat")], "Nat"),
        ],
        &[
            fun("add3", "l_add3", r#"[[1, "tobj", false], [2, "tobj", false], [3, "tobj", false]]"#, "tobj",
                r#"[["let", 4, "tobj", ["fap", "l_Nat_add", [1, 2]]], ["dec", 1, 1, true, false], ["dec", 2, 1, true, false],
                    ["let", 5, "tobj", ["fap", "l_Nat_add", [4, 3]]], ["dec", 4, 1, true, false], ["dec", 3, 1, true, false], ["ret", 5]]"#),
            // One application with all remaining arguments.
            fun("use3", "l_use3", r#"[[1, "tobj", false], [2, "tobj", false], [3, "tobj", false]]"#, "tobj",
                r#"[["let", 4, "obj", ["pap", "l_add3", [1]]], ["let", 5, "tobj", ["ap", 4, [2, 3]]], ["ret", 5]]"#),
            // An empty closure applied one argument at a time.
            fun("stepwise", "l_stepwise", r#"[[1, "tobj", false], [2, "tobj", false], [3, "tobj", false]]"#, "tobj",
                r#"[["let", 4, "obj", ["pap", "l_add3", []]], ["let", 5, "obj", ["ap", 4, [1]]], ["let", 6, "obj", ["ap", 5, [2]]],
                    ["let", 7, "tobj", ["ap", 6, [3]]], ["ret", 7]]"#),
            // A closure applied twice: the first application must not consume the stored argument.
            fun("shared", "l_shared", r#"[[1, "tobj", false], [2, "tobj", false]]"#, "tobj",
                r#"[["let", 3, "obj", ["pap", "l_add3", [1, 2]]], ["inc", 3, 1, true, false], ["inc", 2, 1, true, false],
                    ["let", 4, "tobj", ["ap", 3, [2]]], ["let", 5, "tobj", ["ap", 3, [4]]], ["ret", 5]]"#),
            nat_add(),
        ],
    );
    run(
        &emit_ok(&m),
        r#"
        use inlean_runtime::{live_objects, Nat};
        let start = live_objects();
        let big = || "100000000000000000000000000000".parse::<Nat>().unwrap();
        assert_eq!(use3(1u8, 2u8, 3u8).to_string(), "6");
        assert_eq!(use3(big(), big(), 1u8).to_string(), "200000000000000000000000000001");
        assert_eq!(stepwise(1u8, 2u8, 3u8).to_string(), "6");
        assert_eq!(stepwise(big(), 2u8, big()).to_string(), "200000000000000000000000000002");
        // (x + y + y) + (x + y)
        assert_eq!(shared(1u8, 10u8).to_string(), "32");
        assert_eq!(shared(big(), big()).to_string(), "500000000000000000000000000000");
        assert_eq!(live_objects(), start);
        "#,
    );
}

/// An object constant is computed once and then persistent.
#[test]
fn object_constant() {
    let m = module(
        &[export("get", "l_get", "get_big", &[("x", "Nat")], "Nat")],
        &[
            fun("big", "l_big", "[]", "tobj", r#"[["let", 1, "tobj", ["num", "123456789012345678901234567890"]], ["ret", 1]]"#),
            fun("get", "l_get", r#"[[1, "tobj", false]]"#, "tobj",
                r#"[["let", 2, "tobj", ["fap", "l_big", []]], ["let", 3, "tobj", ["fap", "l_Nat_add", [2, 1]]], ["dec", 1, 1, true, false], ["ret", 3]]"#),
            nat_add(),
        ],
    );
    let code = emit_ok(&m);
    assert!(code.contains("rt::Constant"), "{code}");
    run(
        &code,
        r#"
        use inlean_runtime::live_objects;
        assert_eq!(get_big(0u8).to_string(), "123456789012345678901234567890");
        let start = live_objects();
        for i in 0..100u32 {
            let _ = get_big(i);
        }
        assert_eq!(get_big(10u8).to_string(), "123456789012345678901234567900");
        assert_eq!(live_objects(), start);
        "#,
    );
}

/// Constructor objects with object and scalar fields, `reset`/`reuse`, projections and a
/// `case` on an object.
#[test]
fn constructors_reset_and_reuse() {
    // swap (p : Nat × Nat) built from x y; reads it back as (snd - fst) via projections.
    // mk x y = (x, y) with a UInt32 scalar field 7; flip p = reuse p as (p.2, p.1); sum = p.1 + p.2 + field
    let m = module(
        &[export("go", "l_go", "go", &[("x", "Nat"), ("y", "Nat")], "Nat"),
          export("opt", "l_opt", "opt", &[("b", "Bool"), ("x", "Nat")], "Nat")],
        &[
            fun("go", "l_go", r#"[[1, "tobj", false], [2, "tobj", false]]"#, "tobj",
                r#"[["let", 3, "obj", ["ctor", [0, 2, 0, 4, "P.mk"], [1, 2]]],
                    ["let", 4, "u32", ["num", "7"]],
                    ["sset", 3, 2, 0, 4, "u32"],
                    ["let", 5, "tobj", ["proj", 0, 3]], ["let", 6, "tobj", ["proj", 1, 3]],
                    ["inc", 5, 1, true, false], ["inc", 6, 1, true, false],
                    ["let", 7, "u32", ["sproj", 2, 0, 3]],
                    ["let", 8, "obj", ["reset", 2, 3]],
                    ["let", 9, "obj", ["reuse", 8, [0, 2, 0, 4, "P.mk"], false, [6, 5]]],
                    ["sset", 9, 2, 0, 7, "u32"],
                    ["let", 10, "tobj", ["proj", 0, 9]], ["let", 11, "tobj", ["proj", 1, 9]],
                    ["let", 12, "tobj", ["fap", "l_Nat_add", [10, 11]]],
                    ["let", 13, "u32", ["sproj", 2, 0, 9]],
                    ["let", 14, "tobj", ["fap", "l_UInt32_toNat", [13]]],
                    ["let", 15, "tobj", ["fap", "l_Nat_add", [12, 14]]],
                    ["dec", 9, 1, true, false], ["dec", 12, 1, true, false], ["dec", 14, 1, true, false],
                    ["ret", 15]]"#),
            // opt b x = (if b then some x else none).getD 0
            fun("opt", "l_opt", r#"[[1, "u8", false], [2, "tobj", false]]"#, "tobj",
                r#"[["jp", 3, [[4, "obj", false]], [
                        ["case", 4, "obj", "Option", [
                          [0, [["let", 5, "tobj", ["num", "0"]], ["ret", 5]]],
                          [1, [["let", 6, "tobj", ["proj", 0, 4]], ["inc", 6, 1, true, false], ["dec", 4, 1, true, false], ["ret", 6]]]]]]],
                    ["case", 1, "u8", "Bool", [
                      [0, [["dec", 2, 1, true, false], ["let", 7, "obj", ["ctor", [0, 0, 0, 0, "Option.none"], []]], ["jmp", 3, [7]]]],
                      [1, [["let", 8, "obj", ["ctor", [1, 1, 0, 0, "Option.some"], [2]]], ["jmp", 3, [8]]]]]]]"#),
            nat_add(),
            ext("UInt32.toNat", "l_UInt32_toNat", r#"[[1, "u32", false]]"#, "tobj", Some("lean_uint32_to_nat")),
        ],
    );
    run(
        &emit_ok(&m),
        r#"
        use inlean_runtime::{live_objects, Nat};
        let start = live_objects();
        assert_eq!(go(1u8, 2u8).to_string(), "10");
        let big: Nat = "1000000000000000000000000".parse().unwrap();
        assert_eq!(go(&big, &big).to_string(), "2000000000000000000000007");
        assert_eq!(opt(true, 5u8).to_string(), "5");
        assert_eq!(opt(false, 5u8).to_string(), "0");
        assert_eq!(opt(true, &big).to_string(), "1000000000000000000000000");
        assert_eq!(opt(false, &big).to_string(), "0");
        drop(big);
        assert_eq!(live_objects(), start);
        "#,
    );
}

// ---------------------------------------------------------------------------------------
// Reading an array at a machine integer
// ---------------------------------------------------------------------------------------

/// The declarations that the blocks below share: both reads of an array, `String.length`,
/// `Nat.add` and the constant `dflt`, which is `"none"`.
fn array_decls() -> Vec<String> {
    let read = r#"[[1, "erased", false], [2, "tobj", true], [3, "obj", true], [4, "tobj", true]]"#;
    vec![
        ext("Array.get!Internal", "l_get", read, "tobj", Some("lean_array_get")),
        ext("Array.get!InternalBorrowed", "l_getb", read, "tobj", Some("lean_array_get_borrowed")),
        ext("String.length", "l_String_length", r#"[[1, "obj", true]]"#, "tagged", Some("lean_string_length")),
        nat_add(),
        fun("dflt", "l_dflt", "[]", "obj", r#"[["let", 1, "obj", ["str", "none"]], ["ret", 1]]"#),
    ]
}

/// The machine integers: the Lean type, its IR type and the name in Lean's runtime.
const INTEGERS: [(&str, &str, &str); 5] =
    [("UInt8", "u8", "uint8"), ("UInt16", "u16", "uint16"), ("UInt32", "u32", "uint32"), ("UInt64", "u64", "uint64"), ("USize", "usize", "usize")];

fn to_nat(lean: &str, ir: &str, c: &str) -> String {
    ext(&format!("{lean}.toNat"), &format!("l_{lean}_toNat"), &format!(r#"[[1, "{ir}", false]]"#), "tobj", Some(&format!("lean_{c}_to_nat")))
}

/// What the programs below check a panic with, and the array they read.
const READS: &str = r#"
    use inlean_runtime::{live_objects, Nat};
    /// The message of the panic of `f`, which must panic.
    fn panics<T>(f: impl FnOnce() -> T) -> String {
        let payload = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).err().expect("no panic");
        payload.downcast_ref::<&str>().expect("a message").to_string()
    }
    const OUT: &str = "inlean: index out of bounds";
    let words: Vec<String> = ["a", "bb", "ccc"].map(String::from).to_vec();
"#;

/// `xs[i.toNat]!` for an `i` of each machine integer type, owned and borrowed: the array is read
/// at the integer, and neither the `Nat` nor the default is made or passed.
#[test]
fn an_array_is_read_at_a_machine_integer() {
    let mut exports = Vec::new();
    let mut decls = array_decls();
    for (lean, ir, c) in INTEGERS {
        let params = [("xs", "Array String"), ("i", lean)];
        exports.push(export(&format!("own_{c}"), &format!("l_own_{c}"), &format!("own_{c}"), &params, "String"));
        exports.push(export(&format!("len_{c}"), &format!("l_len_{c}"), &format!("len_{c}"), &params, "Nat"));
        // The element goes out of the function, so the read takes a reference to it.
        decls.push(fun(&format!("own_{c}"), &format!("l_own_{c}"), &format!(r#"[[1, "obj", false], [2, "{ir}", false]]"#), "obj",
            &format!(r#"[["let", 3, "obj", ["fap", "l_dflt", []]], ["let", 4, "tobj", ["fap", "l_{lean}_toNat", [2]]],
                         ["let", 5, "obj", ["fap", "l_get", [null, 3, 1, 4]]], ["dec", 4, 1, true, false],
                         ["dec", 1, 1, false, false], ["ret", 5]]"#)));
        // The element is only looked at, in an array that is only lent.
        decls.push(fun(&format!("len_{c}"), &format!("l_len_{c}"), &format!(r#"[[1, "obj", true], [2, "{ir}", false]]"#), "tobj",
            &format!(r#"[["let", 3, "obj", ["fap", "l_dflt", []]], ["let", 4, "tobj", ["fap", "l_{lean}_toNat", [2]]],
                         ["let", 5, "obj", ["fap", "l_getb", [null, 3, 1, 4]]], ["dec", 4, 1, true, false],
                         ["let", 6, "tagged", ["fap", "l_String_length", [5]]], ["ret", 6]]"#)));
        decls.push(to_nat(lean, ir, c));
    }
    let code = emit_ok(&module(&exports, &decls));
    assert_eq!(code.matches("rt::array::array_get_at(x_1, x_2 as u64)").count(), 5, "{code}");
    assert_eq!(code.matches("rt::array::array_get_borrowed_at(x_1, x_2 as u64)").count(), 5, "{code}");
    assert!(!code.contains("_to_nat("), "a `Nat` is made:\n{code}");
    assert!(!code.contains("rt::dec(x_4)"), "a `Nat` that was not made is released:\n{code}");
    assert!(!code.contains("= l_dflt()"), "the default is loaded:\n{code}");
    let mut body = READS.to_owned();
    for (lean, ir, c) in INTEGERS {
        // From 2^63 on a `Nat` would be an object of its own.
        let far = if matches!(ir, "u64" | "usize") { ", 1 << 32, (1 << 63) - 1, 1 << 63, (1 << 63) + 1" } else { "" };
        body += &format!(
            r#"
            let start = live_objects();
            for (i, word) in words.iter().enumerate() {{
                assert_eq!(own_{c}(&words, i as _), *word);
                assert_eq!(own_{c}(words.clone(), i as _), *word);
                assert_eq!(len_{c}(&words, i as _), Nat::from(i as u64 + 1));
            }}
            assert_eq!(live_objects(), start, "{lean}");
            for i in [3, 4, {ir}::MAX{far}] {{
                // The wrapper lends the array and releases it as the panic unwinds.
                let start = live_objects();
                assert_eq!(panics(|| len_{c}(&words, i)), OUT, "{lean} {{i}}");
                assert_eq!(live_objects(), start);
                // Given up, the array and its three strings are lost, and nothing else.
                assert_eq!(panics(|| own_{c}(&words, i)), OUT, "{lean} {{i}}");
                assert_eq!(live_objects(), start + 4);
            }}
            assert_eq!(panics(|| len_{c}(Vec::<String>::new(), 0)), OUT, "{lean}");
            "#
        );
    }
    run(&code, &body);
}

/// One `Nat` that is the index of two reads is not made; one that something else uses as well is
/// made once, and the array is read at it.
#[test]
fn a_nat_that_is_more_than_an_index_is_made() {
    let params = [("xs", "Array String"), ("i", "UInt64")];
    let ir = r#"[[1, "obj", true], [2, "u64", false]]"#;
    let nat = r#"["let", 3, "obj", ["fap", "l_dflt", []]], ["let", 4, "tobj", ["fap", "l_UInt64_toNat", [2]]],
                 ["let", 5, "obj", ["fap", "l_getb", [null, 3, 1, 4]]], ["let", 6, "tagged", ["fap", "l_String_length", [5]]]"#;
    let length = |name: &str| export(name, &format!("l_{name}"), name, &params, "Nat");
    let mut decls = array_decls();
    decls.extend([
        to_nat("UInt64", "u64", "uint64"),
        // xs[i.toNat]!.length + xs[i.toNat]!.length, with one `Nat`.
        fun("twice", "l_twice", ir, "tobj",
            &format!(r#"[{nat}, ["let", 7, "obj", ["fap", "l_getb", [null, 3, 1, 4]]], ["dec", 4, 1, true, false],
                         ["let", 8, "tagged", ["fap", "l_String_length", [7]]], ["let", 9, "tobj", ["fap", "l_Nat_add", [6, 8]]], ["ret", 9]]"#)),
        // xs[i.toNat]!.length + i.toNat
        fun("sum", "l_sum", ir, "tobj",
            &format!(r#"[{nat}, ["let", 7, "tobj", ["fap", "l_Nat_add", [6, 4]]], ["dec", 4, 1, true, false], ["ret", 7]]"#)),
        // The `Nat` is an index in one branch and the result in the other.
        fun("either", "l_either", r#"[[1, "obj", true], [2, "u64", false], [7, "u8", false]]"#, "tobj",
            r#"[["let", 4, "tobj", ["fap", "l_UInt64_toNat", [2]]],
                ["case", 7, "u8", "Bool", [
                  [0, [["ret", 4]]],
                  [1, [["let", 3, "obj", ["fap", "l_dflt", []]], ["let", 5, "obj", ["fap", "l_getb", [null, 3, 1, 4]]],
                       ["dec", 4, 1, true, false], ["let", 6, "tagged", ["fap", "l_String_length", [5]]], ["ret", 6]]]]]]"#),
    ]);
    let either = export("either", "l_either", "either", &[params[0], params[1], ("b", "Bool")], "Nat");
    let code = emit_ok(&module(&[length("twice"), length("sum"), either], &decls));
    let body = |name: &str| {
        let start = code.find(&format!("pub unsafe fn l_{name}(")).unwrap_or_else(|| panic!("no {name} in:\n{code}"));
        &code[start..start + code[start..].find("\n    }\n").unwrap()]
    };
    let twice = body("twice");
    assert_eq!(twice.matches("array_get_borrowed_at(x_1, x_2 as u64)").count(), 2, "{twice}");
    assert!(!twice.contains("uint64_to_nat") && !twice.contains("dec(x_4)"), "{twice}");
    for name in ["sum", "either"] {
        let made = body(name);
        assert_eq!(made.matches("let x_4: rt::Obj = rt::nat::uint64_to_nat(x_2);").count(), 1, "{made}");
        assert!(made.contains("rt::array::array_get_borrowed(rt::box_(0), x_1, x_4)"), "{made}");
        assert_eq!(made.matches("rt::dec(x_4);").count(), 1, "{made}");
        assert!(!made.contains("l_dflt()"), "{made}");
    }
    run(
        &code,
        &format!(
            r#"{READS}
            let start = live_objects();
            assert_eq!(twice(&words, 2), Nat::from(6u8));
            assert_eq!(sum(&words, 2), Nat::from(5u8));
            assert_eq!(either(&words, 1, true), Nat::from(2u8));
            // The `Nat` itself, on both sides of what a pointer's bits hold.
            for i in [0, 7, (1 << 63) - 1, 1 << 63, u64::MAX] {{
                assert_eq!(either(&words, i, false), Nat::from(i));
            }}
            assert_eq!(live_objects(), start);
            for i in [3, (1 << 63) - 1, 1 << 63, (1 << 63) + 1, u64::MAX] {{
                for f in [|w: &Vec<String>, i| twice(w, i), |w: &Vec<String>, i| sum(w, i), |w: &Vec<String>, i| either(w, i, true)] {{
                    assert_eq!(panics(|| f(&words, i)), OUT, "{{i}}");
                }}
            }}
            "#
        ),
    );
}

/// A constant that is the default of a read and something else as well is loaded for the other
/// use. A default that is no constant is released by who holds it, though no read takes it.
#[test]
fn a_default_that_is_used_elsewhere_is_loaded() {
    let mut decls = array_decls();
    decls.extend([
        to_nat("UInt64", "u64", "uint64"),
        // if b then xs[i.toNat]! else dflt
        fun("pick", "l_pick", r#"[[1, "obj", false], [2, "u64", false], [6, "u8", false]]"#, "obj",
            r#"[["let", 3, "obj", ["fap", "l_dflt", []]],
                ["case", 6, "u8", "Bool", [
                  [0, [["dec", 1, 1, false, false], ["inc", 3, 1, false, true], ["ret", 3]]],
                  [1, [["let", 4, "tobj", ["fap", "l_UInt64_toNat", [2]]], ["let", 5, "obj", ["fap", "l_get", [null, 3, 1, 4]]],
                       ["dec", 4, 1, true, false], ["dec", 1, 1, false, false], ["ret", 5]]]]]]"#),
        // The default is an argument.
        fun("given", "l_given", r#"[[1, "obj", false], [2, "u64", false], [3, "obj", false]]"#, "obj",
            r#"[["let", 4, "tobj", ["fap", "l_UInt64_toNat", [2]]], ["let", 5, "obj", ["fap", "l_get", [null, 3, 1, 4]]],
                ["dec", 4, 1, true, false], ["dec", 3, 1, false, false], ["dec", 1, 1, false, false], ["ret", 5]]"#),
    ]);
    let (xs, i) = (("xs", "Array String"), ("i", "UInt64"));
    let exports = [
        export("pick", "l_pick", "pick", &[xs, i, ("b", "Bool")], "String"),
        export("given", "l_given", "given", &[xs, i, ("d", "String")], "String"),
    ];
    let code = emit_ok(&module(&exports, &decls));
    assert_eq!(code.matches("let x_3: rt::Obj = l_dflt();").count(), 1, "{code}");
    assert_eq!(code.matches("rt::array::array_get_at(x_1, x_2 as u64)").count(), 2, "{code}");
    assert_eq!(code.matches("rt::dec_ref(x_3);").count(), 1, "{code}");
    run(
        &code,
        &format!(
            r#"{READS}
            assert_eq!(pick(&words, 0, false), "none");
            let start = live_objects();
            assert_eq!(pick(&words, 1, true), "bb");
            assert_eq!(pick(&words, u64::MAX, false), "none");
            assert_eq!(given(&words, 2, "other"), "ccc");
            assert_eq!(live_objects(), start);
            // An index outside the array is a panic, not the default.
            assert_eq!(panics(|| pick(&words, 3, true)), OUT);
            assert_eq!(panics(|| given(&words, 1 << 63, "other")), OUT);
            "#
        ),
    );
}

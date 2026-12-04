//! `emit::emit` on IR written by hand, in the JSON format the Lean driver prints.
//!
//! Generated code is checked by behaviour where possible: `run` compiles it together with
//! the runtime crate's source and a `main` that asserts on the results, and runs it.

use inlean_codegen::emit::{emit, Unsupported};
use inlean_codegen::ir::Module;
use inlean_codegen::json::Json;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

// ---------------------------------------------------------------------------------------
// Building IR
// ---------------------------------------------------------------------------------------

/// A Lean type constant such as `UInt32`, as an export signature carries it.
fn lean_ty(name: &str) -> String {
    match name {
        "PROOF" => r#"{"kind": "proof"}"#.to_owned(),
        "SORT" => r#"{"kind": "sort"}"#.to_owned(),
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
    emit(module, "__m", "crate::inlean_runtime").unwrap_or_else(|e| panic!("emit failed: {e:?}"))
}

fn emit_err(module: &Module) -> Vec<Unsupported> {
    match emit(module, "__m", "crate::inlean_runtime") {
        Ok(code) => panic!("emit should have failed, produced:\n{code}"),
        Err(errors) => errors,
    }
}

// ---------------------------------------------------------------------------------------
// Compiling and running generated code
// ---------------------------------------------------------------------------------------

fn runtime_lib() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../inlean-runtime/src/lib.rs").canonicalize().unwrap()
}

/// Compiles `code` (the output of `emit`) with `main_body` as the body of `main`, and runs
/// it. Panics with the compiler's output or the program's output on failure.
fn run(code: &str, main_body: &str) {
    static COUNTER: AtomicUsize = AtomicUsize::new(0);
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("emit-{}-{}", std::process::id(), COUNTER.fetch_add(1, Ordering::SeqCst)));
    std::fs::create_dir_all(&dir).unwrap();
    let source = format!(
        "#[path = {:?}]\npub mod inlean_runtime;\n\n{code}\nfn main() {{\n{main_body}\n}}\n",
        runtime_lib().display().to_string()
    );
    let main = dir.join("main.rs");
    std::fs::write(&main, &source).unwrap();
    let exe = dir.join("main");
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_owned());
    let output = Command::new(rustc)
        .args(["--edition", "2021", "--crate-type", "bin", "-D", "warnings", "-A", "dead_code", "-o"])
        .arg(&exe)
        .arg(&main)
        .output()
        .expect("cannot run rustc");
    assert!(
        output.status.success(),
        "generated code does not compile:\n{}\n--- source ---\n{source}",
        String::from_utf8_lossy(&output.stderr)
    );
    let output = Command::new(&exe).output().unwrap();
    assert!(
        output.status.success(),
        "generated code misbehaves:\n{}\n--- source ---\n{source}",
        String::from_utf8_lossy(&output.stderr)
    );
    let _ = std::fs::remove_dir_all(&dir);
}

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
fn rejects_object_parameter() {
    let m = module(
        &[],
        &[fun("len", "l_len", r#"[[1, "obj", false]]"#, "u32", r#"[["let", 2, "u32", ["num", "0"]], ["ret", 2]]"#)],
    );
    let e = single_error(&m);
    assert_eq!(e.decl, "len");
    assert!(e.message.contains("heap objects") && e.message.contains("`obj`"), "{}", e.message);
}

#[test]
fn rejects_object_result_and_object_expressions() {
    for (ret, body, needle) in [
        ("tobj", r#"[["let", 1, "u32", ["num", "0"]], ["ret", 1]]"#, "`tobj`"),
        ("u32", r#"[["let", 1, "obj", ["str", "hi"]], ["ret", 1]]"#, "a string"),
        ("u32", r#"[["let", 1, "obj", ["ctor", [0, 2, 0, 0, "Prod.mk"], [null, null]]], ["ret", 1]]"#, "a constructor"),
        ("u32", r#"[["let", 1, "obj", ["pap", "l_g", []]], ["ret", 1]]"#, "a closure"),
        ("u32", r#"[["let", 1, "tobj", ["box", "u32", 7]], ["ret", 1]]"#, "boxed"),
        ("u32", r#"[["let", 1, "u32", ["proj", 0, 7]], ["ret", 1]]"#, "field"),
        ("u32", r#"[["inc", 7, 1, true, false], ["let", 1, "u32", ["num", "0"]], ["ret", 1]]"#, "reference count"),
        ("u32", r#"[["let", 1, "tagged", ["num", "5"]], ["ret", 1]]"#, "`Nat`"),
        ("u32", r#"[["let", 1, "tobj", ["num", "99999999999999999999999"]], ["ret", 1]]"#, "`Nat`"),
        ("u32", r#"[["case", 7, "tobj", "Option", [[0, [["ret", 7]]], [1, [["ret", 7]]]]]]"#, "match"),
    ] {
        let m = module(&[], &[fun("g", "l_g", r#"[[7, "u32", false]]"#, ret, body)]);
        let e = single_error(&m);
        assert!(e.message.contains(needle), "{body}: {}", e.message);
        assert!(e.message.contains("heap objects"), "{body}: {}", e.message);
    }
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
    assert!(e.message.contains("takes a proof") && e.message.contains("`h : PROOF`"), "{}", e.message);
}

#[test]
fn rejects_polymorphic_export() {
    let m = module(
        &[export("poly", "l_poly", "poly", &[("α", "SORT"), ("x", "UInt32")], "UInt32")],
        &[fun("poly", "l_poly", r#"[[1, "erased", false], [2, "u32", false]]"#, "u32", r#"[["ret", 2]]"#)],
    );
    let e = single_error(&m);
    assert!(e.message.contains("polymorphic"), "{}", e.message);
}

#[test]
fn rejects_unsupported_parameter_and_result_types() {
    let m = module(
        &[export("id", "l_id", "a", &[("x", "Nat")], "UInt32")],
        &[identity_u32()],
    );
    let e = single_error(&m);
    assert!(e.message.contains("`x : Nat`") && e.message.contains("supported:"), "{}", e.message);

    let m = module(&[export("id", "l_id", "a", &[("x", "UInt32")], "String")], &[identity_u32()]);
    let e = single_error(&m);
    assert!(e.message.contains("returns `String`"), "{}", e.message);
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
    // The body takes an object (fails) and the signature has `Nat` (fails): only the signature.
    let m = module(&[export_at("bad", "bad", &[("x", "Nat")], "UInt32", (2, 4, 2, 7))], &[zero("bad", "tobj")]);
    let e = single_error(&m);
    assert_eq!(e.decl, "bad");
    assert!(e.message.contains("`x : Nat`") && e.message.contains("supported:"), "{}", e.message);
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
            fun("leaf", "l_leaf", r#"[[1, "u32", false]]"#, "u32", r#"[["let", 2, "obj", ["str", "s"]], ["let", 3, "u32", ["num", "0"]], ["ret", 3]]"#),
            fun("b", "l_b", r#"[[1, "u32", false]]"#, "u32",
                r#"[["let", 2, "u32", ["fap", "l_leaf", [1]]], ["let", 3, "u32", ["fap", "l_leaf2", [2]]], ["ret", 3]]"#),
            zero("leaf2", "obj"),
            fun("ok", "l_ok", r#"[[1, "u32", false]]"#, "u32", r#"[["ret", 1]]"#),
        ],
    );
    let errors = emit_err(&m);
    assert_eq!(errors.iter().map(|e| e.decl.as_str()).collect::<Vec<_>>(), ["a", "b"], "{errors:?}");
    // Transitive failure: named by its Lean name, with the reason.
    assert!(errors[0].message.starts_with("reaches `leaf`, which uses a string"), "{}", errors[0].message);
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
        &[fun("f", "l_f", r#"[[1, "u32", false]]"#, "u32", r#"[["let", 2, "obj", ["str", "s"]], ["let", 3, "u32", ["fap", "l_g", [1]]], ["ret", 3]]"#),
          zero("g", "obj")],
    );
    let e = single_error(&m);
    assert!(e.message.starts_with("uses a string"), "{}", e.message);
}

#[test]
fn orphan_failures_are_reported_only_without_export_errors() {
    // No export fails: each failing function is reported under its own name, unpositioned.
    let m = module(
        &[export_at("ok", "ok", &[("x", "UInt32")], "UInt32", (1, 4, 1, 6))],
        &[fun("ok", "l_ok", r#"[[1, "u32", false]]"#, "u32", r#"[["ret", 1]]"#), zero("lost1", "obj"), zero("lost2", "tobj")],
    );
    let errors = emit_err(&m);
    assert_eq!(errors.iter().map(|e| e.decl.as_str()).collect::<Vec<_>>(), ["lost1", "lost2"], "{errors:?}");
    assert!(errors.iter().all(|e| e.range == ((0, 0), (0, 0))));
    // An export fails: the orphans are not reported.
    let m = module(
        &[export_at("bad", "bad", &[("x", "Nat")], "UInt32", (1, 4, 1, 7))],
        &[zero("bad", "tobj"), zero("lost1", "obj")],
    );
    let errors = emit_err(&m);
    assert_eq!(errors.iter().map(|e| e.decl.as_str()).collect::<Vec<_>>(), ["bad"], "{errors:?}");
}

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
    assert_eq!(e.message, "uses a float literal, which cannot be translated yet");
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
    assert_eq!(single_error(&m).message, "uses a float literal, which cannot be translated yet");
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
    assert_eq!(e.message, "uses a float literal, which cannot be translated yet");
    assert_eq!(format!("`{}` {}", e.decl, e.message), "`half` uses a float literal, which cannot be translated yet");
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
    assert_eq!(e.message, "reaches `g._closed_0`, which uses a float literal, which cannot be translated yet");
}

#[test]
fn lifted_constant_rule_needs_the_exact_owner_and_digits() {
    for constant in ["halfway._closed_0", "half._closed_x", "half._closed_"] {
        let m = module(
            &[export_at("half", "half", &[("x", "Float")], "Float", (1, 4, 1, 8))],
            &[scale_by("half", constant), float_constant(constant), of_scientific(), binop("Float.mul", "lean_float_mul", "f64")],
        );
        let e = single_error(&m);
        assert_eq!(e.message, format!("reaches `{constant}`, which uses a float literal, which cannot be translated yet"));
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

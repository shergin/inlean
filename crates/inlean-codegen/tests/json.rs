use inlean_codegen::json::Json;

fn s(text: &str) -> Json {
    Json::Str(text.to_owned())
}

#[test]
fn scalars() {
    assert_eq!(Json::parse("null"), Ok(Json::Null));
    assert_eq!(Json::parse("true"), Ok(Json::Bool(true)));
    assert_eq!(Json::parse("false"), Ok(Json::Bool(false)));
    assert_eq!(Json::parse("0"), Ok(Json::Num(0.0)));
    assert_eq!(Json::parse("-12"), Ok(Json::Num(-12.0)));
    assert_eq!(Json::parse("3.25"), Ok(Json::Num(3.25)));
    assert_eq!(Json::parse("1e3"), Ok(Json::Num(1000.0)));
    assert_eq!(Json::parse("-2.5E-1"), Ok(Json::Num(-0.25)));
    assert_eq!(Json::parse("\"\""), Ok(s("")));
    assert_eq!(Json::parse("  \t\r\n 42 \n"), Ok(Json::Num(42.0)));
}

#[test]
fn string_escapes() {
    assert_eq!(Json::parse(r#""a\"b\\c\/d""#), Ok(s("a\"b\\c/d")));
    assert_eq!(Json::parse(r#""\b\f\n\r\t""#), Ok(s("\u{8}\u{c}\n\r\t")));
    assert_eq!(Json::parse(r#""\u0041\u00e9\u4e2d""#), Ok(s("Aé中")));
    assert_eq!(Json::parse(r#""\u0000""#), Ok(s("\0")));
    assert_eq!(Json::parse(r#""\uFFFF""#), Ok(s("\u{ffff}")));
    // Raw UTF-8 passes through unchanged.
    assert_eq!(Json::parse("\"∀ x, x ≤ x 🦀\""), Ok(s("∀ x, x ≤ x 🦀")));
}

#[test]
fn surrogate_pairs() {
    assert_eq!(Json::parse(r#""\ud83e\udd80""#), Ok(s("🦀")));
    assert_eq!(Json::parse(r#""\uD800\uDC00""#), Ok(s("\u{10000}")));
    assert_eq!(Json::parse(r#""\uDBFF\uDFFF""#), Ok(s("\u{10ffff}")));
    assert_eq!(Json::parse(r#""x\ud83e\udd80y""#), Ok(s("x🦀y")));
}

#[test]
fn unpaired_surrogates_are_errors() {
    for text in [
        r#""\ud83e""#,        // high surrogate alone
        r#""\ud83ex""#,       // high surrogate followed by text
        r#""\udd80""#,        // low surrogate alone
        r#""\ud83e\u0041""#,  // high surrogate followed by a non-surrogate escape
        r#""\ud83e\ud83e""#,  // two high surrogates
    ] {
        assert!(Json::parse(text).is_err(), "{text} should be rejected");
    }
}

#[test]
fn nesting() {
    let json = Json::parse(r#"{"a": [1, {"b": [true, null, []]}, "c"], "d": {}, "e": {"f": {"g": "h"}}}"#).unwrap();
    let a = json.get("a").and_then(Json::as_arr).unwrap();
    assert_eq!(a.len(), 3);
    assert_eq!(a[0], Json::Num(1.0));
    let b = a[1].get("b").and_then(Json::as_arr).unwrap();
    assert_eq!(b, &[Json::Bool(true), Json::Null, Json::Arr(vec![])]);
    assert_eq!(a[2].as_str(), Some("c"));
    assert_eq!(json.get("d"), Some(&Json::Obj(vec![])));
    assert_eq!(json.get("e").and_then(|e| e.get("f")).and_then(|f| f.get("g")).and_then(Json::as_str), Some("h"));
    assert_eq!(json.get("missing"), None);
}

#[test]
fn object_keeps_field_order_and_finds_first_duplicate() {
    let json = Json::parse(r#"{"z": 1, "a": 2, "z": 3}"#).unwrap();
    let Json::Obj(fields) = &json else { panic!("not an object") };
    assert_eq!(fields.iter().map(|(k, _)| k.as_str()).collect::<Vec<_>>(), ["z", "a", "z"]);
    assert_eq!(json.get("z"), Some(&Json::Num(1.0)));
}

#[test]
fn deep_nesting_within_limit() {
    let depth = 1000;
    let text = format!("{}{}", "[".repeat(depth), "]".repeat(depth));
    let mut json = &Json::parse(&text).unwrap();
    for _ in 1..depth {
        json = &json.as_arr().unwrap()[0];
    }
    assert_eq!(json, &Json::Arr(vec![]));
}

#[test]
fn accessors() {
    assert_eq!(Json::Num(7.0).as_u32(), Some(7));
    assert_eq!(Json::Num(0.0).as_u32(), Some(0));
    assert_eq!(Json::Num(4294967295.0).as_u32(), Some(u32::MAX));
    assert_eq!(Json::Num(4294967296.0).as_u32(), None);
    assert_eq!(Json::Num(-1.0).as_u32(), None);
    assert_eq!(Json::Num(1.5).as_u32(), None);
    assert_eq!(Json::Num(f64::NAN).as_u32(), None);
    assert_eq!(s("1").as_u32(), None);
    assert_eq!(Json::Bool(true).as_bool(), Some(true));
    assert_eq!(Json::Null.as_bool(), None);
    assert!(Json::Null.is_null());
    assert!(!Json::Bool(false).is_null());
    assert_eq!(Json::Null.as_str(), None);
    assert_eq!(Json::Null.as_arr(), None);
    assert_eq!(Json::Arr(vec![]).get("a"), None);
}

#[test]
fn errors() {
    for text in [
        "",
        "   ",
        "nul",
        "tru",
        "True",
        "[1,]",
        "[1 2]",
        "[",
        "]",
        "{",
        "{\"a\"}",
        "{\"a\" 1}",
        "{\"a\": 1,}",
        "{a: 1}",
        "{\"a\": 1 \"b\": 2}",
        "\"abc",
        "\"abc\\",
        "\"\\x\"",
        "\"\\u12\"",
        "\"\\u12G4\"",
        "1 2",
        "[] []",
        "-",
        "1-2",
        "+1",
        "'a'",
        "nullx",
    ] {
        let result = Json::parse(text);
        assert!(result.is_err(), "{text:?} parsed as {result:?}");
        assert!(result.unwrap_err().starts_with("invalid JSON at byte "), "{text:?}");
    }
}

#[test]
fn error_reports_position() {
    let err = Json::parse("[1, 2, x]").unwrap_err();
    assert!(err.contains("byte 7"), "{err}");
}

#[test]
fn driver_style_line() {
    let line = r#"{"severity":"error","pos":{"line":3,"column":4},"endPos":null,"data":"unknown identifier 'x'","kind":"","fileName":"/tmp/a.lean"}"#;
    let json = Json::parse(line).unwrap();
    assert_eq!(json.get("severity").and_then(Json::as_str), Some("error"));
    assert_eq!(json.get("pos").and_then(|p| p.get("line")).and_then(Json::as_u32), Some(3));
    assert!(json.get("endPos").unwrap().is_null());
    assert_eq!(json.get("data").and_then(Json::as_str), Some("unknown identifier 'x'"));
}

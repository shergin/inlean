//! Kept apart from `json.rs`: a stack overflow aborts the whole test binary.

use inlean_codegen::json::Json;

/// `Json::parse` promises an error, not a crash, for input nested deeper than its limit.
/// The check must hold on a thread with Rust's default 2 MiB stack, where test threads and
/// most spawned threads run, in an unoptimized build.
#[test]
fn excessive_nesting_is_an_error_not_a_stack_overflow() {
    let result = std::thread::Builder::new()
        .stack_size(2 << 20)
        .spawn(|| {
            let depth = 100_000;
            let text = format!("{}{}", "[".repeat(depth), "]".repeat(depth));
            Json::parse(&text)
        })
        .unwrap()
        .join()
        .unwrap();
    let err = result.unwrap_err();
    assert!(err.contains("nested too deeply"), "{err}");
}

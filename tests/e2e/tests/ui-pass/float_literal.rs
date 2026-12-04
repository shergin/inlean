//! Formerly a must-fail case.
inlean::lean! {
    @[export half]
    def half (x : Float) : Float := x * 0.5
}

fn main() {
    // Formerly rejected: a float literal is built with `Nat` arithmetic at run time.
    assert_eq!(half(3.0), 1.5);
    assert_eq!(half(-1.0), -0.5);
    assert!(half(f64::NAN).is_nan());
}

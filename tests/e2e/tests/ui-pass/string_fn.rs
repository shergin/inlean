//! Formerly a must-fail case.
inlean::lean! {
    @[export greeting_length]
    def greetingLength (x : UInt32) : UInt32 :=
      ("hello" ++ toString x).length.toUInt32
}

fn main() {
    // Formerly rejected: strings are used inside the function.
    assert_eq!(greeting_length(42), 7);
    assert_eq!(greeting_length(0), 6);
    assert_eq!(greeting_length(u32::MAX), 15);
}

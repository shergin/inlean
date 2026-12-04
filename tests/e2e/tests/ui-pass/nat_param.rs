//! Formerly a must-fail case.
inlean::lean! {
    @[export nat_succ]
    def natSucc (n : Nat) : UInt32 := (n + 1).toUInt32
}

fn main() {
    // Formerly rejected: an export taking a `Nat` now crosses as `impl Into<Nat>`.
    assert_eq!(nat_succ(41u8), 42);
    assert_eq!(nat_succ(u64::MAX), 0);
    let big: inlean::Nat = "18446744073709551615".parse().unwrap();
    assert_eq!(nat_succ(&big), 0);
}

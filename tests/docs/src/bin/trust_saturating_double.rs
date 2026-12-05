inlean::lean! {
    @[export saturating_double]
    def saturatingDouble (x : UInt32) : UInt32 :=
      if x <= 2147483647 then 2 * x else 4294967295

    theorem saturatingDouble_max : saturatingDouble 4294967295 = 4294967295 := by decide
}

// The block above, from `docs/guide/trust.md`, is shown alone; this `main` calls it.
fn main() {
    assert_eq!(saturating_double(1000), 2000);
    assert_eq!(saturating_double(4_000_000_000), 4294967295);
}

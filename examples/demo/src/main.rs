inlean::lean! {
    @[export saturating_double]
    def saturatingDouble (x : UInt32) : UInt32 :=
      if x <= 2147483647 then 2 * x else 4294967295

    theorem saturatingDouble_max : saturatingDouble 4294967295 = 4294967295 := by decide
}

fn main() {
    println!("{}", saturating_double(21));
    println!("{}", saturating_double(3_000_000_000));
}

inlean::lean! {
    import Std.Tactic.BVDecide

    @[export saturating_double]
    def saturatingDouble (x : UInt32) : UInt32 :=
      if x <= 2147483647 then 2 * x else 4294967295

    theorem saturatingDouble_ge (x : UInt32) : x <= saturatingDouble x := by
      unfold saturatingDouble; split <;> bv_decide
}

fn main() {}

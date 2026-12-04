inlean::lean! {
    @[export double]
    def double (x : UInt8) : UInt8 := 2 * x

    theorem double_mono (a b : UInt8) (h : a <= b) : double a <= double b := by
      sorry
}

fn main() {}

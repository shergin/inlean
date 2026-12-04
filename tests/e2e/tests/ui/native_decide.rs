inlean::lean! {
    @[export square]
    def square (x : UInt32) : UInt32 := x * x

    theorem square_ten : square 10 = 100 := by native_decide
}

fn main() {}

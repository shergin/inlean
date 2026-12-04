inlean::lean! {
    @[export safe_div]
    def safeDiv (a b : UInt32) (h : b != 0) : UInt32 := a / b
}

fn main() {}

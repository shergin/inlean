macro_rules! wrapped {
    ($($t:tt)*) => { inlean::lean! { $($t)* } };
}

wrapped! {
    @[export double]
    def double (x : UInt8) : UInt8 := 2 * x

    theorem double_wrong : double 3 = 7 := by decide
}

fn main() {}

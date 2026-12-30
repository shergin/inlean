inlean::lean! {
    import Inlean
    import Std.Data.HashMap

    @[export count]
    def count (_v : Inlean.Vec (Std.HashMap Nat String)) : Nat := 0
}

fn main() {}

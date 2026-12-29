inlean::lean! {
    @[export count_of]
    def countOf {t : Type} [BEq t] (x : t) (xs : Array t) : Nat := xs.count x
}

fn main() {}

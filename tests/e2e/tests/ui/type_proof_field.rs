inlean::lean! {
    structure Pos where
      n : Nat
      h : n > 0

    @[export pos_value]
    def posValue (p : Pos) : Nat := p.n
}

fn main() {}

inlean::lean! {
    namespace A
    structure Point where
      x : Nat
    end A

    namespace B
    structure Point where
      y : UInt8
      z : String
    end B

    @[export first_x]
    def firstX (p : A.Point) (q : B.Point) : Nat := p.x + q.y.toNat
}

fn main() {}

inlean::lean! {
    structure Tagged (t : Type) where
      n : Nat

    @[export tagged_n]
    def taggedN (x : Tagged String) : Nat := x.n
}

fn main() {}

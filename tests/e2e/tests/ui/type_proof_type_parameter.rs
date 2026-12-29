inlean::lean! {
    structure Is (t : Type) where
      a : t
      h : t = Array Nat

    @[export mk]
    def mk (a : Array Nat) : Is (Array Nat) := { a := a, h := rfl }

    @[export size_any]
    def sizeAny {t : Type} (s : Is t) : Nat := (cast s.h s.a).size
}

fn main() {}

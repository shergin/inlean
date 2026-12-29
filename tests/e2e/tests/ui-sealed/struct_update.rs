// E0451
inlean::lean! {
    structure Range where
      lo : UInt32
      hi : UInt32
      ok : lo <= hi

    structure Witness : Type where
      h : 1 + 1 = 2

    @[export point]
    def point (x : UInt32) : Range := { lo := x, hi := x, ok := UInt32.le_refl x }

    @[export witness]
    def witness (_n : UInt8) : Witness := { h := rfl }
}

fn main() {
    let _ = Range { lo: 2, ..point(1) };
}

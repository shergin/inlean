inlean::lean! {
    structure T0 where
      seconds : UInt64

    @[export stamp]
    def stamp {t : Type} (value : t) (since : T0) : Prod t T0 := (value, since)
}

fn main() {}

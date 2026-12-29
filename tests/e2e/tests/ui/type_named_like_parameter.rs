inlean::lean! {
    structure T0 where
      seconds : UInt64

    structure Timed (t : Type) where
      value : t
      since : T0

    @[export started_at]
    def startedAt (x : Timed String) : UInt64 := x.since.seconds
}

fn main() {}

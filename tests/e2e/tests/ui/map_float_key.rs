inlean::lean! {
    import Std.Data.HashMap

    structure Reading where
      sensor : String
      value : Float
      deriving BEq

    instance : Hashable Reading := Hashable.mk (fun r => hash r.sensor)

    @[export count_readings]
    def countReadings (m : Std.HashMap Reading Nat) : Nat := m.size
}

fn main() {}

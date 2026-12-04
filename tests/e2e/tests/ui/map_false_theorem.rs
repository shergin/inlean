inlean::lean! {
    import Inlean
    open Inlean

    -- False: inserting an existing key replaces its entry and does not grow the map.
    theorem insert_grows (m : Map Nat Nat) (k v : Nat) : (m.insert k v).size = m.size + 1 := by
      simp [Map.size_eq, Map.Model.insert]

    @[export one] def one (n : Nat) : Nat := n
}

fn main() {}

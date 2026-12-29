inlean::lean! {
    inductive Path (t : Type) where
      | root
      | child (index : Nat) (parent : Path t)

    @[export path_depth]
    def pathDepth : Path String -> Nat
      | .root => 0
      | .child _ parent => pathDepth parent + 1
}

fn main() {}

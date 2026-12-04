inlean::lean! {
    structure Handler where
      name : String
      run : Nat -> Nat

    @[export handler_name]
    def handlerName (h : Handler) : String := h.name
}

fn main() {}

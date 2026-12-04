inlean::lean! {
    @[export greeting_length]
    def greetingLength (x : UInt32) : UInt32 :=
      ("hello" ++ toString x).length.toUInt32
}

fn main() {}

// E0080
use inlean::__rt::{Codec, Value};

inlean::lean! {
    structure Even where
      n : UInt32
      h : n % 2 = 0

    structure Wrapped where
      e : Even

    @[export half]
    def half (w : Wrapped) : UInt32 := w.e.n / 2
}

fn main() {
    let _ = <__WrappedCodec as Codec>::from_lean(Value::from_scalar(3));
}

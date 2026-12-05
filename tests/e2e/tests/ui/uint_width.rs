inlean::lean!(
    r#"
import Inlean

@[export odd_uint]
def oddUInt (x : Inlean.UInt 100) : Inlean.UInt 256 := x.resize 256
"#
);

fn main() {}

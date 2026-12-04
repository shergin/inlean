inlean::lean!("@[export f] def f (x : UInt8) : UInt8 := x\ntheorem t : f 1 = 2 := by decide");

fn main() {}

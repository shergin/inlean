/// `a * b / c` in 128 bits; `None` when `c` is zero or the quotient needs more than 64 bits.
pub fn mul_div(a: u64, b: u64, c: u64) -> Option<u64> {
    if c == 0 {
        return None;
    }
    u64::try_from(a as u128 * b as u128 / c as u128).ok()
}

pub fn shout(text: &str, times: u8) -> String {
    text.to_ascii_uppercase().repeat(times as usize)
}

inlean::lean!(r#"
def mulDivSpec (a b c : BitVec 64) : Option (BitVec 64) :=
  if c.toNat = 0 ∨ 2 ^ 64 ≤ a.toNat * b.toNat / c.toNat then none
  else some (BitVec.ofNat 64 (a.toNat * b.toNat / c.toNat))

@[extern "mul_div"]
def mulDiv (a b c : BitVec 64) : Option (BitVec 64) := mulDivSpec a b c

@[extern "shout"]
def shout (text : @& String) (times : UInt8) : String :=
  times.toNat.fold (fun _ _ acc => acc ++ text.toUpper) ""

@[export quote]
def quote (amount price scale : BitVec 64) : Option (BitVec 64) := mulDiv amount price scale

@[export loud]
def loud (s : String) : String := shout s 2 ++ "!"

theorem quote_zero (x y : BitVec 64) : quote x y 0 = none := by
  simp [quote, mulDiv, mulDivSpec]
"#);

fn main() {
    println!("{:?}", quote(1 << 40, 1 << 20, 1 << 10)); // Some(1125899906842624)
    println!("{}", loud("ab"));                         // ABAB!
}

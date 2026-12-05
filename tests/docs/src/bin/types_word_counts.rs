inlean::lean!(r#"
import Std.Data.HashMap

@[export word_counts]
def wordCounts (words : List String) : Std.HashMap String Nat :=
  words.foldl (fun m w => m.insert w (m.getD w 0 + 1)) {}

@[export xor_bytes]
def xorBytes (data : ByteArray) (key : UInt8) : ByteArray := Id.run do
  let mut out := data
  for i in [0:data.size] do
    out := out.set! i (data.get! i ^^^ key)
  return out
"#);

fn main() {
    let words = ["to", "be", "or", "not", "to", "be"].map(String::from);
    let counts = word_counts(words);                    // the strings are moved in
    println!("{}", counts["to"]);                       // 2
    let secret = xor_bytes(b"hello".to_vec(), 0x2a);    // the Vec is moved in
    println!("{:?}", xor_bytes(secret, 0x2a));          // [104, 101, 108, 108, 111]
}

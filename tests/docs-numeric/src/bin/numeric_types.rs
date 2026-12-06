use inlean_numeric::num_bigint_04::num_bigint::{BigInt, BigUint};
use inlean_numeric::ruint_1::ruint::aliases::U256;

inlean::lean! {
    @[export factorial]
    def factorial (n : Nat) : Nat := (List.range n).foldl (fun acc i => acc * (i + 1)) 1

    @[export balance]
    def balance (entries : List Int) : Int := entries.foldl (fun sum x => sum + x) 0

    @[export wrapping_add]
    def wrappingAdd (a b : BitVec 256) : BitVec 256 := a + b
}

fn main() {
    let n = BigUint::from(40u32);
    println!("{}", factorial(&n));          // 815915283247897734345611269596115894272000000000
    let entries = vec![BigInt::from(-7), -(BigInt::from(1u8) << 100u32)];
    println!("{}", balance(&entries));      // -1267650600228229401496703205383
    let sum = wrapping_add(U256::MAX, U256::from(2));
    println!("{sum}");                      // 1
}

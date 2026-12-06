use std::collections::HashMap;

inlean::lean! {
    import Inlean
    open Inlean

    instantiate HashMap String UInt64
    instantiate Vec String

    @[export total]
    def total (prices : HashMap String UInt64) (order : Vec String) : UInt64 :=
      order.toArray.foldl (fun sum item => sum + (prices.get? item).getD 0) 0

    @[export restock]
    def restock (prices : HashMap String UInt64) (item : String) (price : UInt64) :
        HashMap String UInt64 :=
      prices.insert item price

    theorem restock_get (prices : HashMap String UInt64) (item : String) (price : UInt64) :
        (restock prices item price).get? item = some price := by simp [restock]
}

fn main() {
    let prices = HashMap::from([("tea".to_owned(), 400), ("milk".to_owned(), 120)]);
    let prices = restock(prices, "tea", 450);   // moves in, is changed in place, moves out
    let order = vec!["tea".to_owned(), "milk".to_owned(), "tea".to_owned()];
    println!("{}", total(&prices, &order));    // 1020
}

use std::collections::HashMap;

inlean::lean!(r#"
import Inlean
open Inlean

instantiate HashMap String UInt64
instantiate Vec UInt64

@[export stock_value]
def stockValue (stock : HashMap String UInt64) (price : UInt64) : UInt64 :=
  stock.fold (fun sum _ count => sum + count * price) 0

@[export in_stock]
def inStock (stock : HashMap String UInt64) : HashMap String UInt64 :=
  stock.filter fun _ count => count > 0

@[export evens]
def evens (v : Vec UInt64) : Vec UInt64 := (v.filter (· % 2 == 0)).map (· / 2)

theorem evens_size (v : Vec UInt64) : (evens v).size ≤ v.size := by
  simp [evens, Array.size_filter_le]
"#);

fn main() {
    let stock = HashMap::from([("tea".to_owned(), 3), ("milk".to_owned(), 0)]);
    println!("{}", stock_value(&stock, 400));        // 1200
    println!("{:?}", in_stock(stock));               // {"tea": 3}
    println!("{:?}", evens(vec![1, 2, 3, 4]));       // [1, 2]
}

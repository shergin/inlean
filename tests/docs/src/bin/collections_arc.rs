use std::collections::HashMap;
use std::sync::Arc;

inlean::lean!(r#"
import Inlean
open Inlean

instantiate Vec UInt64 as Arc
instantiate Vec (Vec UInt64)
instantiate HashMap String UInt64 as Arc

@[export row]
def row (rows : Vec (Vec UInt64)) (i : Nat) : Vec UInt64 := rows.getD i {}

@[export with_default]
def withDefault (prices : HashMap String UInt64) (item : String) : HashMap String UInt64 :=
  if prices.contains item then prices else prices.insert item 0
"#);

fn main() {
    let rows = vec![Arc::new(vec![1, 2, 3]), Arc::new(vec![4])];
    let first = row(&rows, 0u8);                 // the same `Vec`, by pointer
    assert!(Arc::ptr_eq(&first, &rows[0]));

    let prices = Arc::new(HashMap::from([("tea".to_owned(), 400)]));
    let same = with_default(&prices, "tea");    // nothing changed: the same map
    assert!(Arc::ptr_eq(&same, &prices));
    let more = with_default(&prices, "milk");   // changed: a copy, `prices` is as it was
    assert_eq!((prices.len(), more.len()), (1, 2));
    let at = Arc::as_ptr(&more);
    let more = with_default(more, "salt");      // given up and unique: changed in place
    assert_eq!((Arc::as_ptr(&more), more.len()), (at, 3));
}

use std::collections::HashMap;

/// Inserts the entries into `m`, one by one and in order, as the model does.
pub fn insert_all(mut m: HashMap<String, u64>, entries: &[(String, u64)]) -> HashMap<String, u64> {
    for (key, value) in entries {
        m.insert(key.clone(), *value);
    }
    m
}

inlean::lean!(r#"
import Inlean
open Inlean

instantiate HashMap String UInt64

def insertAllSpec (m : HashMap String UInt64) (entries : Array (String × UInt64)) :
    HashMap String UInt64 := entries.foldl (fun m e => m.insert e.1 e.2) m

@[extern "insert_all"]
def insertAll (m : HashMap String UInt64) (entries : @& Array (String × UInt64)) :
    HashMap String UInt64 := insertAllSpec m entries

@[export prices_of]
def pricesOf (entries : Array (String × UInt64)) : HashMap String UInt64 := insertAll {} entries

@[export prices_of_model]
def pricesOfModel (entries : Array (String × UInt64)) : HashMap String UInt64 :=
  insertAllSpec {} entries
"#);

fn main() {
    let entries: Vec<(String, u64)> = (0..100).map(|i| (format!("item {i}"), i)).collect();
    let (rust, model) = (prices_of(&entries), prices_of_model(&entries));
    println!("{}", rust == model);                  // true
    println!("{}", rust.keys().eq(model.keys()));   // true
}

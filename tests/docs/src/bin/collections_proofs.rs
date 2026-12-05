// The `lean` blocks of "What can be proved" and "Keys" in `docs/guide/collections.md`, in one
// block with the `import` and the `instantiate` lines they need.

inlean::lean!(r#"
import Inlean
open Inlean

instantiate Vec UInt64
instantiate HashMap String UInt64

@[export append_twice]
def appendTwice (v : Vec UInt64) (x : UInt64) : Vec UInt64 := (v.push x).push (x + 1)

theorem appendTwice_size (v : Vec UInt64) (x : UInt64) :
    (appendTwice v x).size = v.size + 2 := by
  simp [appendTwice]

@[export listing]
def listing (m : HashMap String UInt64) : Array (String × UInt64) := m.toArray

theorem listing_size (m : HashMap String UInt64) : (listing m).size = m.size := by
  simp [listing]

theorem listing_mem (m : HashMap String UInt64) (k : String) (v : UInt64) :
    (k, v) ∈ listing m ↔ m.get? k = some v := by
  simp [listing]

theorem stock_sum (m : HashMap String UInt64) :
    m.fold (fun acc _ v => acc + v) 0 = m.content.toList.foldl (fun acc e => acc + e.2) 0 := by
  rw [HashMap.fold_eq, ← Array.foldl_toList]
  apply List.Perm.foldl_eq' (HashMap.toArray_perm m)
  intro x _ y _ z
  simp only [UInt64.add_assoc, UInt64.add_comm x.2]

structure Point where
  x : Int32
  y : Int32
  deriving DecidableEq, Hashable

instantiate HashSet Point

@[export points]
def points (ps : HashSet Point) (p : Point) : HashSet Point := ps.insert p
"#);

fn main() {
    use std::collections::{HashMap, HashSet};
    assert_eq!(append_twice(vec![1], 5), vec![1, 5, 6]);
    assert_eq!(listing(HashMap::from([("tea".to_owned(), 3)])), [("tea".to_owned(), 3)]);
    assert_eq!(points(HashSet::new(), Point { x: 1, y: -1 }).len(), 1);
}

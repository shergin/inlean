inlean::lean! {
    import Inlean
    import Std.Data.HashSet
    open Inlean

    structure Page where
      words : Std.HashSet String
      number : Nat

    instantiate VecDeque Page

    def numbers (d : VecDeque Page) : Array Nat := d.toArray.map (fun p => p.number)

    @[export first_number]
    def firstNumber (words : Std.HashSet String) : Option Nat :=
      (numbers (VecDeque.empty.pushBack { words := words, number := 1 }))[0]?
}

fn main() {}

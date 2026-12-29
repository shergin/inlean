//! Exported functions with type parameters expand without a warning, and take a type that is
//! neither `Send`, `Sync` nor `'static`.
#![deny(warnings)]

use std::cell::Cell;
use std::rc::Rc;

inlean::lean! {
    structure Pair (a b : Type) where
      first : a
      second : b

    @[export pick]
    def pick {t : Type} (x y : t) (first : Bool) : t := if first then x else y

    @[export swap]
    def swap {a b : Type} (p : Pair a b) : Pair b a := { first := p.second, second := p.first }

    @[export nothing]
    def nothing {t : Type} : Option t := none

    theorem pick_same (t : Type) (x : t) (first : Bool) : pick x x first = x := by simp [pick]
}

fn main() {
    let (x, y) = (Cell::new(1), Cell::new(2));
    let shared = pick(Rc::new(&x), Rc::new(&y), false);
    shared.set(3);
    assert_eq!((x.get(), y.get()), (1, 3));
    let pair = Pair { first: "one", second: 2u8 };
    assert_eq!(swap(&pair), Pair { first: 2, second: "one" });
    assert_eq!(nothing::<&str>(), None);
}

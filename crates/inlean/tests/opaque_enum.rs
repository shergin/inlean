//! An enum over several Rust types as the Rust type of one opaque Lean type, with a trusted
//! function that passes each call to the variant inside: kinds held inline and kinds behind an
//! `Rc<dyn Shape>` cross alike. A lent value reaches the trusted function as the caller's own
//! value, not a clone; values given by value come back moved, not cloned; and every value Lean
//! gives up is dropped there, with no Lean object left behind.

use inlean::Nat;
use std::borrow::Cow;
use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};

#[whichever::dispatchable]
trait Shape {
    fn area(&self) -> u32;
}

#[whichever::dispatch(Shape)]
#[derive(Clone)]
enum AnyShape {
    Circle(Circle),
    Square(Square),
    #[dispatch(deref)]
    Other(Rc<dyn Shape>),
}

inlean::lean!(r#"
opaque Shape : Type

@[extern "shape_area"] opaque Shape.area (s : @& Shape) : UInt32

@[export total_area]
def totalArea (xs : Array Shape) : Nat := (xs.map (·.area.toNat)).sum

@[export area_of]
def areaOf (s : Shape) : UInt32 := s.area

@[export at_least]
def atLeast (xs : Array Shape) (m : UInt32) : Array Shape := xs.filter (·.area ≥ m)

theorem totalArea_append (xs ys : Array Shape) :
    totalArea (xs ++ ys) = totalArea xs + totalArea ys := by
  simp [totalArea]
"#);

/// What the kinds of shape did on the current thread.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Counts {
    /// Values made, by a constructor or by `clone`.
    creates: usize,
    /// Values made by `clone`.
    clones: usize,
    drops: usize,
}

thread_local! {
    static COUNTS: Cell<Counts> = const { Cell::new(Counts { creates: 0, clones: 0, drops: 0 }) };
    /// Each call of `area`: the address of the value it was called on, and the number of `Rc`s
    /// that held it, which is 0 for a kind held inline.
    static CALLS: RefCell<Vec<(usize, usize)>> = const { RefCell::new(Vec::new()) };
}

fn update(f: impl FnOnce(&mut Counts)) {
    COUNTS.with(|c| {
        let mut counts = c.get();
        f(&mut counts);
        c.set(counts);
    });
}

/// The counts of what `f` does, with its result.
fn counting<T>(f: impl FnOnce() -> T) -> (T, Counts) {
    let start = COUNTS.with(Cell::get);
    let out = f();
    let now = COUNTS.with(Cell::get);
    (out, Counts { creates: now.creates - start.creates, clones: now.clones - start.clones, drops: now.drops - start.drops })
}

/// The calls of `area` since the last time this was called.
fn calls() -> Vec<(usize, usize)> {
    CALLS.with(RefCell::take)
}

/// Notes a call of `area` on `value`, which `rcs` `Rc`s hold.
fn called<T>(value: &T, rcs: usize) {
    CALLS.with(|c| c.borrow_mut().push((address(value), rcs)));
}

/// The address `p` points to, without the metadata of a `dyn` pointer.
fn address<T: ?Sized>(p: *const T) -> usize {
    p as *const () as usize
}

/// Runs `f` twice and checks that the second run leaves the number of live objects where it
/// was, and that every value either run made was dropped.
fn scenario(what: &str, f: impl Fn()) {
    let start = COUNTS.with(Cell::get);
    f();
    let live = inlean::__rt::live_objects();
    f();
    assert_eq!(inlean::__rt::live_objects(), live, "{what}: Lean objects left");
    let now = COUNTS.with(Cell::get);
    assert_eq!(now.creates - start.creates, now.drops - start.drops, "{what}: values made and dropped differ");
}

/// Counts the values made, cloned and dropped of the kind that holds it.
struct Tally(());

impl Tally {
    fn new() -> Tally {
        update(|c| c.creates += 1);
        Tally(())
    }
}

impl Clone for Tally {
    fn clone(&self) -> Tally {
        update(|c| {
            c.creates += 1;
            c.clones += 1;
        });
        Tally(())
    }
}

impl Drop for Tally {
    fn drop(&mut self) {
        update(|c| c.drops += 1);
    }
}

#[derive(Clone)]
struct Circle {
    r: u32,
    _tally: Tally,
}

#[derive(Clone)]
struct Square {
    side: u32,
    _tally: Tally,
}

/// A kind that the enum does not list, which knows how many `Rc`s hold it.
struct Probe {
    area: u32,
    me: Weak<Probe>,
    _tally: Tally,
}

impl Shape for Circle {
    fn area(&self) -> u32 {
        called(self, 0);
        314 * self.r * self.r / 100
    }
}

impl Shape for Square {
    fn area(&self) -> u32 {
        called(self, 0);
        self.side * self.side
    }
}

impl Shape for Probe {
    fn area(&self) -> u32 {
        called(self, self.me.strong_count());
        self.area
    }
}

fn circle(r: u32) -> AnyShape {
    AnyShape::from(Circle { r, _tally: Tally::new() })
}

fn square(side: u32) -> AnyShape {
    AnyShape::from(Square { side, _tally: Tally::new() })
}

/// A probe, held by the one `Rc` returned.
fn probe(area: u32) -> Rc<Probe> {
    Rc::new_cyclic(|me| Probe { area, me: me.clone(), _tally: Tally::new() })
}

/// The `Rc` of an `Other`.
fn rc(shape: &AnyShape) -> &Rc<dyn Shape> {
    match shape {
        AnyShape::Other(rc) => rc,
        _ => panic!("not an `Other`"),
    }
}

/// The areas, kinds held inline and kinds behind an `Rc` mixed, sum to what each kind says,
/// lent or given.
#[test]
fn the_areas_of_every_kind_sum() {
    scenario("sum", || {
        let shapes = vec![circle(10), square(5), AnyShape::Other(probe(6)), circle(1), AnyShape::Other(probe(2))];
        let probes = [2, 4].map(|i| address(Rc::as_ptr(rc(&shapes[i]))));
        calls();
        assert_eq!(total_area(&shapes), Nat::from(314u32 + 25 + 6 + 3 + 2));
        let seen = calls();
        assert_eq!(seen.len(), 5, "one call of `area` for each shape");
        assert_eq!([seen[2].0, seen[4].0], probes, "each `Other` reaches its own payload");
        assert!([2, 4].iter().all(|&i| Rc::strong_count(rc(&shapes[i])) == 1), "the copies are dropped");
        let (sum, c) = counting(|| total_area(shapes));
        assert_eq!(sum, Nat::from(350u32));
        assert_eq!(c, Counts { creates: 0, clones: 0, drops: 5 }, "every shape is dropped in the call");
        assert_eq!(calls().len(), 5);
        assert_eq!(total_area(Vec::<AnyShape>::new()), Nat::from(0u8));
    });
}

/// A lent shape reaches the trusted function as the caller's own value: the payload `area` is
/// called on is the one inside the caller's enum, or the one the caller's `Rc` points to, and
/// no `Rc` is added to it for the call.
#[test]
fn a_lent_shape_is_the_callers_own() {
    scenario("lent", || {
        let inline = square(7);
        let AnyShape::Square(payload) = &inline else { unreachable!() };
        let square_at = address(payload);
        calls();
        let (area, c) = counting(|| area_of(&inline));
        assert_eq!(area, 49);
        assert_eq!(c, Counts::default(), "nothing cloned or dropped");
        assert_eq!(calls(), [(square_at, 0)]);

        let other = AnyShape::Other(probe(12));
        let probe_at = address(Rc::as_ptr(rc(&other)));
        let (area, c) = counting(|| area_of(&other));
        assert_eq!(area, 12);
        assert_eq!(c, Counts::default());
        assert_eq!(calls(), [(probe_at, 1)], "the caller's `Rc` is the only one");
        assert_eq!(Rc::strong_count(rc(&other)), 1);

        // A borrowed `Cow` is not lent but cloned on the way in, and the same checks see the clone.
        let (_, c) = counting(|| area_of(Cow::Borrowed(&inline)));
        assert_eq!(c, Counts { creates: 1, clones: 1, drops: 1 });
        assert_ne!(calls()[0].0, square_at);
        area_of(Cow::Borrowed(&other));
        assert_eq!(calls(), [(probe_at, 2)]);

        let (area, c) = counting(|| area_of(circle(2)));
        assert_eq!(area, 12);
        assert_eq!(c, Counts { creates: 1, clones: 0, drops: 1 }, "a shape given is dropped in the call");
        calls();
    });
}

/// The shapes a call returns from the ones it was given come back moved: no inline payload is
/// cloned, each `Rc` that comes back is the caller's, alone, and the shapes left out are dropped
/// in the call.
#[test]
fn shapes_given_come_back_moved() {
    scenario("given", || {
        let (big, small) = (probe(50), probe(1));
        let (big_weak, small_weak) = (Rc::downgrade(&big), Rc::downgrade(&small));
        let shapes = vec![circle(10), square(2), AnyShape::Other(big), AnyShape::Other(small), square(9)];
        calls();
        let (kept, c) = counting(|| at_least(shapes, 50));
        assert_eq!(c, Counts { creates: 0, clones: 0, drops: 2 }, "only the two shapes left out are dropped");
        let probes: Vec<usize> = calls().into_iter().filter(|&(_, rcs)| rcs != 0).map(|(_, rcs)| rcs).collect();
        assert_eq!(probes, [1, 1], "no `Rc` is added while Lean holds a shape");
        let [AnyShape::Circle(round), AnyShape::Other(other), AnyShape::Square(sq)] = &kept[..] else { panic!("{} shapes kept", kept.len()) };
        assert_eq!((round.r, sq.side), (10, 9));
        assert_eq!(Rc::strong_count(other), 1);
        assert!(Rc::ptr_eq(other, &(big_weak.upgrade().unwrap() as Rc<dyn Shape>)));
        assert!(small_weak.upgrade().is_none(), "the small probe is gone");
        let (_, c) = counting(|| drop(kept));
        assert_eq!(c.drops, 3);
        assert!(big_weak.upgrade().is_none());
    });
}

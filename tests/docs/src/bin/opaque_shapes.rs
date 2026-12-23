use std::rc::Rc;

#[whichever::dispatchable]
pub trait Shape {
    fn area(&self) -> u32;
}

#[derive(Clone)]
pub struct Circle { pub r: u32 }

#[derive(Clone)]
pub struct Square { pub side: u32 }

impl Shape for Circle {
    fn area(&self) -> u32 { 314 * self.r * self.r / 100 }
}

impl Shape for Square {
    fn area(&self) -> u32 { self.side * self.side }
}

#[whichever::dispatch(Shape)]
#[derive(Clone)]
pub enum AnyShape {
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

theorem totalArea_append (xs ys : Array Shape) :
    totalArea (xs ++ ys) = totalArea xs + totalArea ys := by
  simp [totalArea]
"#);

/// A kind that `AnyShape` does not list, as another crate could define it.
pub struct Triangle { pub base: u32, pub height: u32 }

impl Shape for Triangle {
    fn area(&self) -> u32 { self.base * self.height / 2 }
}

fn main() {
    let shapes = vec![
        AnyShape::from(Circle { r: 10 }),
        AnyShape::from(Square { side: 5 }),
        AnyShape::Other(Rc::new(Triangle { base: 4, height: 3 })),
    ];
    println!("{}", total_area(shapes)); // 345
}

inlean::lean! {
    structure Line where
      item : String
      quantity : UInt32
      unitPrice : UInt64

    inductive OrderError where
      | empty
      | noQuantity (item : String)
      | tooLarge (total : Nat)

    @[export order_total]
    def orderTotal (lines : Array Line) : Except OrderError UInt64 := do
      if lines.isEmpty then throw .empty
      let mut total := 0
      for l in lines do
        if l.quantity == 0 then throw (.noQuantity l.item)
        total := total + l.quantity.toNat * l.unitPrice.toNat
      if total >= 2 ^ 64 then throw (.tooLarge total)
      return total.toUInt64
}

fn main() {
    let tea = Line { item: "tea".into(), quantity: 2, unit_price: 450 };
    let milk = Line { item: "milk".into(), quantity: 0, unit_price: 120 };
    println!("{:?}", order_total(&[tea.clone()]));       // Ok(900)
    match order_total(vec![tea, milk]) {
        Err(OrderError::NoQuantity { item }) => println!("no quantity: {item}"),
        other => println!("{other:?}"),
    }
}

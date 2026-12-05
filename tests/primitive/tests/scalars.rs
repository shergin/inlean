//! A primitive type over a structure Lean passes as a scalar: the crate's `TicketNo` in place
//! of `structure Ticket where id : UInt64`, which crosses as a bare `u64`, as a parameter, a
//! result, a structure field, an array element and inside `Option`, without leaks.

use inlean::__rt::{codec, Codec, Value};
use inlean_primitive::lean::*;
use inlean_primitive::{TicketNo, TicketPrimitive};

type TicketCodec = codec::Via<__TicketCodec, TicketPrimitive>;

/// Compiles only if `C` passes its values as `R`.
fn repr_is<C, R>()
where
    C: Codec<Repr = R>,
{
}

fn no_leaks<T>(what: &str, f: impl Fn() -> T) -> T {
    f();
    let start = inlean::__rt::live_objects();
    let out = f();
    assert_eq!(inlean::__rt::live_objects() - start, 0, "{what} leaked");
    out
}

const IDS: [u64; 5] = [0, 1, 0xff, 1 << 63, u64::MAX];

#[test]
fn the_primitive_is_a_scalar() {
    repr_is::<__TicketCodec, u64>();
    repr_is::<TicketCodec, u64>();
    let start = inlean::__rt::live_objects();
    for id in IDS {
        assert_eq!(TicketCodec::into_lean(TicketNo(id)).into_raw(), id);
        assert_eq!(TicketCodec::to_lean(&TicketNo(id)).into_raw(), id);
        assert_eq!(TicketCodec::from_lean(Value::from_scalar(id)), TicketNo(id));
    }
    assert_eq!(inlean::__rt::live_objects(), start);
}

#[test]
fn parameters_and_results() {
    for id in IDS {
        let t = TicketNo(id);
        let next: TicketNo = prim_ticket_next(t);
        assert_eq!(next, TicketNo(id.wrapping_add(1)));
        assert_eq!(prim_ticket_next(&t), next);
        for other in IDS {
            assert_eq!(prim_ticket_id(t, &TicketNo(other)), id.wrapping_mul(1000).wrapping_add(other));
        }
        no_leaks("prim_ticket_next", || prim_ticket_next(&t));
    }
    // A result of a function that takes an object.
    let n = inlean_primitive::Big(vec![1, 1]);
    assert_eq!(prim_ticket_of(&n), TicketNo(3));
    assert_eq!(prim_ticket_of(inlean_primitive::Big::from_u64(5)), TicketNo(15));
    no_leaks("prim_ticket_of", || prim_ticket_of(&n));
}

#[test]
fn in_arrays_options_and_structures() {
    let ts: Vec<TicketNo> = IDS.iter().map(|&id| TicketNo(id)).collect();
    let mut expected: Vec<TicketNo> = IDS.iter().map(|&id| TicketNo(id.wrapping_mul(2))).collect();
    expected.push(TicketNo(0));
    assert_eq!(prim_tickets(&ts), expected);
    assert_eq!(prim_tickets(ts.clone()), expected);
    assert_eq!(prim_tickets(&[]), [TicketNo(0)]);
    assert_eq!(prim_tickets([TicketNo(4)]), [TicketNo(8), TicketNo(0)]);
    no_leaks("prim_tickets", || prim_tickets(&ts));

    for id in IDS {
        assert_eq!(prim_maybe_ticket(Some(TicketNo(id))), Some(TicketNo(id ^ 0xff)));
        assert_eq!(prim_maybe_ticket(&Some(TicketNo(id))), Some(TicketNo(id ^ 0xff)));
    }
    assert_eq!(prim_maybe_ticket(None), None);
    no_leaks("prim_maybe_ticket", || prim_maybe_ticket(Some(TicketNo(1))));

    let b = Booking { ticket: TicketNo(u64::MAX - 5), seat: "12A".into(), previous: None };
    let moved: Booking = prim_rebook(&b, "14C");
    assert_eq!(moved, Booking { ticket: TicketNo(94), seat: "14C".into(), previous: Some(TicketNo(u64::MAX - 5)) });
    assert_eq!(prim_rebook(b.clone(), "14C"), moved);
    assert_eq!(prim_rebook(&moved, "1A").previous, Some(TicketNo(94)));
    no_leaks("prim_rebook", || prim_rebook(&moved, "x"));
}

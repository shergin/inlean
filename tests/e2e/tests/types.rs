//! Structures and inductive types of a block crossing into Rust, against Lean itself.
//!
//! For every type `X` of `lean/types.lean` the test checks, for many seeds `n`:
//! (a) the value Lean builds (`ty_mk_x(n)`), read in Rust and printed by a Rust mirror of
//!     Lean's `digestX`, equals what Lean prints for `digestX (mkX n)`;
//! (b) the value a Rust mirror of `mkX` builds, read by Lean's `digestX` (`ty_digest_x`),
//!     equals the same line;
//! (c) the two values are equal in Rust;
//! and that a second round of all calls leaves the number of live objects unchanged.
//! Every field is read on both sides, so a layout mistake in either direction shows up.

use inlean::Nat;
use inlean_e2e::types::*;
use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::Command;

fn nat(v: u128) -> Nat {
    Nat::from(v)
}

// ---------------------------------------------------------------------------------------
// Rust mirrors of `mkX`
// ---------------------------------------------------------------------------------------

fn mk_all_scalars(n: u64) -> AllScalars {
    let w = n as u128;
    AllScalars {
        u8: (w * 7) as u8,
        name: format!("é{n}🦀"),
        u16: (w * 31) as u16,
        i64: ((w * 1000003) as u64 as i64).wrapping_neg(),
        flag: n % 2 == 0,
        u32: (w * 2654435761) as u32,
        n: nat(w * w * w * 1000000007),
        ch: char::from_u32(0x3b1 + (n % 20) as u32).unwrap(),
        f64: n as f64 / 3.0,
        i8: (n as u8 as i8).wrapping_neg(),
        u64: (w * 11400714819323198485) as u64,
        f32: (n as f64) as f32 * 0.5,
        usz: (w * 3) as usize,
        i16: ((w * 13) as u16 as i16).wrapping_neg(),
        isz: ((w * 17) as usize as isize).wrapping_neg(),
        i32: ((w * 100003) as u32 as i32).wrapping_neg(),
        flag2: n % 3 == 0,
    }
}

fn mk_reversed(n: u64) -> Reversed {
    let a = mk_all_scalars(n);
    Reversed {
        flag2: a.flag2, i32: a.i32, isz: a.isz, i16: a.i16, usz: a.usz, f32: a.f32, u64: a.u64, i8: a.i8, f64: a.f64,
        ch: a.ch, n: a.n, u32: a.u32, flag: a.flag, i64: a.i64, u16: a.u16, name: a.name, u8: a.u8,
    }
}

fn mk_scalars_only(n: u64) -> ScalarsOnly {
    let w = n as u128;
    ScalarsOnly {
        a: (w + 1) as u8,
        b: (w * 11400714819323198485) as u64,
        c: (w * 77) as u16,
        d: (n as f64) as f32 / 7.0,
        e: n % 2 == 1,
        f: (w * 5) as usize,
        g: (w * 2654435761) as u32,
    }
}

fn mk_two(n: u64) -> Two {
    if n % 2 == 0 { Two::Yes } else { Two::No }
}

fn mk_color(n: u64) -> Color {
    match n % 3 {
        0 => Color::Red,
        1 => Color::Green,
        _ => Color::Blue,
    }
}

fn big_of(k: u64) -> Big {
    match k % 300 {
        0 => Big::C0,
        1 => Big::C1,
        2 => Big::C2,
        3 => Big::C3,
        4 => Big::C4,
        5 => Big::C5,
        6 => Big::C6,
        7 => Big::C7,
        8 => Big::C8,
        9 => Big::C9,
        10 => Big::C10,
        11 => Big::C11,
        12 => Big::C12,
        13 => Big::C13,
        14 => Big::C14,
        15 => Big::C15,
        16 => Big::C16,
        17 => Big::C17,
        18 => Big::C18,
        19 => Big::C19,
        20 => Big::C20,
        21 => Big::C21,
        22 => Big::C22,
        23 => Big::C23,
        24 => Big::C24,
        25 => Big::C25,
        26 => Big::C26,
        27 => Big::C27,
        28 => Big::C28,
        29 => Big::C29,
        30 => Big::C30,
        31 => Big::C31,
        32 => Big::C32,
        33 => Big::C33,
        34 => Big::C34,
        35 => Big::C35,
        36 => Big::C36,
        37 => Big::C37,
        38 => Big::C38,
        39 => Big::C39,
        40 => Big::C40,
        41 => Big::C41,
        42 => Big::C42,
        43 => Big::C43,
        44 => Big::C44,
        45 => Big::C45,
        46 => Big::C46,
        47 => Big::C47,
        48 => Big::C48,
        49 => Big::C49,
        50 => Big::C50,
        51 => Big::C51,
        52 => Big::C52,
        53 => Big::C53,
        54 => Big::C54,
        55 => Big::C55,
        56 => Big::C56,
        57 => Big::C57,
        58 => Big::C58,
        59 => Big::C59,
        60 => Big::C60,
        61 => Big::C61,
        62 => Big::C62,
        63 => Big::C63,
        64 => Big::C64,
        65 => Big::C65,
        66 => Big::C66,
        67 => Big::C67,
        68 => Big::C68,
        69 => Big::C69,
        70 => Big::C70,
        71 => Big::C71,
        72 => Big::C72,
        73 => Big::C73,
        74 => Big::C74,
        75 => Big::C75,
        76 => Big::C76,
        77 => Big::C77,
        78 => Big::C78,
        79 => Big::C79,
        80 => Big::C80,
        81 => Big::C81,
        82 => Big::C82,
        83 => Big::C83,
        84 => Big::C84,
        85 => Big::C85,
        86 => Big::C86,
        87 => Big::C87,
        88 => Big::C88,
        89 => Big::C89,
        90 => Big::C90,
        91 => Big::C91,
        92 => Big::C92,
        93 => Big::C93,
        94 => Big::C94,
        95 => Big::C95,
        96 => Big::C96,
        97 => Big::C97,
        98 => Big::C98,
        99 => Big::C99,
        100 => Big::C100,
        101 => Big::C101,
        102 => Big::C102,
        103 => Big::C103,
        104 => Big::C104,
        105 => Big::C105,
        106 => Big::C106,
        107 => Big::C107,
        108 => Big::C108,
        109 => Big::C109,
        110 => Big::C110,
        111 => Big::C111,
        112 => Big::C112,
        113 => Big::C113,
        114 => Big::C114,
        115 => Big::C115,
        116 => Big::C116,
        117 => Big::C117,
        118 => Big::C118,
        119 => Big::C119,
        120 => Big::C120,
        121 => Big::C121,
        122 => Big::C122,
        123 => Big::C123,
        124 => Big::C124,
        125 => Big::C125,
        126 => Big::C126,
        127 => Big::C127,
        128 => Big::C128,
        129 => Big::C129,
        130 => Big::C130,
        131 => Big::C131,
        132 => Big::C132,
        133 => Big::C133,
        134 => Big::C134,
        135 => Big::C135,
        136 => Big::C136,
        137 => Big::C137,
        138 => Big::C138,
        139 => Big::C139,
        140 => Big::C140,
        141 => Big::C141,
        142 => Big::C142,
        143 => Big::C143,
        144 => Big::C144,
        145 => Big::C145,
        146 => Big::C146,
        147 => Big::C147,
        148 => Big::C148,
        149 => Big::C149,
        150 => Big::C150,
        151 => Big::C151,
        152 => Big::C152,
        153 => Big::C153,
        154 => Big::C154,
        155 => Big::C155,
        156 => Big::C156,
        157 => Big::C157,
        158 => Big::C158,
        159 => Big::C159,
        160 => Big::C160,
        161 => Big::C161,
        162 => Big::C162,
        163 => Big::C163,
        164 => Big::C164,
        165 => Big::C165,
        166 => Big::C166,
        167 => Big::C167,
        168 => Big::C168,
        169 => Big::C169,
        170 => Big::C170,
        171 => Big::C171,
        172 => Big::C172,
        173 => Big::C173,
        174 => Big::C174,
        175 => Big::C175,
        176 => Big::C176,
        177 => Big::C177,
        178 => Big::C178,
        179 => Big::C179,
        180 => Big::C180,
        181 => Big::C181,
        182 => Big::C182,
        183 => Big::C183,
        184 => Big::C184,
        185 => Big::C185,
        186 => Big::C186,
        187 => Big::C187,
        188 => Big::C188,
        189 => Big::C189,
        190 => Big::C190,
        191 => Big::C191,
        192 => Big::C192,
        193 => Big::C193,
        194 => Big::C194,
        195 => Big::C195,
        196 => Big::C196,
        197 => Big::C197,
        198 => Big::C198,
        199 => Big::C199,
        200 => Big::C200,
        201 => Big::C201,
        202 => Big::C202,
        203 => Big::C203,
        204 => Big::C204,
        205 => Big::C205,
        206 => Big::C206,
        207 => Big::C207,
        208 => Big::C208,
        209 => Big::C209,
        210 => Big::C210,
        211 => Big::C211,
        212 => Big::C212,
        213 => Big::C213,
        214 => Big::C214,
        215 => Big::C215,
        216 => Big::C216,
        217 => Big::C217,
        218 => Big::C218,
        219 => Big::C219,
        220 => Big::C220,
        221 => Big::C221,
        222 => Big::C222,
        223 => Big::C223,
        224 => Big::C224,
        225 => Big::C225,
        226 => Big::C226,
        227 => Big::C227,
        228 => Big::C228,
        229 => Big::C229,
        230 => Big::C230,
        231 => Big::C231,
        232 => Big::C232,
        233 => Big::C233,
        234 => Big::C234,
        235 => Big::C235,
        236 => Big::C236,
        237 => Big::C237,
        238 => Big::C238,
        239 => Big::C239,
        240 => Big::C240,
        241 => Big::C241,
        242 => Big::C242,
        243 => Big::C243,
        244 => Big::C244,
        245 => Big::C245,
        246 => Big::C246,
        247 => Big::C247,
        248 => Big::C248,
        249 => Big::C249,
        250 => Big::C250,
        251 => Big::C251,
        252 => Big::C252,
        253 => Big::C253,
        254 => Big::C254,
        255 => Big::C255,
        256 => Big::C256,
        257 => Big::C257,
        258 => Big::C258,
        259 => Big::C259,
        260 => Big::C260,
        261 => Big::C261,
        262 => Big::C262,
        263 => Big::C263,
        264 => Big::C264,
        265 => Big::C265,
        266 => Big::C266,
        267 => Big::C267,
        268 => Big::C268,
        269 => Big::C269,
        270 => Big::C270,
        271 => Big::C271,
        272 => Big::C272,
        273 => Big::C273,
        274 => Big::C274,
        275 => Big::C275,
        276 => Big::C276,
        277 => Big::C277,
        278 => Big::C278,
        279 => Big::C279,
        280 => Big::C280,
        281 => Big::C281,
        282 => Big::C282,
        283 => Big::C283,
        284 => Big::C284,
        285 => Big::C285,
        286 => Big::C286,
        287 => Big::C287,
        288 => Big::C288,
        289 => Big::C289,
        290 => Big::C290,
        291 => Big::C291,
        292 => Big::C292,
        293 => Big::C293,
        294 => Big::C294,
        295 => Big::C295,
        296 => Big::C296,
        297 => Big::C297,
        298 => Big::C298,
        _ => Big::C299,
    }
}

fn mk_enums(n: u64) -> Enums {
    Enums {
        solo: Solo::Only,
        two: mk_two(n),
        tag: (n * 3) as u8,
        color: mk_color(n),
        big: big_of(n * 37),
        colors: (0..n % 5).map(|i| mk_color(n + i)).collect(),
        bigs: (0..n % 4).map(|i| big_of(n * 11 + i * 101)).collect(),
        maybe_big: if n % 2 == 0 { Some(big_of(n + 255)) } else { None },
        maybe_two: if n % 3 == 0 { None } else { Some(mk_two(n + 1)) },
        pair: (mk_color(n + 2), big_of(n * 7 + 299)),
        last: big_of(n + 256),
    }
}

fn mk_point(n: u64) -> Point {
    Point { x: ((n * 7) as u32 as i32).wrapping_sub(1000), y: ((n * n) as u32 as i32).wrapping_neg() }
}

fn mk_cents(n: u64) -> Cents {
    Cents { amount: (n as u128 * 11400714819323198485) as u64 }
}

fn mk_user_id(n: u64) -> UserId {
    UserId { id: nat(n as u128 * 1000000000000000000000) }
}

fn mk_label(n: u64) -> Label {
    Label { text: format!("acct-{n}-ü") }
}

fn mk_wrapped(n: u64) -> Wrapped {
    Wrapped { inner: mk_point(n) }
}

fn mk_deep(n: u64) -> Deep {
    Deep { cents: Cents { amount: n + 5 } }
}

fn mk_account(n: u64) -> Account {
    Account {
        id: mk_user_id(n),
        balance: mk_cents(n),
        label: mk_label(n),
        wrapped: mk_wrapped(n),
        deep: mk_deep(n),
        history: (0..n % 4).map(|i| Cents { amount: i * n }).collect(),
        ids: (0..n % 3).map(|i| UserId { id: nat(i as u128 + (n as u128).pow(4)) }).collect(),
        maybe_label: if n % 2 == 0 { Some(Label { text: format!("m{n}") }) } else { None },
        deeps: (0..n % 3).map(|i| Deep { cents: Cents { amount: i + n } }).collect(),
    }
}

fn mk_shape(n: u64) -> Shape {
    let w = n as u128;
    match n % 5 {
        0 => Shape::Circle { r: n as f64 / 7.0 },
        1 => Shape::Rect { w: (n * 3) as u32, h: (n * 5) as u32, label: format!("r{n}") },
        2 => Shape::Poly { pts: (0..n % 4).map(|i| mk_point(n + i)).collect(), closed: n % 2 == 0 },
        3 => Shape::Dot,
        _ => Shape::Tagged {
            n: nat(w * w * 99999999999),
            c: char::from_u32(0x1f600 + (n % 50) as u32).unwrap(),
            k: (n as u16 as i16).wrapping_neg(),
            b: (n * 9) as u8,
            z: (w * 1234567) as usize,
        },
    }
}

fn mk_my_list(k: u64) -> MyList {
    if k == 0 {
        MyList::Nil
    } else {
        let k = k - 1;
        MyList::Cons { head: nat(k as u128 * k as u128 * 1000000000007), tail: Box::new(mk_my_list(k)) }
    }
}

fn mk_tree(d: u64, s: u128) -> Tree {
    if d == 0 {
        Tree::Leaf
    } else {
        let d = d - 1;
        Tree::Node { left: Box::new(mk_tree(d, s * 2)), value: (s * 2654435761) as u32, right: Box::new(mk_tree(d / 2, s * 2 + 1)) }
    }
}

fn mk_rose(d: u64, s: u64) -> Rose {
    if d == 0 {
        Rose::Rose { label: format!("leaf{s}"), kids: Vec::new() }
    } else {
        Rose::Rose { label: format!("n{s}"), kids: (0..s % 3 + 1).map(|i| mk_rose(d - 1, s * 3 + i)).collect() }
    }
}

fn mk_expr(d: u64, s: u64) -> Expr {
    if d == 0 {
        Expr::Num { n: nat(s as u128 * 1000000000000) }
    } else if s % 2 == 0 {
        Expr::Add { a: Box::new(mk_expr(d - 1, s + 1)), b: Box::new(mk_expr(d - 1, s + 2)) }
    } else {
        Expr::Block { s: Box::new(mk_stmt(d - 1, s)) }
    }
}

fn mk_stmt(d: u64, s: u64) -> Stmt {
    if d == 0 {
        Stmt::Skip
    } else if s % 3 == 0 {
        Stmt::Seq { a: Box::new(mk_stmt(d - 1, s + 1)), b: Box::new(Stmt::Ret { e: Box::new(mk_expr(d - 1, s)) }) }
    } else {
        Stmt::Ret { e: Box::new(mk_expr(d - 1, s + 5)) }
    }
}

fn mk_bag(n: u64) -> Bag {
    let k = n % 3;
    Bag {
        all: (0..k).map(|i| mk_all_scalars(n + i)).collect(),
        rev: if n % 2 == 0 { Some(mk_reversed(n)) } else { None },
        only: (0..k).map(|i| mk_scalars_only(n * 2 + i)).collect(),
        enums: if n % 2 == 1 { Some(mk_enums(n)) } else { None },
        accounts: (0..k).map(|i| mk_account(n + i)).collect(),
        shapes: (0..5).map(|i| mk_shape(n + i)).collect(),
        maybe_shape: if n % 3 == 0 { None } else { Some(mk_shape(n * 7)) },
        trees: (0..k).map(|i| mk_tree(i + 1, n as u128)).collect(),
        lists: if n % 2 == 0 { Some(mk_my_list(n % 4)) } else { None },
        roses: (0..k).map(|i| mk_rose(i, n)).collect(),
        exprs: (0..k).map(|i| (mk_expr(i + 1, n), mk_stmt(i + 1, n + 1))).collect(),
    }
}

// ---------------------------------------------------------------------------------------
// Rust mirrors of `digestX`
// ---------------------------------------------------------------------------------------

macro_rules! scalars_digest {
    ($x:expr) => {{
        let x = $x;
        format!(
            "{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}",
            x.u8, x.name, x.u16, x.i64, x.flag, x.u32, x.n, x.ch as u32, x.f64.to_bits(), x.i8, x.u64,
            x.f32.to_bits(), x.usz, x.i16, x.isz, x.i32, x.flag2
        )
    }};
}

fn d_all(x: &AllScalars) -> String {
    scalars_digest!(x)
}

fn d_rev(x: &Reversed) -> String {
    scalars_digest!(x)
}

fn d_only(x: &ScalarsOnly) -> String {
    format!("{}|{}|{}|{}|{}|{}|{}", x.a, x.b, x.c, x.d.to_bits(), x.e, x.f, x.g)
}

fn d_dbg<T: std::fmt::Debug>(x: &T) -> String {
    format!("{x:?}")
}

fn d_enums(x: &Enums) -> String {
    let join = |v: Vec<String>| v.join(",");
    format!(
        "{:?}|{:?}|{}|{:?}|{:?}|[{}]|[{}]|{}|{}|{:?},{:?}|{:?}",
        x.solo,
        x.two,
        x.tag,
        x.color,
        x.big,
        join(x.colors.iter().map(d_dbg).collect()),
        join(x.bigs.iter().map(d_dbg).collect()),
        x.maybe_big.as_ref().map_or("none".to_owned(), d_dbg),
        x.maybe_two.as_ref().map_or("none".to_owned(), d_dbg),
        x.pair.0,
        x.pair.1,
        x.last
    )
}

fn d_point(p: &Point) -> String {
    format!("({},{})", p.x, p.y)
}

fn d_account(a: &Account) -> String {
    let hs: Vec<String> = a.history.iter().map(|c| c.amount.to_string()).collect();
    let is: Vec<String> = a.ids.iter().map(|u| u.id.to_string()).collect();
    let ds: Vec<String> = a.deeps.iter().map(|d| d.cents.amount.to_string()).collect();
    format!(
        "{}|{}|{}|{}|{}|[{}]|[{}]|{}|[{}]",
        a.id.id,
        a.balance.amount,
        a.label.text,
        d_point(&a.wrapped.inner),
        a.deep.cents.amount,
        hs.join(","),
        is.join(","),
        a.maybe_label.as_ref().map_or("none".to_owned(), |l| l.text.clone()),
        ds.join(",")
    )
}

fn d_shape(s: &Shape) -> String {
    match s {
        Shape::Circle { r } => format!("circle {}", r.to_bits()),
        Shape::Rect { w, h, label } => format!("rect {w} {h} {label}"),
        Shape::Poly { pts, closed } => format!("poly [{}] {closed}", pts.iter().map(d_point).collect::<Vec<_>>().join(",")),
        Shape::Dot => "dot".to_owned(),
        Shape::Tagged { n, c, k, b, z } => format!("tagged {n} {} {k} {b} {z}", *c as u32),
    }
}

fn d_list(l: &MyList) -> String {
    match l {
        MyList::Nil => "nil".to_owned(),
        MyList::Cons { head, tail } => format!("{head}::{}", d_list(tail)),
    }
}

fn d_tree(t: &Tree) -> String {
    match t {
        Tree::Leaf => ".".to_owned(),
        Tree::Node { left, value, right } => format!("({} {value} {})", d_tree(left), d_tree(right)),
    }
}

fn d_rose(r: &Rose) -> String {
    match r {
        Rose::Rose { label, kids } => format!("{label}[{}]", kids.iter().map(d_rose).collect::<Vec<_>>().join(",")),
    }
}

fn d_expr(e: &Expr) -> String {
    match e {
        Expr::Num { n } => n.to_string(),
        Expr::Add { a, b } => format!("({}+{})", d_expr(a), d_expr(b)),
        Expr::Block { s } => format!("{{{}}}", d_stmt(s)),
    }
}

fn d_stmt(s: &Stmt) -> String {
    match s {
        Stmt::Ret { e } => format!("ret {}", d_expr(e)),
        Stmt::Seq { a, b } => format!("{};{}", d_stmt(a), d_stmt(b)),
        Stmt::Skip => "skip".to_owned(),
    }
}

fn opt<T>(o: &Option<T>, f: impl Fn(&T) -> String) -> String {
    o.as_ref().map_or("none".to_owned(), |x| format!("some {}", f(x)))
}

fn arr<T>(xs: &[T], f: impl Fn(&T) -> String) -> String {
    format!("[{}]", xs.iter().map(f).collect::<Vec<_>>().join(";"))
}

fn d_bag(b: &Bag) -> String {
    [
        arr(&b.all, d_all),
        opt(&b.rev, d_rev),
        arr(&b.only, d_only),
        opt(&b.enums, d_enums),
        arr(&b.accounts, d_account),
        arr(&b.shapes, d_shape),
        opt(&b.maybe_shape, d_shape),
        arr(&b.trees, d_tree),
        opt(&b.lists, d_list),
        arr(&b.roses, d_rose),
        arr(&b.exprs, |(e, s)| format!("{}/{}", d_expr(e), d_stmt(s))),
    ]
    .join("#")
}

// ---------------------------------------------------------------------------------------
// The cases
// ---------------------------------------------------------------------------------------

/// One type: its Lean `mkX` and `digestX` names, and the three Rust computations for a seed.
struct Case {
    /// Lean code printing the expected line for seed `n`.
    lean: &'static str,
    /// (a) Rust digest of the value Lean built.
    lean_built: fn(u64) -> String,
    /// (b) Lean digest of the value Rust built.
    rust_built: fn(u64) -> String,
    /// (c) whether the two values are equal.
    equal: fn(u64) -> bool,
}

macro_rules! case {
    ($lean:literal, $mk_lean:ident, $digest_lean:ident, $mk_rust:expr, $digest_rust:expr) => {
        Case {
            lean: $lean,
            lean_built: |n| $digest_rust(&$mk_lean(n)),
            rust_built: |n| $digest_lean(&$mk_rust(n)),
            equal: |n| $mk_lean(n) == $mk_rust(n),
        }
    };
}

fn cases() -> Vec<Case> {
    vec![
        case!("digestAllScalars (mkAllScalarsE n)", ty_mk_all_scalars, ty_digest_all_scalars, mk_all_scalars, d_all),
        case!("digestReversed (mkReversedE n)", ty_mk_reversed, ty_digest_reversed, mk_reversed, d_rev),
        case!("digestScalarsOnly (mkScalarsOnlyE n)", ty_mk_scalars_only, ty_digest_scalars_only, mk_scalars_only, d_only),
        case!("digestSolo (mkSoloE n)", ty_mk_solo, ty_digest_solo, |_| Solo::Only, d_dbg),
        case!("digestTwo (mkTwoE n)", ty_mk_two, ty_digest_two, mk_two, d_dbg),
        case!("digestColor (mkColorE n)", ty_mk_color, ty_digest_color, mk_color, d_dbg),
        case!("digestBig (mkBigE n)", ty_mk_big, ty_digest_big, big_of, d_dbg),
        case!("digestEnums (mkEnumsE n)", ty_mk_enums, ty_digest_enums, mk_enums, d_enums),
        case!("digestAccount (mkAccountE n)", ty_mk_account, ty_digest_account, mk_account, d_account),
        case!("digestCents (mkCentsE n)", ty_mk_cents, ty_digest_cents, mk_cents, |c: &Cents| c.amount.to_string()),
        case!("digestUserId (mkUserIdE n)", ty_mk_user_id, ty_digest_user_id, mk_user_id, |u: &UserId| u.id.to_string()),
        case!("digestLabel (mkLabelE n)", ty_mk_label, ty_digest_label, mk_label, |l: &Label| l.text.clone()),
        case!("digestWrapped (mkWrappedE n)", ty_mk_wrapped, ty_digest_wrapped, mk_wrapped, |w: &Wrapped| d_point(&w.inner)),
        case!("digestDeep (mkDeepE n)", ty_mk_deep, ty_digest_deep, mk_deep, |d: &Deep| d.cents.amount.to_string()),
        case!("digestShape (mkShapeE n)", ty_mk_shape, ty_digest_shape, mk_shape, d_shape),
        case!("digestMyList (mkMyListE n)", ty_mk_my_list, ty_digest_my_list, |n| mk_my_list(n % 8), d_list),
        case!("digestTree (mkTreeE n)", ty_mk_tree, ty_digest_tree, |n| mk_tree(n % 5, n as u128), d_tree),
        case!("digestRose (mkRoseE n)", ty_mk_rose, ty_digest_rose, |n| mk_rose(n % 3, n), d_rose),
        case!("digestExpr (mkExprE n)", ty_mk_expr, ty_digest_expr, |n| mk_expr(n % 4, n), d_expr),
        case!("digestBag (mkBagE n)", ty_mk_bag, ty_digest_bag, mk_bag, d_bag),
        Case {
            lean: "shapeIndex (mkShapeE n)",
            lean_built: |n| {
                let index = match mk_shape(n) {
                    Shape::Circle { .. } => 0,
                    Shape::Rect { .. } => 1,
                    Shape::Poly { .. } => 2,
                    Shape::Dot => 3,
                    Shape::Tagged { .. } => 4,
                };
                index.to_string()
            },
            rust_built: |n| ty_shape_index(&mk_shape(n)).to_string(),
            equal: |n| ty_mk_shape(n) == mk_shape(n),
        },
        Case {
            lean: "mixedDirect (mkColor n) (bigOf (n * 13)) (mkTwo n) (mkCentsE n) (mkUserIdE n) (mkLabelE n) (mkDeepE n)",
            lean_built: |n| {
                format!(
                    "{:?}|{:?}|{:?}|{}|{}|{}|{}",
                    mk_color(n),
                    big_of(n * 13),
                    mk_two(n),
                    mk_cents(n).amount,
                    mk_user_id(n).id,
                    mk_label(n).text,
                    mk_deep(n).cents.amount
                )
            },
            rust_built: |n| ty_mixed_direct(&mk_color(n), &big_of(n * 13), &mk_two(n), &mk_cents(n), &mk_user_id(n), &mk_label(n), &mk_deep(n)),
            equal: |_| true,
        },
    ]
}

fn seeds() -> Vec<u64> {
    let mut v: Vec<u64> = (0..40).collect();
    v.extend([97, 255, 256, 299, 300, 301, 1000, 4095, 65535, 65536]);
    v
}

fn lean_binary() -> PathBuf {
    let toolchain = match std::env::var_os("INLEAN_LEAN_TOOLCHAIN") {
        Some(dir) => PathBuf::from(dir),
        None => inlean_codegen::lean::toolchain()
            .expect("no Lean toolchain: INLEAN_LEAN_TOOLCHAIN is not set and inlean-codegen found none when it was built")
            .to_path_buf(),
    };
    toolchain.join("bin").join("lean")
}

#[test]
fn types_agree_with_lean_in_both_directions_without_leaks() {
    let fixture = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lean/types.lean");
    let mut source = std::fs::read_to_string(&fixture).unwrap();
    source.push_str("\n\n-- Generated by tests/types.rs\n");
    let seeds = seeds();
    let list: Vec<String> = seeds.iter().map(u64::to_string).collect();
    let cases = cases();
    for case in &cases {
        let _ = writeln!(source, "#eval show IO Unit from do");
        let _ = writeln!(source, "  IO.println \"@@\"");
        let _ = writeln!(source, "  for n in [{}] do", list.join(", "));
        let _ = writeln!(source, "    IO.println ({})", case.lean);
    }
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("types-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("Oracle.lean");
    std::fs::write(&file, &source).unwrap();
    let output = Command::new(lean_binary()).arg(&file).output().expect("cannot run lean");
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    assert!(output.status.success(), "lean failed on {}:\n{stdout}\n{}", file.display(), String::from_utf8_lossy(&output.stderr));
    let _ = std::fs::remove_dir_all(&dir);
    let sections: Vec<Vec<&str>> = stdout.split("@@\n").skip(1).map(|s| s.lines().collect()).collect();
    assert_eq!(sections.len(), cases.len());

    let mut failures = Vec::new();
    let mut checked = 0;
    for (case, lean) in cases.iter().zip(&sections) {
        assert_eq!(lean.len(), seeds.len(), "{}", case.lean);
        for (&n, lean) in seeds.iter().zip(lean) {
            checked += 1;
            let a = (case.lean_built)(n);
            if a != *lean {
                failures.push(format!("(a) {} n={n}:\n    Rust {a}\n    Lean {lean}", case.lean));
            }
            let b = (case.rust_built)(n);
            if b != *lean {
                failures.push(format!("(b) {} n={n}:\n    Rust {b}\n    Lean {lean}", case.lean));
            }
            if !(case.equal)(n) {
                failures.push(format!("(c) {} n={n}: the Lean-built value differs from the Rust-built one", case.lean));
            }
        }
        // A second round must not change the number of live objects.
        let start = inlean::__rt::live_objects();
        for &n in &seeds {
            let _ = (case.lean_built)(n);
            let _ = (case.rust_built)(n);
            let _ = (case.equal)(n);
        }
        let leaked = inlean::__rt::live_objects() - start;
        if leaked != 0 {
            failures.push(format!("{}: {leaked} objects leaked over {} seeds", case.lean, seeds.len()));
        }
    }
    eprintln!("checked {checked} seeds of {} types in both directions", cases.len());
    assert!(failures.is_empty(), "{} failures:\n{}", failures.len(), failures.iter().take(30).cloned().collect::<Vec<_>>().join("\n"));
}

/// The definitions have the shapes the documentation promises.
#[test]
fn generated_definitions() {
    // Conversions are in hidden codec types chosen by the Lean type, not trait impls on these.
    fn assert_traits<T: Clone + std::fmt::Debug + PartialEq>() {}
    assert_traits::<AllScalars>();
    assert_traits::<Big>();
    assert_traits::<Shape>();
    assert_traits::<Expr>();
    assert_traits::<Bag>();
    // Fields are public and named in snake_case; recursive fields are boxed outside a `Vec`.
    let e = Enums { maybe_big: None, ..mk_enums(1) };
    assert_eq!(e.maybe_big, None);
    let t = Tree::Node { left: Box::new(Tree::Leaf), value: 1, right: Box::new(Tree::Leaf) };
    assert_eq!(t.clone(), t);
    let r = Rose::Rose { label: String::new(), kids: vec![Rose::Rose { label: "x".into(), kids: vec![] }] };
    assert_eq!(r.clone(), r);
    // A trivial structure is still a struct with its one field.
    let c = Cents { amount: 5 };
    assert_eq!(format!("{c:?}"), "Cents { amount: 5 }");
}

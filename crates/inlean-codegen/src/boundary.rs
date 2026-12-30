//! The boundary between Rust and Lean: which Rust type stands for a Lean type in the
//! signature of a generated function, how a value is converted, and the Rust definitions
//! generated for the structures and inductive types of a snippet.
//!
//! A conversion is named by a type that implements the runtime's `Codec` trait and mirrors
//! the Lean type, because the Rust type does not determine the Lean type: `Array α` and
//! `List α` are both `Vec<T>`. The codec of a type from Lean's library is the type of the
//! same name in the runtime's `codec` module, and a type of the snippet gets a codec
//! generated next to its Rust definition.

use crate::ir::{CtorDef, FieldDef, Layout, LeanTy, Module, Ty, TypeDef};
use std::fmt::Write;

/// How a parameter of a wrapper takes its argument.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Passing {
    /// The Rust type itself: a scalar, or a few words that are copied either way.
    Value,
    /// Anything that converts into the Rust type. For the numbers, which a caller has as
    /// machine integers more often than as the type.
    Into,
    /// The value, which moves into Lean, or a reference to it, which is copied.
    Either,
}

/// How a Lean type appears in the signature of a Rust wrapper.
pub(crate) struct Surface {
    /// The Rust type of a parameter.
    pub(crate) param: String,
    /// The Rust type of a result, and of the type nested in another.
    pub(crate) owned: String,
    /// The IR type the compiler uses for it.
    pub(crate) ir: Ty,
    /// The type that implements `Codec` for it.
    pub(crate) codec: String,
    pub(crate) passing: Passing,
}

impl Surface {
    /// An expression for the Lean value of the parameter `name`. `rt` is the path of the
    /// runtime.
    pub(crate) fn pass(&self, name: &str, rt: &str) -> String {
        let codec = &self.codec;
        match self.passing {
            Passing::Value => format!("<{codec} as {rt}::Codec>::into_lean({name})"),
            Passing::Into => format!("<{codec} as {rt}::Codec>::into_lean({name}.into())"),
            // A value that Lean holds as it is can be lent for the call: the function holds
            // the argument until what Lean returns is converted. Nothing else is lent, so
            // nothing else makes the claim, and a function over numbers stays safe Rust.
            Passing::Either if codec.starts_with(&format!("{rt}::codec::Opaque<")) => {
                format!("unsafe {{ {rt}::Pass::lend::<{codec}>({name}) }}")
            }
            Passing::Either => format!("{rt}::Pass::pass::<{codec}>({name})"),
        }
    }
}

/// The Rust type and the IR type of an unboxed scalar type.
fn scalar(name: &str) -> Option<(&'static str, Ty)> {
    Some(match name {
        "UInt8" => ("u8", Ty::U8),
        "UInt16" => ("u16", Ty::U16),
        "UInt32" => ("u32", Ty::U32),
        "UInt64" => ("u64", Ty::U64),
        "USize" => ("usize", Ty::Usize),
        "Float" => ("f64", Ty::F64),
        "Float32" => ("f32", Ty::F32),
        "Int8" => ("i8", Ty::U8),
        "Int16" => ("i16", Ty::U16),
        "Int32" => ("i32", Ty::U32),
        "Int64" => ("i64", Ty::U64),
        "ISize" => ("isize", Ty::Usize),
        "Bool" => ("bool", Ty::U8),
        "Char" => ("char", Ty::U32),
        _ => return None,
    })
}

/// What is known while a type is mapped.
#[derive(Clone, Copy)]
struct Context<'a> {
    rt: &'a str,
    module: &'a Module,
    /// A suffix that makes the names of generated codecs unique to this snippet.
    unique: &'a str,
    /// The type whose definition is being generated. A field that can contain it is boxed.
    container: Option<&'a str>,
    /// What a type parameter stands for outside a type definition.
    signature: Signature,
    /// For a type in the signature of an operation of a collection: the same type as the
    /// function of the library states it, where the types it is used at are still its type
    /// parameters ([`crate::ir::Export::stated`]). What is written out there is the operation's
    /// own type, which the runtime's function has as inlean's Rust type whatever the crate chose
    /// for the Lean type elsewhere. What is a type parameter there is the place of an element,
    /// which the Rust collection holds as the Rust type the crate chose.
    stated: Option<&'a LeanTy>,
}

impl<'a> Context<'a> {
    /// Whether the type being mapped is one that an operation of a collection states itself.
    fn own(&self) -> bool {
        matches!(self.stated, Some(LeanTy::Const(..)))
    }

    /// The context of argument `index` of the type being mapped.
    fn inside(self, index: usize) -> Self {
        let stated = match self.stated {
            Some(LeanTy::Const(_, args)) => args.get(index),
            _ => None,
        };
        Context { stated, ..self }
    }
}

/// Whose signature a type is part of, which decides what a type parameter in it is in Rust.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Signature {
    /// A declaration bound to a Rust function, or a Lean function it takes: Lean calls Rust, and
    /// a value of the type is the Lean object.
    Bound,
    /// An exported function: Rust calls Lean, and the type is the caller's.
    Export,
}

/// A Lean type on the Rust side.
struct Mapping {
    /// The Rust type that owns a value.
    rust: String,
    /// The type that implements `Codec` for it.
    codec: String,
}

/// A Lean type as it is written, which is how `Cargo.toml` names the type a primitive is for.
fn written(ty: &LeanTy) -> String {
    match ty {
        LeanTy::Const(name, args) => {
            let mut out = name.clone();
            for arg in args {
                match arg {
                    LeanTy::Const(_, inner) if !inner.is_empty() => {
                        let _ = write!(out, " ({})", written(arg));
                    }
                    _ => {
                        let _ = write!(out, " {}", written(arg));
                    }
                }
            }
            out
        }
        LeanTy::Lit(value) => value.to_string(),
        _ => "_".to_owned(),
    }
}

/// The primitive type the crate chose for `ty`: the path of a type that implements
/// `Primitive`.
fn primitive<'a>(ty: &LeanTy, module: &'a Module) -> Option<&'a str> {
    if module.primitives.is_empty() || !matches!(ty, LeanTy::Const(..)) {
        return None;
    }
    let name = written(ty);
    module.primitives.iter().find(|(lean, _)| *lean == name).map(|(_, path)| path.as_str())
}

const OPAQUE_TABLE: &str = "`[package.metadata.inlean.opaque]`";
const FOREIGN_TABLE: &str = "`[package.metadata.inlean.foreign]`";

/// The Rust type that `table` of the crate's manifest names for the type `name`.
fn named<'a>(table: &'a [(String, String)], name: &str) -> Option<&'a str> {
    table.iter().find(|(lean, _)| lean == name).map(|(_, path)| path.as_str())
}

/// Whether Lean reports `name` as an opaque type of the snippet: one it cannot look inside.
fn declared_opaque(name: &str, module: &Module) -> bool {
    module.opaques.iter().any(|opaque| opaque == name)
}

/// A collection of inlean's library, by the name of its Lean type: the Rust type that stands for
/// it, and how many of its arguments are the types of its elements. The rest are instances.
/// Lean carries the Rust collection as it carries a foreign value, and the library's own
/// structure is its model.
pub(crate) fn collection(name: &str) -> Option<(&'static str, usize)> {
    match name {
        "Inlean.Vec" => Some(("::std::vec::Vec", 1)),
        "Inlean.VecDeque" => Some(("::std::collections::VecDeque", 1)),
        "Inlean.HashMap" => Some(("::std::collections::HashMap", 2)),
        "Inlean.HashSet" => Some(("::std::collections::HashSet", 1)),
        _ => None,
    }
}

/// Whether `ty` is or mentions a type that a declaration is generic in.
fn generic(ty: &LeanTy) -> bool {
    match ty {
        LeanTy::Param(_) => true,
        LeanTy::Const(_, args) => args.iter().any(generic),
        LeanTy::Fun(Some((params, ret))) => params.iter().any(generic) || generic(ret),
        _ => false,
    }
}

/// The definition of `name` when it is a foreign type: a type the snippet defines that the
/// crate has a Rust value stand for. The Lean definition is then a model, which proofs are
/// about and which only the declarations bound to Rust functions may use: at run time the
/// object holds the Rust value, not what the definition says.
fn model<'a>(name: &str, module: &'a Module) -> Option<&'a TypeDef> {
    named(&module.foreign_types, name)?;
    module.types.iter().find(|t| t.name == name)
}

/// The Rust type whose values stand for the type `name`, when Lean carries it and does not
/// convert it: an opaque type, which Lean cannot look inside, or a foreign type, which the
/// snippet's compiled code must then not look inside.
fn held<'a>(name: &str, module: &'a Module) -> Option<&'a str> {
    if declared_opaque(name, module) {
        return named(&module.opaque_types, name);
    }
    model(name, module)?;
    named(&module.foreign_types, name)
}

/// What is wrong with the types that `ty` mentions and that a Rust value is to stand for, if
/// anything: an opaque type the crate names no Rust type for, or a Rust type named for a
/// type that a Rust value cannot stand for. The second matters for more than the message: an
/// object that holds a Rust value must never reach code that takes it for something else.
pub(crate) fn held_problem(ty: &LeanTy, module: &Module, signature: Signature) -> Option<String> {
    let LeanTy::Const(name, args) = ty else { return None };
    if collection(name).is_some() {
        let short = name.trim_start_matches("Inlean.");
        // The Rust type of a collection is that of its elements, which a type the
        // declaration is generic in does not have.
        if args.iter().any(generic) {
            let takes = match signature {
                Signature::Bound => "a declaration bound to Rust takes a collection at the types it was instantiated at",
                Signature::Export => "export the function at the types the collection is instantiated at",
            };
            return Some(format!("a `{short}` of a type the declaration is generic in has no Rust type; {takes}"));
        }
        let key = args.first().filter(|_| matches!(short, "HashMap" | "HashSet"));
        // The Rust collection compares and hashes the Rust value of a key, so that has to
        // agree with equality in Lean, which only a type derived from its structure is known to.
        if let Some(reason) = key.and_then(|key| unhashable(module, key, &mut Vec::new())) {
            return Some(format!("a key of a `{short}` cannot have a type that {reason}"));
        }
        // What a collection gives back is converted from the Rust value it holds, so an element
        // has to come back as the Lean value that went in.
        if let Some(what) = rebuilt(ty, module) {
            return Some(format!("a `{short}` cannot hold {what}: what is read out of it would not be what was put in"));
        }
        return args.iter().find_map(|arg| held_problem(arg, module, signature));
    }
    let defined = module.types.iter().find(|t| t.name == *name);
    let (opaque, foreign) = (named(&module.opaque_types, name), named(&module.foreign_types, name));
    let cannot = |table: &str| format!("a Rust value cannot stand for `{name}`, which Cargo.toml lists under {table}");
    if declared_opaque(name, module) {
        return match (opaque, foreign) {
            // The tables say what kind of type each name is, and here one says the wrong kind.
            (_, Some(_)) => Some(format!(
                "`{name}` is listed under {FOREIGN_TABLE} in Cargo.toml, which is for types with a definition; \
                 `{name}` is declared `opaque` and belongs under {OPAQUE_TABLE}"
            )),
            (None, None) => Some(format!(
                "`{name}` is an opaque type with no Rust type; name one in Cargo.toml, \
                 as `\"{name}\" = \"crate::...\"` under {OPAQUE_TABLE}"
            )),
            (Some(_), None) => None,
        };
    }
    if opaque.is_some() {
        return Some(match defined {
            // Lean code can look inside it, and nothing here says the crate knows that.
            Some(_) => format!(
                "`{name}` is listed under {OPAQUE_TABLE} in Cargo.toml and is not an opaque type: this block defines it. \
                 To have a Rust value stand for a type with a definition, list it under {FOREIGN_TABLE}"
            ),
            // A type declared `opaque` in another form, with parameters or outside `Type`, is
            // not reported as opaque either.
            None => format!("{}: this block does not declare `{name}` as `opaque {name} : Type`", cannot(OPAQUE_TABLE)),
        });
    }
    if foreign.is_some() {
        let cannot = cannot(FOREIGN_TABLE);
        return match defined {
            None => Some(format!("{cannot}: this block does not define `{name}` as a structure or an inductive type")),
            Some(def) if !def.params.is_empty() => Some(format!("{cannot}: `{name}` takes parameters")),
            Some(def) => match def.passed {
                Some(Ty::Obj | Ty::TObj) => None,
                // A number is copied without a count and read without a call: an object in
                // its place would be used after it is freed, or read as the number.
                passed => Some(format!(
                    "{cannot}: Lean passes a `{name}` as `{}`, not as an object",
                    passed.map_or("nothing", Ty::lean_name)
                )),
            },
        };
    }
    args.iter().find_map(|arg| held_problem(arg, module, signature))
}

/// The proof a type of the snippet carries, if its Rust type is sealed: a structure with a proof
/// as a field becomes a struct that only its codec can make, so that every value of it in Rust
/// is one Lean made. The first proof, for messages.
fn proof(def: &TypeDef) -> Option<&FieldDef> {
    def.ctors.first().filter(|_| is_struct(def))?.fields.iter().find(|f| is_proof(f))
}

fn is_proof(field: &FieldDef) -> bool {
    field.layout == Layout::Erased && field.ty == LeanTy::Proof
}

/// The first type that a value of type `ty` is or holds, at any depth, that `reason` has
/// something against, with what it says. `reason` is asked about a type and its name. A value
/// that a Rust type of the crate stands for holds nothing that is converted.
///
/// `seen` stops at a type that is being looked at already. A type of the snippet is looked at
/// with its arguments filled in, and that comes to an end: Lean has a type take itself at its own
/// parameters only, so each type is met at finitely many arguments.
fn within(
    ty: &LeanTy,
    module: &Module,
    seen: &mut Vec<LeanTy>,
    reason: &dyn Fn(&LeanTy, &str) -> Option<String>,
) -> Option<String> {
    let LeanTy::Const(name, args) = ty else { return None };
    if let Some(found) = reason(ty, name) {
        return Some(found);
    }
    if held(name, module).is_some() || seen.contains(ty) {
        return None;
    }
    seen.push(ty.clone());
    if let Some(def) = module.types.iter().find(|t| t.name == *name && t.params.len() == args.len()) {
        let mut fields = def.ctors.iter().flat_map(stored);
        return fields.find_map(|field| within(&substitute(&field.ty, args), module, seen, reason));
    }
    // The elements of a collection of the library are Rust values, and each read converts one.
    // Its other arguments are instances.
    let elements = collection(name).map_or(args.len(), |(_, elements)| elements);
    args.iter().take(elements).find_map(|arg| within(arg, module, seen, reason))
}

/// What is wrong with a map or a set of Lean's library where its value has to stay one Lean
/// value. It crosses as its entries and is rebuilt from them, into Lean in the order Rust's own
/// map lists them, and two Lean maps with the same entries put in in another order are different
/// values: they list their entries differently.
fn rebuilt_map(name: &str) -> Option<String> {
    let map = matches!(name, "Std.HashMap" | "Std.HashSet");
    map.then(|| {
        format!("a `{name}`, which is rebuilt from its entries each time it crosses and may come back as another Lean value")
    })
}

/// The map or set of Lean's library that a value of type `ty` is or holds, if any, with what is
/// wrong with it ([`rebuilt_map`]). This matters where Rust hands a value to Lean in the middle
/// of a computation: what a collection of the library gives back, what a function bound to Rust
/// returns, and what such a function gives to a Lean function it takes. Lean's code takes the
/// value that comes in to be the one that went out, and the one that came in the time before.
/// An argument of an exported function is another matter: it comes in once, and is whatever
/// Lean value it then is.
pub(crate) fn rebuilt(ty: &LeanTy, module: &Module) -> Option<String> {
    within(ty, module, &mut Vec::new(), &|_, name| rebuilt_map(name))
}

/// What a value of type `ty` can hold that may not stay the Lean value it is, if anything, with
/// the reason. A proof outlives the call that made it, so what it is about has to come back from
/// Rust as the same Lean value, and must not change while Rust holds it. That is known of the
/// Rust types inlean chose, whose conversions give back the value that went out, but for those of
/// the maps and sets of Lean's library. It is not known of a type the crate names: the crate
/// states that the conversions of a type of its own undo each other, and nothing checks that, nor
/// says that a value of the type cannot change through a shared reference.
fn unstable(ty: &LeanTy, module: &Module) -> Option<String> {
    within(ty, module, &mut Vec::new(), &|ty, name| {
        if primitive(ty, module).is_some() {
            return Some(format!(
                "`{}`, whose Rust type the crate chose under `[package.metadata.inlean.types]` in Cargo.toml: nothing \
                 checks its conversions, or that such a value stays as it was while Rust holds it",
                written(ty)
            ));
        }
        if held(name, module).is_some() {
            return Some(format!(
                "a `{name}`, whose Rust type the crate names in Cargo.toml: nothing says that such a value stays as it \
                 was while Rust holds it"
            ));
        }
        rebuilt_map(name)
    })
}

/// Whether a type that carries a proof crosses. The snippet's functions are then `unsafe`, also
/// those over numbers alone: they take a number for a value that Lean proved something of.
pub(crate) fn carries_proofs(module: &Module) -> bool {
    crossing(module).0.into_iter().any(|def| proof(def).is_some())
}

/// Whether every scalar is a value of `ty`, a type that Lean passes as a scalar: the constant
/// `ANY_SCALAR` of its codec. It is not where the type carries a proof, or is represented as a
/// field whose type does.
fn any_scalar(ty: &LeanTy, module: &Module) -> bool {
    let LeanTy::Const(name, args) = ty else { return true };
    let Some(def) = module.types.iter().find(|t| t.name == *name && t.params.len() == args.len()) else { return true };
    if proof(def).is_some() {
        return false;
    }
    // A structure is not a field of itself, so this ends.
    let field = def.trivial.and_then(|index| def.ctors.first()?.fields.get(index as usize));
    field.is_none_or(|field| any_scalar(&substitute(&field.ty, args), module))
}

/// Whether a value of `ty` is represented as one of a type parameter: it is the parameter, or a
/// structure represented as a field that is.
fn is_parameter(ty: &LeanTy, module: &Module) -> bool {
    let LeanTy::Const(name, args) = ty else { return matches!(ty, LeanTy::Param(_)) };
    let def = module.types.iter().find(|t| t.name == *name && t.params.len() == args.len());
    let field = def.and_then(|def| def.ctors.first()?.fields.get(def.trivial? as usize));
    field.is_some_and(|field| is_parameter(&substitute(&field.ty, args), module))
}

/// What the code of the export `decl` does that it must not: look inside a type a Rust value
/// stands for.
pub(crate) fn inspection_problem(decl: &str, module: &Module) -> Option<String> {
    let stood_for = |ty: &str| model(ty, module).is_some() || collection(ty).is_some();
    let found = module.inspected.iter().find(|i| i.by == decl && stood_for(&i.ty))?;
    Some(inspection_message(found, decl))
}

/// The same for code that no export names: the functions the driver adds for the maps and
/// sets that cross the boundary. The driver adds them for a map that only a model mentions
/// too, where they are never called.
pub(crate) fn inspection_elsewhere(module: &Module) -> Option<String> {
    let (_, maps) = crossing(module);
    let called = |name: &str| {
        let Some(decl) = module.decls.iter().find(|d| d.name == name) else { return false };
        maps.iter().map(|&index| &module.adapters[index]).any(|a| a.of == decl.sym || a.to == decl.sym)
    };
    let stood_for = |ty: &str| model(ty, module).is_some() || collection(ty).is_some();
    let found = module.inspected.iter().find(|i| called(&i.by) && stood_for(&i.ty))?;
    Some(inspection_message(found, ""))
}

fn inspection_message(found: &crate::ir::Inspected, decl: &str) -> String {
    let ty = &found.ty;
    let place = if found.decl == decl { String::new() } else { format!(", in `{}`", found.decl) };
    if let Some((rust, _)) = collection(ty) {
        let short = ty.trim_start_matches("Inlean.");
        return format!(
            "looks inside `{short}`{place}; a Rust `{}` stands for a `{short}`, so compiled code can use only the \
             operations of the collection. What the model holds, such as `items` or `content`, is for proofs",
            rust.rsplit("::").next().unwrap_or(rust)
        );
    }
    format!(
        "looks inside `{ty}`{place}; a Rust value stands for a `{ty}`, so only a declaration bound to a Rust function \
         (`@[extern]`, listed under `[package.metadata.inlean.trusted]` in Cargo.toml) may build one or take one apart"
    )
}

/// The Rust types of the values that a value of type `ty` can hold and that are not
/// converted: the types the crate names for opaque and foreign types. `seen` stops at a type
/// of the snippet that is being looked at already.
pub(crate) fn held_types(ty: &LeanTy, rt: &str, module: &Module, unique: &str, seen: &mut Vec<String>, out: &mut Vec<String>) {
    let LeanTy::Const(name, args) = ty else { return };
    // The whole Rust type of a collection is held, with the Rust types of its elements in it.
    let whole = collection(name).and_then(|_| map(ty, Context { rt, module, unique, container: None, signature: Signature::Bound, stated: None }, true));
    if let Some(path) = held(name, module).map(str::to_owned).or(whole.map(|m| m.rust)) {
        if !out.contains(&path) {
            out.push(path);
        }
        return;
    }
    for arg in args {
        held_types(arg, rt, module, unique, seen, out);
    }
    if seen.contains(name) {
        return;
    }
    seen.push(name.clone());
    for field in module.types.iter().filter(|t| t.name == *name).flat_map(|t| &t.ctors).flat_map(stored) {
        held_types(&field.ty, rt, module, unique, seen, out);
    }
}

/// The Rust type of a `BitVec` of this width: an unsigned integer of the same size, or 64-bit
/// limbs. Other widths would leave bits that no bit vector has.
fn word(width: &LeanTy) -> Option<String> {
    match width {
        LeanTy::Lit(bits @ (8 | 16 | 32 | 64 | 128)) => Some(format!("u{bits}")),
        LeanTy::Lit(bits) if *bits != 0 && bits % 64 == 0 => Some(format!("[u64; {}]", bits / 64)),
        _ => None,
    }
}

/// The Rust type and codec of a Lean type, or `None` for a type that cannot cross yet.
/// `on_heap` says that the value is already behind a pointer and needs no `Box`.
fn map(ty: &LeanTy, cx: Context, on_heap: bool) -> Option<Mapping> {
    // An operation's own type is not the crate's to choose.
    let chosen = if cx.own() { None } else { primitive(ty, cx.module) };
    let Some(path) = chosen else { return map_default(ty, cx, on_heap) };
    let rt = cx.rt;
    let default = map_default(ty, cx, true)?;
    Some(Mapping {
        rust: format!("<{path} as {rt}::Primitive>::Rust"),
        codec: format!("{rt}::codec::Via<{}, {path}>", default.codec),
    })
}

/// [`map`] for a type that keeps inlean's own Rust type.
fn map_default(ty: &LeanTy, cx: Context, on_heap: bool) -> Option<Mapping> {
    let rt = cx.rt;
    let (name, args) = match ty {
        // In a type's definition, a parameter is a generic parameter with a codec to match.
        LeanTy::Param(index) if cx.container.is_some() => {
            return Some(Mapping { rust: format!("T{index}"), codec: format!("C{index}") });
        }
        // In the signature of an exported function, it is a type the Rust caller chooses: Lean
        // carries the Rust value and does not look inside.
        LeanTy::Param(index) if cx.signature == Signature::Export => {
            return Some(Mapping { rust: format!("T{index}"), codec: format!("{rt}::codec::Carried<T{index}>") });
        }
        // In the signature of a declaration bound to Rust, it is a type the Rust function is
        // generic in: a Lean value that the function can pass on and cannot look inside.
        // The lifetime is that of the function that stands between Lean's code and the
        // Rust function, which is what makes the value the call's own. The index makes each
        // type parameter a Rust type of its own, so that the Rust function has to be generic
        // in each: to one that is not, two of them would be values it may swap.
        LeanTy::Param(index) => {
            return Some(Mapping {
                rust: format!("{rt}::Generic<'a, {index}>"),
                codec: format!("{rt}::codec::Generic<'a, {index}>"),
            });
        }
        LeanTy::Const(name, args) => (name.as_str(), args),
        _ => return None,
    };
    let nested = |i: usize, on_heap: bool| map(args.get(i)?, cx.inside(i), on_heap);
    // The codec of a type from Lean's library has the type's name.
    let named = |rust: String| Some(Mapping { rust, codec: format!("{rt}::codec::{name}") });
    match (name, args.len()) {
        (name, 0) if scalar(name).is_some() => named(scalar(name)?.0.to_owned()),
        ("Nat" | "Int", 0) => named(format!("{rt}::{name}")),
        ("String", 0) => named("::std::string::String".to_owned()),
        ("ByteArray", 0) => named("::std::vec::Vec<u8>".to_owned()),
        ("FloatArray", 0) => named("::std::vec::Vec<f64>".to_owned()),
        ("Unit" | "PUnit", 0) => Some(Mapping { rust: "()".to_owned(), codec: format!("{rt}::codec::Unit") }),
        ("Std.HashMap", _) | ("Std.HashSet", _) => {
            // Converted by Lean's own code, through functions the driver added for this type.
            let index = cx.module.adapters.iter().position(|a| a.ty == *ty)?;
            let key = nested(0, true)?.rust;
            let rust = match cx.module.adapters[index].map {
                true => format!("::std::collections::HashMap<{key}, {}>", nested(1, true)?.rust),
                false => format!("::std::collections::HashSet<{key}>"),
            };
            Some(Mapping { rust, codec: format!("__MapCodec{index}_{}", cx.unique) })
        }
        ("Array", 1) | ("List", 1) => {
            let item = nested(0, true)?;
            Some(Mapping { rust: format!("::std::vec::Vec<{}>", item.rust), codec: format!("{rt}::codec::{name}<{}>", item.codec) })
        }
        ("Option", 1) => {
            let item = nested(0, on_heap)?;
            Some(Mapping {
                rust: format!("::core::option::Option<{}>", item.rust),
                codec: format!("{rt}::codec::Option<{}>", item.codec),
            })
        }
        ("BitVec", 1) => {
            let word = word(args.first()?)?;
            Some(Mapping { codec: format!("{rt}::codec::BitVec<{word}>"), rust: word })
        }
        ("Except", 2) => {
            // `Except ε α` is `Result<α, ε>`: the two languages order the types differently.
            let (error, value) = (nested(0, on_heap)?, nested(1, on_heap)?);
            Some(Mapping {
                rust: format!("::core::result::Result<{}, {}>", value.rust, error.rust),
                codec: format!("{rt}::codec::Except<{}, {}>", error.codec, value.codec),
            })
        }
        ("Prod", 2) => {
            let (first, second) = (nested(0, on_heap)?, nested(1, on_heap)?);
            Some(Mapping {
                rust: format!("({}, {})", first.rust, second.rust),
                codec: format!("{rt}::codec::Prod<{}, {}>", first.codec, second.codec),
            })
        }
        (name, 0) if held(name, cx.module).is_some() => {
            // Nothing is converted: the object holds a value of the Rust type itself.
            let path = held(name, cx.module)?;
            Some(Mapping { rust: path.to_owned(), codec: format!("{rt}::codec::Opaque<{path}>") })
        }
        (name, _) if collection(name).is_some() => {
            // The same for a collection of the library, whose Rust type is that of the standard
            // library over the Rust types of its elements.
            let (path, elements) = collection(name)?;
            let items = (0..elements).map(|i| nested(i, true)).collect::<Option<Vec<_>>>()?;
            let mut rust = format!("{path}<{}>", items.iter().map(|m| m.rust.as_str()).collect::<Vec<_>>().join(", "));
            // Where the block says so, what is held is an `Arc` of the collection.
            match cx.module.held_in.iter().find(|(held, _)| held == ty).map(|(_, holder)| holder.as_str()) {
                Some("Arc") => rust = format!("::std::sync::Arc<{rust}>"),
                Some(_) => return None,
                None => {}
            }
            Some(Mapping { codec: format!("{rt}::codec::Opaque<{rust}>"), rust })
        }
        (name, count) => {
            // A type of the snippet, which gets a Rust definition of its own.
            let def = cx.module.types.iter().find(|t| t.name == name && t.params.len() == count)?;
            let (mut rust, mut codec) = (rust_type_name(def).ok()?, codec_name(def).ok()?);
            if count != 0 {
                // A type argument sits behind the type that takes it, never inline in ours.
                let arguments = (0..count).map(|i| nested(i, true)).collect::<Option<Vec<_>>>()?;
                let join = |pick: fn(&Mapping) -> &String| arguments.iter().map(pick).cloned().collect::<Vec<_>>().join(", ");
                rust = format!("{rust}<{}>", join(|m| &m.rust));
                codec = format!("{codec}<{}>", join(|m| &m.codec));
            }
            let recursive = cx.container.is_some_and(|c| reaches(cx.module, ty, c, &mut Vec::new()));
            if recursive && !on_heap {
                return Some(Mapping {
                    rust: format!("::std::boxed::Box<{rust}>"),
                    codec: format!("{rt}::codec::Boxed<{codec}>"),
                });
            }
            Some(Mapping { rust, codec })
        }
    }
}

/// The Rust side of a Lean type in a signature, or `None` for a type that cannot cross yet.
/// `rt` is the path of the runtime, and `signature` says whose signature the type is part of.
pub(crate) fn surface(ty: &LeanTy, rt: &str, module: &Module, unique: &str, signature: Signature) -> Option<Surface> {
    surface_as(ty, None, rt, module, unique, signature)
}

/// [`surface`] for a type in the signature of an operation of a collection, which the function
/// of the library states as `stated`: see [`Context::stated`].
pub(crate) fn surface_as(
    ty: &LeanTy,
    stated: Option<&LeanTy>,
    rt: &str,
    module: &Module,
    unique: &str,
    signature: Signature,
) -> Option<Surface> {
    let cx = Context { rt, module, unique, container: None, signature, stated };
    let default = surface_default(ty, cx)?;
    if cx.own() || primitive(ty, module).is_none() {
        return Some(default);
    }
    // The crate's own type: nothing is known about it, so it is passed like any value that
    // may own something.
    let Mapping { rust, codec } = map(ty, cx, false)?;
    Some(Surface { param: format!("impl {rt}::Pass<{rust}>"), owned: rust, ir: default.ir, codec, passing: Passing::Either })
}

/// [`surface`] for a type that keeps inlean's own Rust type.
fn surface_default(ty: &LeanTy, cx: Context) -> Option<Surface> {
    let Context { rt, module, .. } = cx;
    let Mapping { rust, codec } = map_default(ty, cx, false)?;
    if let LeanTy::Param(_) = ty {
        // A value of a type that Lean's code does not know either: an object, whatever it is.
        // It is taken by value. With `impl Pass<T>`, a call with a reference `&x` would leave
        // `T` open, since `&X` is a `Pass<X>` and a `Pass<&X>`.
        return Some(Surface { param: rust.clone(), owned: rust, ir: Ty::TObj, codec, passing: Passing::Value });
    }
    let LeanTy::Const(name, args) = ty else { return None };
    let (ir, passing) = match (name.as_str(), args.len()) {
        (name, 0) if scalar(name).is_some() => (scalar(name)?.1, Passing::Value),
        ("Nat" | "Int", 0) => (Ty::TObj, Passing::Into),
        // The one value of `Unit` is a number in the pointer bits, with nothing to own.
        ("Unit" | "PUnit", 0) => (Ty::Tagged, Passing::Value),
        ("BitVec", 1) => (Ty::TObj, Passing::Value),
        ("String" | "ByteArray" | "FloatArray", 0) | ("Array", 1) => (Ty::Obj, Passing::Either),
        ("Std.HashMap", _) | ("Std.HashSet", _) | ("Prod", 2) | ("Except", 2) => (Ty::Obj, Passing::Either),
        ("List", 1) | ("Option", 1) => (Ty::TObj, Passing::Either),
        (name, _) if collection(name).is_some() => (Ty::Obj, Passing::Either),
        (name, 0) if held(name, module).is_some() => {
            // An opaque type is passed as an object. A foreign type is passed as Lean says.
            let passed = module.types.iter().find(|t| t.name == name).and_then(|t| t.passed);
            (passed.unwrap_or(Ty::TObj), Passing::Either)
        }
        _ => {
            let def = module.types.iter().find(|t| t.name == *name && t.params.len() == args.len())?;
            (representation(def, args, cx)?, Passing::Either)
        }
    };
    let param = match passing {
        Passing::Value => rust.clone(),
        Passing::Into => format!("impl ::core::convert::Into<{rust}>"),
        Passing::Either => format!("impl {rt}::Pass<{rust}>"),
    };
    Some(Surface { param, owned: rust, ir, codec, passing })
}

pub(crate) const SUPPORTED_TYPES: &str = "the fixed-width integers, Bool, Char, Float, Float32, Nat, Int, String, \
                               BitVec of 8, 16, 32 or a multiple of 64 bits, structures and inductive types of the block, ByteArray, FloatArray, Std.HashMap, Std.HashSet, opaque and foreign types that Cargo.toml gives a Rust type, the collections of `import Inlean`, and Array, List, Option, Except and pairs of these";

/// Why a type cannot cross, as words that follow the type: one that mentions one of the type
/// parameters `generics`, which are those of `holder`, or any other. `instead` is what to do
/// about the first kind.
fn why_not(ty: &LeanTy, generics: &[impl AsRef<str>], holder: &str, instead: &str) -> String {
    // The list of all types would mislead here: over a type parameter, not all of them can.
    match (0..).zip(generics).find(|(index, _)| mentions(ty, *index)) {
        Some((_, name)) => format!(
            "a type over a type parameter that cannot cross into Rust: {holder} `{}` itself, and \
             `Array`, `List`, `Option`, `Except`, pairs and the block's own structures and inductive types over it, but \
             no class instance, function, map or collection of `import Inlean`; {instead} at concrete types \
             for those",
            name.as_ref()
        ),
        None => format!("a type that cannot cross into Rust yet (supported: {SUPPORTED_TYPES})"),
    }
}

/// Why a type of an exported signature cannot cross, as words that follow the type. `generics`
/// are the names of the function's type parameters.
pub(crate) fn cannot_cross(ty: &LeanTy, generics: &[&str]) -> String {
    why_not(ty, generics, "a generic export can carry", "export the function")
}

/// The same for the type of a field of a type of the block, whose parameters are `params`.
fn field_cannot_cross(ty: &LeanTy, params: &[String]) -> String {
    why_not(ty, params, "a type with parameters can hold", "define the type")
}

/// What is wrong with the name of a type of the block that `ty` mentions, if anything, where
/// the generated Rust has the type parameters `generics`: number `i` of them is `T{i}` there,
/// and a type of that name would be hidden by it. The names of the type parameters are the
/// same whatever a block declares, so it is the type that has to give way.
pub(crate) fn hidden_problem(ty: &LeanTy, generics: &[impl AsRef<str>], module: &Module) -> Option<String> {
    let LeanTy::Const(name, args) = ty else { return None };
    // The crate's own type for this one is named by its path, with nothing of the block in it.
    if primitive(ty, module).is_some() {
        return None;
    }
    // So is a type that a Rust value stands for. Any other type of the block is named as it is.
    let def = module.types.iter().find(|t| t.name == *name && t.params.len() == args.len());
    if let Some(def) = def.filter(|_| held(name, module).is_none()) {
        let rust = rust_type_name(def).ok()?;
        if let Some(index) = (0..generics.len()).find(|i| rust == format!("T{i}")) {
            return Some(format!(
                "the type `{name}` and the type parameter `{}` would both be `{rust}` in Rust; rename the type",
                generics[index].as_ref()
            ));
        }
    }
    args.iter().find_map(|arg| hidden_problem(arg, generics, module))
}

const KEYWORDS: &[&str] = &[
    "abstract", "as", "async", "await", "become", "box", "break", "const", "continue", "crate", "do", "dyn", "else",
    "enum", "extern", "false", "final", "fn", "for", "gen", "if", "impl", "in", "let", "loop", "macro", "match", "mod",
    "move", "mut", "override", "priv", "pub", "ref", "return", "self", "Self", "static", "struct", "super", "trait",
    "true", "try", "type", "typeof", "unsafe", "unsized", "use", "virtual", "where", "while", "yield",
];

pub(crate) fn is_plain_identifier(name: &str) -> bool {
    let mut chars = name.chars();
    let first_ok = chars.next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_');
    first_ok && name != "_" && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') && !KEYWORDS.contains(&name)
}

/// `fooBar` and `FooBar` as `foo_bar`.
pub(crate) fn snake_case(name: &str) -> String {
    let mut out = String::new();
    for (i, c) in name.chars().enumerate() {
        if c.is_ascii_uppercase() && i != 0 && !out.ends_with('_') {
            out.push('_');
        }
        out.push(c.to_ascii_lowercase());
    }
    out
}

/// `circle` and `big_circle` as `Circle` and `BigCircle`.
fn upper_camel_case(name: &str) -> String {
    let mut out = String::new();
    let mut upper = true;
    for c in name.chars() {
        if c == '_' {
            upper = true;
        } else if upper {
            out.push(c.to_ascii_uppercase());
            upper = false;
        } else {
            out.push(c);
        }
    }
    out
}

fn last_component(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

/// The name of the Rust type generated for a type of the snippet.
fn rust_type_name(def: &TypeDef) -> Result<String, String> {
    let name = upper_camel_case(last_component(&def.name));
    if !is_plain_identifier(&name) {
        return Err(format!("the type `{}` has a name that cannot be a Rust type name", def.name));
    }
    Ok(name)
}

/// The name of the hidden type that converts values of a generated type.
fn codec_name(def: &TypeDef) -> Result<String, String> {
    Ok(format!("__{}Codec", rust_type_name(def)?))
}

/// Whether the Rust type generated for a type of the snippet is a struct. Any other is an enum.
fn is_struct(def: &TypeDef) -> bool {
    def.structure && def.ctors.len() == 1
}

/// The fields of a constructor that exist at run time.
fn stored(ctor: &CtorDef) -> impl Iterator<Item = &FieldDef> {
    ctor.fields.iter().filter(|f| f.layout != Layout::Erased)
}

/// `ty` with the type parameters replaced by `args`.
fn substitute(ty: &LeanTy, args: &[LeanTy]) -> LeanTy {
    match ty {
        LeanTy::Param(i) => args.get(*i as usize).cloned().unwrap_or(LeanTy::Other),
        LeanTy::Const(name, inner) => LeanTy::Const(name.clone(), inner.iter().map(|t| substitute(t, args)).collect()),
        other => other.clone(),
    }
}

/// The IR type of a value of the type applied to `args`: its own, or for a trivial structure
/// that of its field.
fn representation(def: &TypeDef, args: &[LeanTy], cx: Context) -> Option<Ty> {
    match def.trivial {
        Some(index) => {
            let field = &def.ctors.first()?.fields.get(index as usize)?.ty;
            surface(&substitute(field, args), cx.rt, cx.module, cx.unique, cx.signature).map(|s| s.ir)
        }
        None => Some(def.ir),
    }
}

/// Whether a value of type `from` can contain a value of the type named `to`.
fn reaches(module: &Module, from: &LeanTy, to: &str, seen: &mut Vec<String>) -> bool {
    let LeanTy::Const(name, args) = from else { return false };
    if name == to {
        return true;
    }
    if args.iter().any(|arg| reaches(module, arg, to, seen)) {
        return true;
    }
    if seen.contains(name) {
        return false;
    }
    seen.push(name.clone());
    module
        .types
        .iter()
        .filter(|t| t.name == *name)
        .flat_map(|t| &t.ctors)
        .flat_map(stored)
        .any(|field| reaches(module, &field.ty, to, seen))
}

/// Whether `ty` is or mentions the type named `name`.
fn names(ty: &LeanTy, name: &str) -> bool {
    matches!(ty, LeanTy::Const(own, args) if own == name || args.iter().any(|arg| names(arg, name)))
}

/// Whether `ty` mentions type parameter `index`.
pub(crate) fn mentions(ty: &LeanTy, index: u32) -> bool {
    match ty {
        LeanTy::Param(i) => *i == index,
        LeanTy::Const(_, args) => args.iter().any(|arg| mentions(arg, index)),
        LeanTy::Fun(Some((params, ret))) => params.iter().any(|ty| mentions(ty, index)) || mentions(ret, index),
        _ => false,
    }
}

/// Whether a value of type `ty` can hold a value of type parameter `index`, where `held` says
/// which of their parameters the types of the block hold, in the order of `module.types`.
fn holds(module: &Module, held: &[Vec<bool>], ty: &LeanTy, index: u32) -> bool {
    match ty {
        LeanTy::Param(i) => *i == index,
        LeanTy::Const(name, args) => {
            // A type of the block holds an argument where it holds the parameter the argument
            // is for. Any other type holds each of its arguments.
            let own = module.types.iter().position(|t| t.name == *name && t.params.len() == args.len());
            args.iter().enumerate().any(|(i, arg)| own.is_none_or(|ty| held[ty][i]) && holds(module, held, arg, index))
        }
        // No field can be a function. One that is has an error of its own, at its type.
        LeanTy::Fun(Some((params, ret))) => params.iter().chain([&**ret]).any(|ty| holds(module, held, ty, index)),
        _ => false,
    }
}

/// Whether a value of the type `def` can hold a value of its parameter `index`: a field has
/// the parameter as its type, or a type over it that holds it. A field that passes the
/// parameter on to the type itself holds none by that, also when it does so through other
/// types, and Rust refuses a type parameter that a type uses in no other way. So what the types
/// of the block hold is the least that their fields give: nothing at first, and then whatever
/// a field shows, until nothing is added. Every field counts, also one that cannot cross,
/// which is for the type that has it to report.
fn holds_parameter(module: &Module, def: &TypeDef, index: usize) -> bool {
    let mut held: Vec<Vec<bool>> = module.types.iter().map(|t| vec![false; t.params.len()]).collect();
    loop {
        let mut added = false;
        for (ty, of) in module.types.iter().enumerate() {
            for param in 0..of.params.len() {
                let fields = || of.ctors.iter().flat_map(|ctor| &ctor.fields);
                let shown = || fields().any(|field| holds(module, &held, &field.ty, param as u32));
                if !held[ty][param] && shown() {
                    held[ty][param] = true;
                    added = true;
                }
            }
        }
        if !added {
            break;
        }
    }
    module.types.iter().position(|t| t.name == def.name).is_some_and(|ty| held[ty][index])
}

/// Why the Rust type of `ty` cannot be `Eq` and `Hash`, if it cannot, as words that follow
/// "a type that". A type that is being checked already is assumed to be hashable, which is
/// right for recursion.
fn unhashable(module: &Module, ty: &LeanTy, seen: &mut Vec<String>) -> Option<&'static str> {
    const UNHASHED: &str = "holds a float or a map, which Rust cannot hash";
    // Nothing is known about a type the crate brought.
    const NAMED: &str = "is or holds a type the crate names in Cargo.toml, which may not be `Eq` and `Hash`";
    let (name, args) = match ty {
        LeanTy::Param(_) => return None,
        LeanTy::Const(..) if primitive(ty, module).is_some() => return Some(NAMED),
        LeanTy::Const(name, _) if held(name, module).is_some() => return Some(NAMED),
        LeanTy::Const(name, _) if collection(name).is_some() => {
            return Some("is or holds a collection of inlean's library, which Lean has no equality for")
        }
        LeanTy::Const(name, args) => (name.as_str(), args),
        _ => return Some("has no Rust type"),
    };
    if matches!(name, "Float" | "Float32" | "FloatArray" | "Std.HashMap" | "Std.HashSet") {
        return Some(UNHASHED);
    }
    let arguments = args.iter().filter(|a| !matches!(a, LeanTy::Other | LeanTy::Lit(_)));
    if let Some(reason) = arguments.into_iter().find_map(|arg| unhashable(module, arg, seen)) {
        return Some(reason);
    }
    let def = module.types.iter().find(|t| t.name == name)?;
    if seen.iter().any(|s| s == name) {
        return None;
    }
    seen.push(name.to_owned());
    def.ctors.iter().flat_map(stored).find_map(|field| unhashable(module, &field.ty, seen))
}

/// Whether the Rust type of `ty` can be `Eq` and `Hash`.
fn hashable(module: &Module, ty: &LeanTy, seen: &mut Vec<String>) -> bool {
    unhashable(module, ty, seen).is_none()
}

/// A field of a constructor as the generated code sees it.
struct Field<'a> {
    def: &'a FieldDef,
    /// Its name in the Rust definition.
    name: String,
    /// Its Rust type in the definition.
    ty: String,
    /// The codec of its type.
    codec: String,
}

/// The methods that the Rust type of a structure with a proof has whatever its fields are. One
/// named after a field would be called in place of these.
const METHODS: &[&str] = &["clone", "clone_from", "eq", "ne", "fmt", "hash", "into_parts"];

/// The stored fields of a constructor. A proof is not one of them, and only a struct can leave it
/// out: its fields can be private, which those of an enum cannot.
fn fields<'a>(def: &TypeDef, ctor: &'a CtorDef, cx: Context) -> Result<Vec<Field<'a>>, String> {
    let mut out = Vec::new();
    for (i, field) in ctor.fields.iter().enumerate() {
        match field.layout {
            Layout::Erased if is_proof(field) && is_struct(def) => continue,
            Layout::Erased if is_proof(field) => {
                return Err(format!(
                    "the type `{}` has a proof in its constructor `{}` (`{} : {}`), and a Rust enum cannot keep its \
                     variants from being built without it; put the fields and the proof in a structure of the block, and \
                     give the constructor a field of that type",
                    def.name,
                    last_component(&ctor.name),
                    field.name,
                    field.pp
                ));
            }
            Layout::Erased | Layout::Other => {
                return Err(format!(
                    "the type `{}` has a field (`{} : {}`) that has no Rust counterpart",
                    def.name, field.name, field.pp
                ));
            }
            _ => {}
        }
        let hidden = || hidden_problem(&field.ty, &def.params, cx.module);
        if let Some(problem) = held_problem(&field.ty, cx.module, cx.signature).or_else(hidden) {
            return Err(format!("the type `{}` has a field `{} : {}`, but {problem}", def.name, field.name, field.pp));
        }
        let mapping = map(&field.ty, cx, false).ok_or_else(|| {
            let why = field_cannot_cross(&field.ty, &def.params);
            format!("the type `{}` has a field `{} : {}`, {why}", def.name, field.name, field.pp)
        })?;
        let name = snake_case(&field.name);
        let name = if is_plain_identifier(&name) { name } else { format!("field{i}") };
        if let Some(proof) = proof(def) {
            if let Some(what) = unstable(&field.ty, cx.module) {
                return Err(format!(
                    "the type `{}` has a field `{} : {}`, but it carries a proof (`{} : {}`) about one Lean value, so it \
                     cannot hold {what}",
                    def.name, field.name, field.pp, proof.name, proof.pp
                ));
            }
            if METHODS.contains(&name.as_str()) {
                return Err(format!(
                    "the type `{}` has a proof as a field, so its field `{} : {}` is read by a method, and `{name}` would \
                     hide a method the Rust type already has; rename the field",
                    def.name, field.name, field.pp
                ));
            }
        }
        out.push(Field { def: field, name, ty: mapping.rust, codec: mapping.codec });
    }
    Ok(out)
}

fn scalar_kind(ty: Ty) -> &'static str {
    match ty {
        Ty::U8 => "uint8",
        Ty::U16 => "uint16",
        Ty::U32 => "uint32",
        Ty::U64 => "uint64",
        Ty::F32 => "float32",
        _ => "float",
    }
}

/// Whether a constructor is a number in the pointer bits: it has nothing to store.
fn is_unit(ctor: &CtorDef) -> bool {
    let c = &ctor.ctor;
    c.size == 0 && c.usize == 0 && c.ssize == 0
}

/// An expression for the Lean object of constructor `ctor`, whose fields are in the
/// variables `f0`, `f1` and so on: the values themselves when they are `owned`, and
/// references to them otherwise.
fn build(ctor: &CtorDef, fields: &[Field], owned: bool, rt: &str) -> String {
    let c = &ctor.ctor;
    if is_unit(ctor) {
        return format!("{rt}::box_({})", c.cidx);
    }
    let convert = if owned { "into_lean" } else { "to_lean" };
    let mut out = String::from("{ ");
    // Every field becomes a Lean value before the object is made, so that a conversion that
    // panics leaves nothing half built behind.
    for (i, field) in fields.iter().enumerate() {
        let _ = write!(out, "let v{i} = <{} as {rt}::Codec>::{convert}(f{i}); ", field.codec);
    }
    let _ = write!(out, "let object = {rt}::alloc_ctor({}, {}, {}, {}); ", c.cidx, c.size, c.usize, c.ssize);
    for (i, field) in fields.iter().enumerate() {
        // An object field holds the value as an object. A scalar field holds it as Lean
        // passes it, which is the codec's representation.
        let _ = match field.def.layout {
            Layout::Object(index) => write!(out, "{rt}::ctor_set(object, {index}, v{i}.into_object()); "),
            Layout::Usize(slot) => write!(out, "{rt}::ctor_set_usize(object, {slot}, v{i}.into_raw()); "),
            Layout::Scalar { offset, ty } => {
                write!(out, "{rt}::ctor_set_{}(object, {}, {offset}, v{i}.into_raw()); ", scalar_kind(ty), c.size + c.usize)
            }
            Layout::Erased | Layout::Other => Ok(()),
        };
    }
    out.push_str("object }");
    out
}

/// An expression for the Rust value of constructor `ctor`, read out of the variable `object`,
/// whose reference is given up. `make` writes the Rust value from an expression per field.
fn take(ctor: &CtorDef, fields: &[Field], rt: &str, make: &dyn Fn(Vec<String>) -> String) -> String {
    let c = &ctor.ctor;
    if is_unit(ctor) {
        return make(Vec::new());
    }
    // The fields are read as Lean values and the object given up before any of them is
    // converted: taken if nothing else refers to the object, shared with it otherwise.
    let mut out = format!("{{ let fields = {rt}::codec::Fields::of(object); ");
    for (i, field) in fields.iter().enumerate() {
        let codec = &field.codec;
        let _ = match field.def.layout {
            Layout::Object(index) => write!(out, "let v{i} = fields.object::<{codec}>({index}); "),
            Layout::Usize(slot) => {
                write!(out, "let v{i} = {rt}::Value::<{codec}>::from_raw({rt}::ctor_get_usize(object, {slot})); ")
            }
            Layout::Scalar { offset, ty } => write!(
                out,
                "let v{i} = {rt}::Value::<{codec}>::from_raw({rt}::ctor_get_{}(object, {}, {offset})); ",
                scalar_kind(ty),
                c.size + c.usize
            ),
            Layout::Erased | Layout::Other => Ok(()),
        };
    }
    out.push_str("fields.done(); ");
    let values =
        fields.iter().enumerate().map(|(i, f)| format!("{}: <{} as {rt}::Codec>::from_lean(v{i})", f.name, f.codec)).collect();
    let _ = write!(out, "{} }}", make(values));
    out
}

/// The methods that read a struct with private fields: one for each field, and one that takes
/// the struct apart.
fn readers(fields: &[Field], cx: Context) -> String {
    let mut out = String::new();
    for Field { def, name, ty, .. } in fields {
        // What an exported function takes by value is returned by value.
        let copied = !matches!(def.ty, LeanTy::Param(_))
            && surface(&def.ty, cx.rt, cx.module, cx.unique, cx.signature).is_some_and(|s| s.passing == Passing::Value);
        let by = if copied { "" } else { "&" };
        let _ = writeln!(out, "    #[doc = {:?}]", format!(" The field `{}`.", def.name));
        let _ = writeln!(out, "    pub fn {name}(&self) -> {by}{ty} {{\n        {by}self.{name}\n    }}");
    }
    let list = |item: fn(&Field) -> String| fields.iter().map(item).collect::<Vec<_>>().join(", ");
    let (types, values) = (list(|f| f.ty.clone()), list(|f| format!("self.{}", f.name)));
    let (doc, types, values) = match fields.len() {
        1 => (format!(" The field `{}`, without the proof.", fields[0].def.name), types, values),
        _ => (" The fields in order, without the proof.".to_owned(), format!("({types})"), format!("({values})")),
    };
    let _ = writeln!(out, "    #[doc = {doc:?}]");
    let _ = writeln!(out, "    pub fn into_parts(self) -> {types} {{\n        {values}\n    }}");
    out
}

/// The Rust definition of one type of the snippet, with its codec.
fn definition(def: &TypeDef, generated: &[&TypeDef], rt: &str, module: &Module, unique: &str) -> Result<String, String> {
    let name = rust_type_name(def)?;
    if generated.iter().filter(|t| rust_type_name(t).as_deref() == Ok(&name)).count() > 1 {
        return Err(format!("two types of the block would both be the Rust type `{name}`"));
    }
    if let (Some(_), false) = (proof(def), def.params.is_empty()) {
        // The Rust type of a value has to say of which Lean type it is: that is the one the proof
        // was made at.
        let names = def.params.iter().map(|param| format!("`{param}`")).collect::<Vec<_>>().join(", ");
        let s = if def.params.len() == 1 { "" } else { "s" };
        return Err(format!(
            "the type `{0}` has a proof as a field and takes type parameters ({names}); several Lean types have one Rust \
             type, as `Array` and `List` are both `Vec`, so the Rust type of `{0}` would not say at which type a proof \
             was made; write the structure at the types it is used at, without the parameter{s}",
            def.name
        ));
    }
    // Its definition has a type parameter `T{i}` for each parameter, and its codec a `C{i}`.
    for (i, param) in def.params.iter().enumerate() {
        if name == format!("T{i}") {
            return Err(format!(
                "the type `{}` and its type parameter `{param}` would both be `{name}` in Rust; rename the type",
                def.name
            ));
        }
        if name == format!("C{i}") {
            return Err(format!(
                "the type `{}` would be `{name}` in Rust, a name that the code generated for a type with parameters \
                 uses itself; rename the type",
                def.name
            ));
        }
    }
    let cx = Context { rt, module, unique, container: Some(&def.name), signature: Signature::Bound, stated: None };
    let ctors = def.ctors.iter().map(|c| fields(def, c, cx).map(|f| (c, f))).collect::<Result<Vec<_>, _>>()?;
    for (i, param) in def.params.iter().enumerate() {
        if holds_parameter(module, def, i) {
            continue;
        }
        let unused = format!("the type `{}` does not use its parameter `{param}` in any field", def.name);
        let mentioned = ctors.iter().flat_map(|(_, fields)| fields).any(|f| mentions(&f.def.ty, i as u32));
        return Err(match mentioned {
            // Only handed back to the type itself, where again nothing holds a value of it.
            true => format!("{unused}; one that mentions it only passes it on, and none holds a value of it"),
            false => unused,
        });
    }
    // `<T0, T1>` and the like, from one item per type parameter.
    let generics = |item: &dyn Fn(usize) -> String| match def.params.len() {
        0 => String::new(),
        count => format!("<{}>", (0..count).map(item).collect::<Vec<_>>().join(", ")),
    };
    let is_struct = is_struct(def);
    let sealed = proof(def).is_some();
    let variant_name = |ctor: &CtorDef| upper_camel_case(last_component(&ctor.name));
    // The path of a constructor, and the same with its fields filled by `items`.
    let path = |ctor: &CtorDef| if is_struct { name.clone() } else { format!("{name}::{}", variant_name(ctor)) };
    let with_fields = |ctor: &CtorDef, items: Vec<String>| {
        if items.is_empty() && !is_struct {
            path(ctor)
        } else if items.is_empty() && sealed {
            // Nothing is stored, and still the struct has a private field.
            format!("{} {{ proved: () }}", path(ctor))
        } else {
            format!("{} {{ {} }}", path(ctor), items.join(", "))
        }
    };
    // A pattern for a value of constructor `ctor` that binds its fields to `f0`, `f1`, ...
    let pattern = |ctor: &CtorDef, fields: &[Field]| {
        with_fields(ctor, fields.iter().enumerate().map(|(i, f)| format!("{}: f{i}", f.name)).collect())
    };

    let mut out = String::new();
    for line in def.doc.trim().lines() {
        let _ = writeln!(out, "#[doc = {:?}]", format!(" {line}"));
    }
    if sealed {
        let mut paragraphs = Vec::new();
        for field in ctors[0].0.fields.iter().filter(|f| is_proof(f)) {
            // Lean breaks a long proposition into lines.
            let pp = field.pp.lines().map(str::trim).collect::<Vec<_>>().join(" ");
            paragraphs.push(format!(" Lean proved `{} : {pp}`.", field.name));
        }
        paragraphs.push(" Only Lean code makes a value of this type.".to_owned());
        for (i, paragraph) in paragraphs.iter().enumerate() {
            if i != 0 || !def.doc.trim().is_empty() {
                out.push_str("#[doc = \"\"]\n");
            }
            let _ = writeln!(out, "#[doc = {paragraph:?}]");
        }
    }
    // `Eq` and `Hash` too where the fields allow it, so that the type can be a map key.
    let whole = LeanTy::Const(def.name.clone(), (0..def.params.len() as u32).map(LeanTy::Param).collect());
    match hashable(module, &whole, &mut Vec::new()) {
        true => out.push_str("#[derive(Clone, Debug, PartialEq, Eq, Hash)]\n"),
        false => out.push_str("#[derive(Clone, Debug, PartialEq)]\n"),
    }
    if is_struct {
        let _ = writeln!(out, "pub struct {name}{} {{", generics(&|i| format!("T{i}")));
        let visibility = if sealed { "" } else { "pub " };
        for field in &ctors[0].1 {
            let _ = writeln!(out, "    {visibility}{}: {},", field.name, field.ty);
        }
        if sealed && ctors[0].1.is_empty() {
            let _ = writeln!(out, "    proved: (),");
        }
        let _ = writeln!(out, "}}");
        if sealed && !ctors[0].1.is_empty() {
            let _ = writeln!(out, "impl{0} {name}{0} {{", generics(&|i| format!("T{i}")));
            out.push_str(&readers(&ctors[0].1, cx));
            let _ = writeln!(out, "}}");
        }
    } else {
        let _ = writeln!(out, "pub enum {name}{} {{", generics(&|i| format!("T{i}")));
        for (ctor, fields) in &ctors {
            let variant = variant_name(ctor);
            if !is_plain_identifier(&variant) {
                return Err(format!("the constructor `{}` has a name that cannot be a Rust variant", ctor.name));
            }
            if fields.is_empty() {
                let _ = writeln!(out, "    {variant},");
            } else {
                let list: Vec<String> = fields.iter().map(|f| format!("{}: {}", f.name, f.ty)).collect();
                let _ = writeln!(out, "    {variant} {{ {} }},", list.join(", "));
            }
        }
        let _ = writeln!(out, "}}");
    }

    // The codec: a type that mirrors the Lean type, with one codec per type argument.
    let codec = codec_name(def)?;
    let marker = match def.params.len() {
        0 => String::new(),
        count => format!("(::core::marker::PhantomData<({},)>)", (0..count).map(|i| format!("C{i}")).collect::<Vec<_>>().join(", ")),
    };
    let _ = writeln!(out, "#[doc(hidden)]\n#[allow(non_camel_case_types, dead_code)]");
    let _ = writeln!(out, "pub struct {codec}{}{marker};", generics(&|i| format!("C{i}")));
    let _ = writeln!(out, "#[allow(unused_parens, unused_unsafe, unused_variables, clippy::all)]");
    let _ = writeln!(
        out,
        "impl{} {rt}::Codec for {codec}{} {{",
        generics(&|i| format!("C{i}: {rt}::Codec")),
        generics(&|i| format!("C{i}"))
    );
    let _ = writeln!(out, "    type Rust = {name}{};", generics(&|i| format!("C{i}::Rust")));
    // The three conversions. How they are written follows how Lean represents the type.
    let (repr, into_lean, to_lean, from_lean);
    if let Some(index) = def.trivial {
        // Lean represents the type as its one stored field: the same value under another codec.
        let (ctor, fields) = (ctors[0].0, &ctors[0].1);
        // The index counts the proofs too, which are not among `fields`.
        let stored = ctor.fields.get(index as usize).and_then(|def| fields.iter().find(|f| std::ptr::eq(f.def, def)));
        let field = stored.ok_or("a structure Lean represents as its field has no such field")?;
        let inner = format!("<{} as {rt}::Codec>", field.codec);
        let bind = format!("let {} = value;", with_fields(ctor, vec![format!("{}: field", field.name)]));
        // A scalar is a value of either codec without a claim, which keeps `unsafe` out of a
        // block over scalars. For an object the claim is the one Lean makes: the structure
        // is its field. So it is for a scalar that Lean proved something of.
        let whole = LeanTy::Const(def.name.clone(), Vec::new());
        let scalar = any_scalar(&whole, module) && surface(&field.def.ty, rt, module, unique, cx.signature).is_some_and(|s| s.ir.scalar().is_some());
        let recast = |value: String| match scalar {
            true => format!("{rt}::Value::from_scalar({value}.into_raw())"),
            false => format!("unsafe {{ {value}.cast() }}"),
        };
        repr = format!("{inner}::Repr");
        into_lean = format!("{bind} {}", recast(format!("{inner}::into_lean(field)")));
        to_lean = format!("{bind} {}", recast(format!("{inner}::to_lean(field)")));
        let value = format!("{}: {inner}::from_lean({})", field.name, recast("value".to_owned()));
        from_lean = with_fields(ctor, vec![value]);
    } else if let Some(scalar) = def.ir.scalar() {
        // An enumeration: Lean passes the number of the constructor.
        let mut numbers = String::new();
        let mut variants = String::new();
        for (i, (ctor, fields)) in ctors.iter().enumerate() {
            let _ = write!(numbers, "{} => {}, ", pattern(ctor, fields), ctor.ctor.cidx);
            let number = if i + 1 == ctors.len() { "_".to_owned() } else { ctor.ctor.cidx.to_string() };
            let _ = write!(variants, "{number} => {}, ", with_fields(ctor, Vec::new()));
        }
        repr = scalar.to_owned();
        into_lean = format!("{rt}::Value::from_scalar(match value {{ {numbers}}})");
        to_lean = into_lean.clone();
        from_lean = format!("match value.into_raw() {{ {variants}}}");
    } else {
        let arms = |owned: bool| {
            let mut arms = String::new();
            for (ctor, fields) in &ctors {
                let _ = writeln!(arms, "                {} => {},", pattern(ctor, fields), build(ctor, fields, owned, rt));
            }
            format!("unsafe {{\n            {rt}::Value::from_raw(match value {{\n{arms}            }})\n        }}")
        };
        let mut alternatives = String::new();
        for (i, (ctor, fields)) in ctors.iter().enumerate() {
            let number = if i + 1 == ctors.len() { "_".to_owned() } else { ctor.ctor.cidx.to_string() };
            let value = take(ctor, fields, rt, &|values| with_fields(ctor, values));
            let _ = writeln!(alternatives, "                {number} => {value},");
        }
        repr = format!("{rt}::Obj");
        into_lean = arms(true);
        to_lean = arms(false);
        from_lean = format!(
            "let object = value.into_raw();\n        unsafe {{\n            match {rt}::obj_tag(object) {{\n{alternatives}            }}\n        }}"
        );
    }
    let _ = writeln!(out, "    type Repr = {repr};");
    // The default is right for every other type: one with no type parameter that can hold no
    // proof, and one that is an object.
    if sealed {
        let _ = writeln!(out, "    const ANY_SCALAR: bool = false;");
    } else if let (Some(_), [field]) = (def.trivial, &ctors[0].1[..]) {
        if is_parameter(&field.def.ty, module) || !any_scalar(&field.def.ty, module) {
            let _ = writeln!(out, "    const ANY_SCALAR: bool = <{} as {rt}::Codec>::ANY_SCALAR;", field.codec);
        }
    }
    let _ = writeln!(out, "    fn into_lean(value: Self::Rust) -> {rt}::Value<Self> {{\n        {into_lean}\n    }}");
    let _ = writeln!(out, "    fn to_lean(value: &Self::Rust) -> {rt}::Value<Self> {{\n        {to_lean}\n    }}");
    let _ = writeln!(out, "    fn from_lean(value: {rt}::Value<Self>) -> Self::Rust {{\n        {from_lean}\n    }}");
    let _ = writeln!(out, "}}");
    Ok(out)
}

/// The codec of one map or set type: it goes through an array of entries and the two
/// functions the driver added to the snippet, which live in the module `module_name`.
fn adapter_codec(index: usize, rt: &str, module: &Module, module_name: &str) -> Result<String, String> {
    let adapter = &module.adapters[index];
    let cx = Context { rt, module, unique: module_name, container: None, signature: Signature::Bound, stated: None };
    let unsupported = || "a map or set at the boundary has a key or value type that cannot cross into Rust yet".to_owned();
    let Mapping { rust, codec } = map(&adapter.ty, cx, false).ok_or_else(unsupported)?;
    let LeanTy::Const(_, args) = &adapter.ty else { return Err(unsupported()) };
    if let Some(reason) = unhashable(module, &args[0], &mut Vec::new()) {
        return Err(format!(
            "a map or set at the boundary has a key type that {reason}; convert it to an array of entries in Lean"
        ));
    }
    let key = map(&args[0], cx, true).ok_or_else(unsupported)?.codec;
    // The codec of one entry, and how an entry the Rust collection lends becomes a Lean value.
    let (entry, lend) = if adapter.map {
        let value = map(&args[1], cx, true).ok_or_else(unsupported)?.codec;
        let pair = format!("{rt}::codec::Prod<{key}, {value}>");
        let lend = format!("|(key, item)| <{pair}>::from_refs(key, item)");
        (pair, lend)
    } else {
        let lend = format!("|key| <{key} as {rt}::Codec>::to_lean(key)");
        (key, lend)
    };
    let entries = format!("{rt}::codec::Array<{entry}>");
    // A function Lean decided to give a borrowed parameter leaves the argument to the caller:
    // the value is lent, and given up when it goes out of scope.
    let borrows = |symbol: &str| module.decl(symbol).and_then(|d| d.params.first()).is_some_and(|param| param.borrow);
    let argument = |symbol: &str, value: &str| match borrows(symbol) {
        true => format!("{value}.as_raw()"),
        false => format!("{value}.into_raw()"),
    };
    let (of, to) = (&adapter.of, &adapter.to);
    let made = format!("unsafe {{ {rt}::Value::from_raw({module_name}::{of}({})) }}", argument(of, "entries"));
    // With the map given up first, entries that only the map referred to are taken, not copied.
    let release = if borrows(to) { "::core::mem::drop(value); " } else { "" };
    let mut out = String::new();
    let _ = writeln!(out, "#[doc(hidden)]\n#[allow(non_camel_case_types, dead_code)]\npub struct {codec};");
    let _ = writeln!(out, "#[allow(unused_unsafe)]\nimpl {rt}::Codec for {codec} {{");
    let _ = writeln!(out, "    type Rust = {rust};");
    let _ = writeln!(out, "    type Repr = {rt}::Obj;");
    let _ = writeln!(out, "    fn into_lean(value: Self::Rust) -> {rt}::Value<Self> {{");
    let _ = writeln!(out, "        let entries = <{entries} as {rt}::Codec>::into_lean(value.into_iter().collect());");
    let _ = writeln!(out, "        {made}\n    }}");
    let _ = writeln!(out, "    fn to_lean(value: &Self::Rust) -> {rt}::Value<Self> {{");
    let _ = writeln!(out, "        let entries = <{entries}>::from_values(value.iter().map({lend}));");
    let _ = writeln!(out, "        {made}\n    }}");
    let _ = writeln!(out, "    fn from_lean(value: {rt}::Value<Self>) -> Self::Rust {{");
    let _ = writeln!(
        out,
        "        let entries = unsafe {{ {rt}::Value::<{entries}>::from_raw({module_name}::{to}({})) }};",
        argument(to, "value")
    );
    let _ = writeln!(out, "        {release}<{entries} as {rt}::Codec>::from_lean(entries).into_iter().collect()");
    let _ = writeln!(out, "    }}\n}}");
    Ok(out)
}

/// What of the snippet crosses the boundary: the types that get a Rust definition, and the
/// map and set types that get a codec, by their place in `module.adapters`. These are the
/// ones that the signatures of the exports and of the declarations bound to Rust reach. A
/// type a Rust value stands for gets no definition, and what only its model mentions never
/// crosses.
fn crossing(module: &Module) -> (Vec<&TypeDef>, Vec<usize>) {
    fn visit<'a>(ty: &LeanTy, module: &'a Module, types: &mut Vec<&'a TypeDef>, maps: &mut Vec<usize>) {
        // A function that a declaration bound to Rust takes: what it is given and what it returns
        // cross on each call.
        if let LeanTy::Fun(Some((params, ret))) = ty {
            for ty in params.iter().chain([&**ret]) {
                visit(ty, module, types, maps);
            }
            return;
        }
        let LeanTy::Const(name, args) = ty else { return };
        if let Some(index) = module.adapters.iter().position(|a| a.ty == *ty) {
            if !maps.contains(&index) {
                maps.push(index);
            }
        }
        for arg in args {
            visit(arg, module, types, maps);
        }
        if held(name, module).is_some() || collection(name).is_some() || types.iter().any(|def| def.name == *name) {
            return;
        }
        let Some(def) = module.types.iter().find(|t| t.name == *name) else { return };
        types.push(def);
        for field in def.ctors.iter().flat_map(|ctor| &ctor.fields) {
            visit(&field.ty, module, types, maps);
        }
    }
    let (mut types, mut maps) = (Vec::new(), Vec::new());
    let bound = module.bound.iter().filter(|b| module.decl(&b.sym).is_some());
    for signed in module.exports.iter().chain(bound) {
        for param in &signed.params {
            visit(&param.ty, module, &mut types, &mut maps);
        }
        visit(&signed.ret, module, &mut types, &mut maps);
    }
    // In the order Lean reports them, which is the order of the definitions.
    let types = module.types.iter().filter(|t| types.iter().any(|def| def.name == t.name)).collect();
    maps.sort_unstable();
    (types, maps)
}

/// The Rust definitions of the snippet's types that exported signatures use, and the codecs
/// of the map and set types. `module_name` is the hidden module of the snippet's functions.
///
/// The types that carry a proof are defined in a module of their own. The expansion is part of the
/// module that has the block, where the user's code would see private fields.
pub(crate) fn definitions(module: &Module, rt: &str, module_name: &str) -> Result<String, String> {
    let mut out = String::new();
    let (generated, maps) = crossing(module);
    let (mut sealed, mut exported) = (String::new(), String::new());
    let mut named_outside = false;
    for def in &generated {
        let code = definition(def, &generated, rt, module, module_name)?;
        if proof(def).is_none() {
            out.push_str(&code);
            continue;
        }
        sealed.push_str(&code);
        let outside = |ty: &LeanTy| generated.iter().any(|t| proof(t).is_none() && names(ty, &t.name));
        named_outside |= def.ctors.iter().flat_map(stored).any(|field| outside(&field.ty));
        let _ = writeln!(exported, "#[allow(unused_imports)]\npub use {module_name}_sealed::{};", rust_type_name(def)?);
        let _ = writeln!(
            exported,
            "#[doc(hidden)]\n#[allow(unused_imports)]\npub use {module_name}_sealed::{};",
            codec_name(def)?
        );
    }
    if !sealed.is_empty() {
        let _ = writeln!(out, "#[allow(dead_code, unused_imports, clippy::all)]\nmod {module_name}_sealed {{\nuse super::*;");
        if named_outside {
            // In a block inside a function, `super` is not where the other types of the block are,
            // and a type of the same name there would be taken for one of them. This block's own
            // module is there only if they are.
            let _ = writeln!(out, "use super::{module_name} as _;");
        }
        let _ = write!(out, "{sealed}}}\n{exported}");
    }
    for index in maps {
        out.push_str(&adapter_codec(index, rt, module, module_name)?);
    }
    Ok(out)
}

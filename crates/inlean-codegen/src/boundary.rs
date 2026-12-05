//! The boundary between Rust and Lean: which Rust type stands for a Lean type in the
//! signature of a generated function, how a value is converted, and the Rust definitions
//! generated for the structures and inductive types of a snippet.
//!
//! A conversion is named by a type that implements the runtime's `Codec` trait and mirrors
//! the Lean type, because the Rust type does not determine the Lean type: `Array α` and
//! `List α` are both `Vec<T>`.

use crate::ir::{CtorDef, FieldDef, Layout, LeanTy, Module, Ty, TypeDef};
use std::fmt::Write;

/// How a value crosses between Rust and the Lean function.
pub(crate) enum Crossing {
    /// An unboxed scalar. The templates convert a Rust value to its IR form and back; `{}`
    /// is the value and `{rt}` the path of the runtime.
    Scalar { to_ir: &'static str, from_ir: &'static str },
    /// A `Nat` or `Int` parameter: anything that converts to the runtime's type of this name
    /// is accepted.
    Number(&'static str),
    /// An object made from the Rust value by [`Surface::pass`] and read back with the codec.
    Converted,
}

/// How a Lean type appears in the signature of a Rust wrapper.
pub(crate) struct Surface {
    /// The Rust type of a parameter.
    pub(crate) param: String,
    /// The Rust type of a result, and of the type nested in another.
    pub(crate) owned: String,
    /// The IR type the compiler uses for it.
    pub(crate) ir: Ty,
    pub(crate) crossing: Crossing,
    /// The type that implements `Codec` for it.
    pub(crate) codec: String,
    /// An expression for the Lean object of a parameter; `{}` is the parameter.
    pub(crate) pass: String,
}

/// The Rust type, IR type and conversions of an unboxed scalar type.
fn scalar(name: &str) -> Option<(&'static str, Ty, &'static str, &'static str)> {
    Some(match name {
        "UInt8" => ("u8", Ty::U8, "{}", "{}"),
        "UInt16" => ("u16", Ty::U16, "{}", "{}"),
        "UInt32" => ("u32", Ty::U32, "{}", "{}"),
        "UInt64" => ("u64", Ty::U64, "{}", "{}"),
        "USize" => ("usize", Ty::Usize, "{}", "{}"),
        "Float" => ("f64", Ty::F64, "{}", "{}"),
        "Float32" => ("f32", Ty::F32, "{}", "{}"),
        "Int8" => ("i8", Ty::U8, "{} as u8", "{} as i8"),
        "Int16" => ("i16", Ty::U16, "{} as u16", "{} as i16"),
        "Int32" => ("i32", Ty::U32, "{} as u32", "{} as i32"),
        "Int64" => ("i64", Ty::U64, "{} as u64", "{} as i64"),
        "ISize" => ("isize", Ty::Usize, "{} as usize", "{} as isize"),
        "Bool" => ("bool", Ty::U8, "{} as u8", "{} != 0"),
        "Char" => ("char", Ty::U32, "{} as u32", "{rt}::char_of_u32({})"),
        _ => return None,
    })
}

/// The scalar a Lean type is, if it is one.
fn scalar_of(ty: &LeanTy) -> Option<(&'static str, Ty, &'static str, &'static str)> {
    match ty {
        LeanTy::Const(name, args) if args.is_empty() => scalar(name),
        _ => None,
    }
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

/// The Rust type of a `BitVec` or an `Inlean.UInt` of this width: an unsigned integer of the same size, or
/// 64-bit limbs. Other widths would leave bits that no bit vector has.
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
    let Some(path) = primitive(ty, cx.module) else { return map_default(ty, cx, on_heap) };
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
    let plain = |rust: String| Some(Mapping { codec: format!("{rt}::codec::Plain<{rust}>"), rust });
    let (name, args) = match ty {
        // In a type's definition, a parameter is a generic parameter with a codec to match.
        LeanTy::Param(index) => return Some(Mapping { rust: format!("T{index}"), codec: format!("C{index}") }),
        LeanTy::Const(name, args) => (name.as_str(), args),
        _ => return None,
    };
    let nested = |i: usize, on_heap: bool| map(args.get(i)?, cx, on_heap);
    match (name, args.len()) {
        (name, 0) if scalar(name).is_some() => plain(scalar(name)?.0.to_owned()),
        ("Nat", 0) => plain(format!("{rt}::Nat")),
        ("Int", 0) => plain(format!("{rt}::Int")),
        ("String", 0) => plain("::std::string::String".to_owned()),
        ("ByteArray", 0) => Some(Mapping { rust: "::std::vec::Vec<u8>".to_owned(), codec: format!("{rt}::codec::ByteArray") }),
        ("FloatArray", 0) => Some(Mapping { rust: "::std::vec::Vec<f64>".to_owned(), codec: format!("{rt}::codec::FloatArray") }),
        ("Std.HashMap", _) | ("Std.HashSet", _) | ("Inlean.Map", 2) => {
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
        ("Unit" | "PUnit", 0) => plain("()".to_owned()),
        ("BitVec" | "Inlean.UInt", 1) => {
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
                codec: format!("{rt}::codec::Pair<{}, {}>", first.codec, second.codec),
            })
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
/// `rt` is the path of the runtime.
pub(crate) fn surface(ty: &LeanTy, rt: &str, module: &Module, unique: &str) -> Option<Surface> {
    let cx = Context { rt, module, unique, container: None };
    let default = surface_default(ty, cx)?;
    if primitive(ty, module).is_none() {
        return Some(default);
    }
    // The crate's own type, by value or by reference as the caller has it.
    let Mapping { rust, codec } = map(ty, cx, false)?;
    Some(Surface {
        param: format!("impl ::core::borrow::Borrow<{rust}>"),
        owned: rust,
        ir: default.ir,
        crossing: Crossing::Converted,
        pass: format!("<{codec} as {rt}::Codec>::to_lean(::core::borrow::Borrow::borrow(&{{}}))"),
        codec,
    })
}

/// [`surface`] for a type that keeps inlean's own Rust type.
fn surface_default(ty: &LeanTy, cx: Context) -> Option<Surface> {
    let Context { rt, module, .. } = cx;
    let Mapping { rust, codec } = map_default(ty, cx, false)?;
    let LeanTy::Const(name, args) = ty else { return None };
    let converted = |param: String, ir: Ty, pass: String| {
        Some(Surface { param, owned: rust.clone(), ir, crossing: Crossing::Converted, codec: codec.clone(), pass })
    };
    let by_codec = |value: &str| format!("<{codec} as {rt}::Codec>::to_lean({value})");
    match (name.as_str(), args.len()) {
        (name, 0) if scalar(name).is_some() => {
            let (_, ir, to_ir, from_ir) = scalar(name)?;
            Some(Surface {
                param: rust.clone(),
                owned: rust.clone(),
                ir,
                crossing: Crossing::Scalar { to_ir, from_ir },
                codec: codec.clone(),
                pass: String::new(),
            })
        }
        ("Nat" | "Int", 0) => Some(Surface {
            param: format!("impl ::core::convert::Into<{rust}>"),
            owned: rust.clone(),
            ir: Ty::TObj,
            crossing: Crossing::Number(if name == "Nat" { "Nat" } else { "Int" }),
            codec: codec.clone(),
            pass: String::new(),
        }),
        // A `String` given by value becomes the Lean string without a copy; a `&str` is copied.
        ("String", 0) => converted(
            "impl ::core::convert::Into<::std::string::String>".to_owned(),
            Ty::Obj,
            format!("{rt}::string::from_string({{}}.into())"),
        ),
        // Lean's unboxed arrays are a `Vec` inside: one given by value moves in without a copy.
        ("ByteArray", 0) => converted(
            "impl ::core::convert::Into<::std::vec::Vec<u8>>".to_owned(),
            Ty::Obj,
            format!("{rt}::sarray::byte_array_from_vec({{}}.into())"),
        ),
        ("FloatArray", 0) => converted(
            "impl ::core::convert::Into<::std::vec::Vec<f64>>".to_owned(),
            Ty::Obj,
            format!("{rt}::sarray::float_array_from_vec({{}}.into())"),
        ),
        ("Array", 1) | ("List", 1) => {
            let item = map(args.first()?, cx, true)?.rust;
            let ir = if name == "Array" { Ty::Obj } else { Ty::TObj };
            converted(format!("&[{item}]"), ir, format!("<{codec}>::from_slice({{}})"))
        }
        ("Std.HashMap", _) | ("Std.HashSet", _) => converted(format!("&{rust}"), Ty::Obj, by_codec("{}")),
        ("Inlean.Map", 2) => converted(format!("&{rust}"), Ty::TObj, by_codec("{}")),
        ("BitVec" | "Inlean.UInt", 1) => converted(rust.clone(), Ty::TObj, by_codec("&{}")),
        ("Option", 1) => converted(rust.clone(), Ty::TObj, by_codec("&{}")),
        ("Prod", 2) => converted(rust.clone(), Ty::Obj, by_codec("&{}")),
        ("Except", 2) => converted(rust.clone(), Ty::Obj, by_codec("&{}")),
        _ => {
            let def = module.types.iter().find(|t| t.name == *name && t.params.len() == args.len())?;
            // Taken by reference, like slices: the value is only read.
            converted(format!("&{rust}"), representation(def, args, cx)?, by_codec("{}"))
        }
    }
}

pub(crate) const SUPPORTED_TYPES: &str = "the fixed-width integers, Bool, Char, Float, Float32, Nat, Int, String, \
                               BitVec and Inlean.UInt of 8, 16, 32 or a multiple of 64 bits, structures and inductive types of the block, ByteArray, FloatArray, Std.HashMap, Std.HashSet, Inlean.Map, and Array, List, Option, Except and pairs of these";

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
            surface(&substitute(field, args), cx.rt, cx.module, cx.unique).map(|s| s.ir)
        }
        None => Some(def.ir),
    }
}

/// An unboxed scalar of IR type `ty` read out of the object `object`.
pub(crate) fn unbox(ty: Ty, object: &str, rt: &str) -> String {
    match ty {
        Ty::U32 => format!("{rt}::unbox_uint32({object})"),
        Ty::U64 => format!("{rt}::unbox_uint64({object})"),
        Ty::Usize => format!("{rt}::unbox_usize({object})"),
        Ty::F64 => format!("{rt}::unbox_float({object})"),
        Ty::F32 => format!("{rt}::unbox_float32({object})"),
        _ => format!("({rt}::unbox({object}) as {})", ty.scalar().unwrap_or("usize")),
    }
}

/// The object that holds the unboxed scalar `value` of IR type `ty`.
pub(crate) fn box_(ty: Ty, value: &str, rt: &str) -> String {
    match ty {
        Ty::U32 => format!("{rt}::box_uint32({value})"),
        Ty::U64 => format!("{rt}::box_uint64({value})"),
        Ty::Usize => format!("{rt}::box_usize({value})"),
        Ty::F64 => format!("{rt}::box_float({value})"),
        Ty::F32 => format!("{rt}::box_float32({value})"),
        _ => format!("{rt}::box_({value} as usize)"),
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

/// Whether `ty` mentions type parameter `index`.
fn mentions(ty: &LeanTy, index: u32) -> bool {
    match ty {
        LeanTy::Param(i) => *i == index,
        LeanTy::Const(_, args) => args.iter().any(|arg| mentions(arg, index)),
        _ => false,
    }
}

/// Whether the Rust type of `ty` can be `Eq` and `Hash`: it holds no float and no map.
/// A type that is being checked already is assumed to be, which is right for recursion.
fn hashable(module: &Module, ty: &LeanTy, seen: &mut Vec<String>) -> bool {
    let (name, args) = match ty {
        LeanTy::Param(_) => return true,
        // Nothing is known about a type the crate brought.
        LeanTy::Const(..) if primitive(ty, module).is_some() => return false,
        LeanTy::Const(name, args) => (name.as_str(), args),
        _ => return false,
    };
    if matches!(name, "Float" | "Float32" | "FloatArray" | "Std.HashMap" | "Std.HashSet" | "Inlean.Map") {
        return false;
    }
    if !args.iter().filter(|a| !matches!(a, LeanTy::Other | LeanTy::Lit(_))).all(|arg| hashable(module, arg, seen)) {
        return false;
    }
    let Some(def) = module.types.iter().find(|t| t.name == name) else { return true };
    if seen.iter().any(|s| s == name) {
        return true;
    }
    seen.push(name.to_owned());
    def.ctors.iter().flat_map(stored).all(|field| hashable(module, &field.ty, seen))
}

/// A field of a constructor as the generated code sees it.
struct Field<'a> {
    def: &'a FieldDef,
    /// Its name in the Rust definition and in patterns.
    name: String,
    /// Its Rust type in the definition.
    ty: String,
    /// The codec of its type.
    codec: String,
    /// The conversions of its type if it is an unboxed scalar that crosses as itself.
    scalar: Option<(&'static str, &'static str)>,
}

fn fields<'a>(def: &TypeDef, ctor: &'a CtorDef, cx: Context) -> Result<Vec<Field<'a>>, String> {
    let mut out = Vec::new();
    for (i, field) in ctor.fields.iter().enumerate() {
        match field.layout {
            Layout::Erased if field.ty == LeanTy::Proof => {
                return Err(format!(
                    "the type `{}` has a proof as a field (`{} : {}`), which a Rust value cannot carry",
                    def.name, field.name, field.pp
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
        let mapping = map(&field.ty, cx, false).ok_or_else(|| {
            format!(
                "the type `{}` has a field `{} : {}`, a type that cannot cross into Rust yet (supported: {SUPPORTED_TYPES})",
                def.name, field.name, field.pp
            )
        })?;
        let name = snake_case(&field.name);
        let name = if is_plain_identifier(&name) { name } else { format!("field{i}") };
        let scalar = match primitive(&field.ty, cx.module) {
            Some(_) => None,
            None => scalar_of(&field.ty).map(|(_, _, to_ir, from_ir)| (to_ir, from_ir)),
        };
        out.push(Field { def: field, name, ty: mapping.rust, codec: mapping.codec, scalar });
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

/// Statements that build the Lean object of constructor `ctor` from bindings named after
/// the fields, each a reference to the field's value. The object is the block's value.
fn build(ctor: &CtorDef, fields: &[Field], rt: &str) -> String {
    let c = &ctor.ctor;
    if c.size == 0 && c.usize == 0 && c.ssize == 0 {
        return format!("{rt}::box_({})", c.cidx);
    }
    let mut out = format!("let object = {rt}::alloc_ctor({}, {}, {}, {}); ", c.cidx, c.size, c.usize, c.ssize);
    for field in fields {
        let (name, codec) = (&field.name, &field.codec);
        let object = format!("<{codec} as {rt}::Codec>::to_lean({name})");
        // A scalar field holds the unboxed value; for a type without a direct conversion it
        // is taken out of the boxed form.
        let scalar = |ir: Ty| match field.scalar {
            Some((to_ir, _)) => to_ir.replace("{rt}", rt).replace("{}", &format!("(*{name})")),
            None => format!("{{ let boxed = {object}; let value = {}; {rt}::dec(boxed); value }}", unbox(ir, "boxed", rt)),
        };
        let _ = match field.def.layout {
            Layout::Object(i) => write!(out, "{rt}::ctor_set(object, {i}, {object}); "),
            Layout::Usize(slot) => write!(out, "{rt}::ctor_set_usize(object, {slot}, {}); ", scalar(Ty::Usize)),
            Layout::Scalar { offset, ty } => write!(
                out,
                "{rt}::ctor_set_{}(object, {}, {offset}, {}); ",
                scalar_kind(ty),
                c.size + c.usize,
                scalar(ty)
            ),
            Layout::Erased | Layout::Other => Ok(()),
        };
    }
    out.push_str("object");
    out
}

/// An expression that reads field `field` of constructor `ctor` out of `object`.
fn read(ctor: &CtorDef, field: &Field, rt: &str) -> String {
    let codec = &field.codec;
    let scalar = |ir: Ty, raw: String| match field.scalar {
        Some((_, from_ir)) => from_ir.replace("{rt}", rt).replace("{}", &raw),
        None => format!("<{codec} as {rt}::Codec>::from_lean({})", box_(ir, &raw, rt)),
    };
    match field.def.layout {
        Layout::Object(i) => format!(
            "{{ let field = {rt}::ctor_get(object, {i}); {rt}::inc(field); <{codec} as {rt}::Codec>::from_lean(field) }}"
        ),
        Layout::Usize(slot) => scalar(Ty::Usize, format!("{rt}::ctor_get_usize(object, {slot})")),
        Layout::Scalar { offset, ty } => scalar(
            ty,
            format!("{rt}::ctor_get_{}(object, {}, {offset})", scalar_kind(ty), ctor.ctor.size + ctor.ctor.usize),
        ),
        Layout::Erased | Layout::Other => String::new(),
    }
}

/// The Rust definition of one type of the snippet, with its codec.
fn definition(def: &TypeDef, rt: &str, module: &Module, unique: &str) -> Result<String, String> {
    let name = rust_type_name(def)?;
    if module.types.iter().filter(|t| rust_type_name(t).as_deref() == Ok(&name)).count() > 1 {
        return Err(format!("two types of the block would both be the Rust type `{name}`"));
    }
    let cx = Context { rt, module, unique, container: Some(&def.name) };
    let ctors = def.ctors.iter().map(|c| fields(def, c, cx).map(|f| (c, f))).collect::<Result<Vec<_>, _>>()?;
    for (i, param) in def.params.iter().enumerate() {
        let used = ctors.iter().flat_map(|(_, fields)| fields).any(|f| mentions(&f.def.ty, i as u32));
        if !used {
            return Err(format!("the type `{}` does not use its parameter `{param}` in any field", def.name));
        }
    }
    // `<T0, T1>` and the like, from one item per type parameter.
    let generics = |item: &dyn Fn(usize) -> String| match def.params.len() {
        0 => String::new(),
        count => format!("<{}>", (0..count).map(item).collect::<Vec<_>>().join(", ")),
    };
    let is_struct = def.structure && ctors.len() == 1;
    let variant_name = |ctor: &CtorDef| upper_camel_case(last_component(&ctor.name));
    // The path of a constructor, and the same with its fields filled by `items`.
    let path = |ctor: &CtorDef| if is_struct { name.clone() } else { format!("{name}::{}", variant_name(ctor)) };
    let with_fields = |ctor: &CtorDef, items: Vec<String>| {
        if items.is_empty() && !is_struct {
            path(ctor)
        } else {
            format!("{} {{ {} }}", path(ctor), items.join(", "))
        }
    };

    let mut out = String::new();
    for line in def.doc.trim().lines() {
        let _ = writeln!(out, "#[doc = {:?}]", format!(" {line}"));
    }
    // `Eq` and `Hash` too where the fields allow it, so that the type can be a map key.
    let whole = LeanTy::Const(def.name.clone(), (0..def.params.len() as u32).map(LeanTy::Param).collect());
    match hashable(module, &whole, &mut Vec::new()) {
        true => out.push_str("#[derive(Clone, Debug, PartialEq, Eq, Hash)]\n"),
        false => out.push_str("#[derive(Clone, Debug, PartialEq)]\n"),
    }
    if is_struct {
        let _ = writeln!(out, "pub struct {name}{} {{", generics(&|i| format!("T{i}")));
        for field in &ctors[0].1 {
            let _ = writeln!(out, "    pub {}: {},", field.name, field.ty);
        }
        let _ = writeln!(out, "}}");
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
    let _ = writeln!(out, "#[allow(unused_parens, unused_unsafe)]");
    let _ = writeln!(
        out,
        "impl{} {rt}::Codec for {codec}{} {{",
        generics(&|i| format!("C{i}: {rt}::Codec")),
        generics(&|i| format!("C{i}"))
    );
    let _ = writeln!(out, "    type Rust = {name}{};", generics(&|i| format!("C{i}::Rust")));
    let _ = writeln!(out, "    fn to_lean(value: &Self::Rust) -> {rt}::Obj {{");
    let _ = writeln!(out, "        unsafe {{");
    if let Some(index) = def.trivial {
        // Lean represents the type as its one stored field.
        let field = &ctors[0].1[index as usize];
        let _ = writeln!(out, "            <{} as {rt}::Codec>::to_lean(&value.{})", field.codec, field.name);
    } else {
        let _ = writeln!(out, "            match value {{");
        for (ctor, fields) in &ctors {
            let bindings = fields.iter().map(|f| f.name.clone()).collect();
            let _ = writeln!(out, "                {} => {{ {} }}", with_fields(ctor, bindings), build(ctor, fields, rt));
        }
        let _ = writeln!(out, "            }}");
    }
    let _ = writeln!(out, "        }}\n    }}");
    let _ = writeln!(out, "    unsafe fn from_lean(object: {rt}::Obj) -> Self::Rust {{");
    if let Some(index) = def.trivial {
        let field = &ctors[0].1[index as usize];
        let value = format!("{}: <{} as {rt}::Codec>::from_lean(object)", field.name, field.codec);
        let _ = writeln!(out, "        {}", with_fields(ctors[0].0, vec![value]));
    } else {
        let _ = writeln!(out, "        let value = match {rt}::obj_tag(object) {{");
        for (i, (ctor, fields)) in ctors.iter().enumerate() {
            let pattern = if i + 1 == ctors.len() { "_".to_owned() } else { ctor.ctor.cidx.to_string() };
            let values = fields.iter().map(|f| format!("{}: {}", f.name, read(ctor, f, rt))).collect();
            let _ = writeln!(out, "            {pattern} => {},", with_fields(ctor, values));
        }
        let _ = writeln!(out, "        }};");
        let _ = writeln!(out, "        {rt}::dec(object);");
        let _ = writeln!(out, "        value");
    }
    let _ = writeln!(out, "    }}\n}}");
    Ok(out)
}

/// The codec of one map or set type: it goes through an array of entries and the two
/// functions the driver added to the snippet, which live in the module `module_name`.
fn adapter_codec(index: usize, rt: &str, module: &Module, module_name: &str) -> Result<String, String> {
    let adapter = &module.adapters[index];
    let cx = Context { rt, module, unique: module_name, container: None };
    let unsupported = || "a map or set at the boundary has a key or value type that cannot cross into Rust yet".to_owned();
    let Mapping { rust, codec } = map(&adapter.ty, cx, false).ok_or_else(unsupported)?;
    let LeanTy::Const(_, args) = &adapter.ty else { return Err(unsupported()) };
    if !hashable(module, &args[0], &mut Vec::new()) {
        return Err("a map or set at the boundary has a key type that holds a float or a map, \
                    which Rust cannot hash; convert it to an array of entries in Lean"
            .to_owned());
    }
    let key = map(&args[0], cx, true).ok_or_else(unsupported)?.codec;
    // How one entry becomes an object, and the codec of the array of entries.
    let (entry, entries) = if adapter.map {
        let value = map(&args[1], cx, true).ok_or_else(unsupported)?.codec;
        let pair = format!("{rt}::codec::Pair<{key}, {value}>");
        (format!("|(key, item)| <{pair}>::from_refs(key, item)"), format!("{rt}::codec::Array<{pair}>"))
    } else {
        (format!("|key| <{key} as {rt}::Codec>::to_lean(key)"), format!("{rt}::codec::Array<{key}>"))
    };
    // A function Lean decided to give a borrowed parameter leaves the argument to the caller.
    let release = |symbol: &str, object: &str| match module.decl(symbol).and_then(|d| d.params.first()) {
        Some(param) if param.borrow => format!("{rt}::dec({object}); "),
        _ => String::new(),
    };
    let (of, to) = (&adapter.of, &adapter.to);
    let mut out = String::new();
    let _ = writeln!(out, "#[doc(hidden)]\n#[allow(non_camel_case_types, dead_code)]\npub struct {codec};");
    let _ = writeln!(out, "#[allow(unused_unsafe)]\nimpl {rt}::Codec for {codec} {{");
    let _ = writeln!(out, "    type Rust = {rust};");
    let _ = writeln!(out, "    fn to_lean(value: &Self::Rust) -> {rt}::Obj {{");
    let _ = writeln!(out, "        unsafe {{");
    let _ = writeln!(out, "            let entries = {rt}::array::from_vec(value.iter().map({entry}).collect());");
    let _ = writeln!(out, "            let object = {module_name}::{of}(entries);");
    let _ = writeln!(out, "            {}object", release(of, "entries"));
    let _ = writeln!(out, "        }}\n    }}");
    let _ = writeln!(out, "    unsafe fn from_lean(object: {rt}::Obj) -> Self::Rust {{");
    let _ = writeln!(out, "        let entries = {module_name}::{to}(object);");
    let _ = writeln!(out, "        {}<{entries} as {rt}::Codec>::from_lean(entries).into_iter().collect()", release(to, "object"));
    let _ = writeln!(out, "    }}\n}}");
    Ok(out)
}

/// The Rust definitions of the snippet's types that exported signatures use, and the codecs
/// of the map and set types. `module_name` is the hidden module of the snippet's functions.
pub(crate) fn definitions(module: &Module, rt: &str, module_name: &str) -> Result<String, String> {
    let mut out = String::new();
    for def in &module.types {
        out.push_str(&definition(def, rt, module, module_name)?);
    }
    for index in 0..module.adapters.len() {
        out.push_str(&adapter_codec(index, rt, module, module_name)?);
    }
    Ok(out)
}

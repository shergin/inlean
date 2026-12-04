//! The boundary between Rust and Lean: which Rust type stands for a Lean type in the
//! signature of a generated function, and the Rust definitions generated for the structures
//! and inductive types of a snippet.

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
    /// An object built from the Rust value with `ToLean` and read back with `FromLean`.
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
}

pub(crate) fn scalar_surface(name: &str) -> Option<Surface> {
    let scalar = |rust: &str, ir, to_ir, from_ir| Surface {
        param: rust.to_owned(),
        owned: rust.to_owned(),
        ir,
        crossing: Crossing::Scalar { to_ir, from_ir },
    };
    Some(match name {
        "UInt8" => scalar("u8", Ty::U8, "{}", "{}"),
        "UInt16" => scalar("u16", Ty::U16, "{}", "{}"),
        "UInt32" => scalar("u32", Ty::U32, "{}", "{}"),
        "UInt64" => scalar("u64", Ty::U64, "{}", "{}"),
        "USize" => scalar("usize", Ty::Usize, "{}", "{}"),
        "Float" => scalar("f64", Ty::F64, "{}", "{}"),
        "Float32" => scalar("f32", Ty::F32, "{}", "{}"),
        "Int8" => scalar("i8", Ty::U8, "{} as u8", "{} as i8"),
        "Int16" => scalar("i16", Ty::U16, "{} as u16", "{} as i16"),
        "Int32" => scalar("i32", Ty::U32, "{} as u32", "{} as i32"),
        "Int64" => scalar("i64", Ty::U64, "{} as u64", "{} as i64"),
        "ISize" => scalar("isize", Ty::Usize, "{} as usize", "{} as isize"),
        "Bool" => scalar("bool", Ty::U8, "{} as u8", "{} != 0"),
        "Char" => scalar("char", Ty::U32, "{} as u32", "{rt}::char_of_u32({})"),
        _ => return None,
    })
}

/// The Rust side of a Lean type, or `None` for a type that cannot cross yet. `rt` is the
/// path of the runtime.
pub(crate) fn surface(ty: &LeanTy, rt: &str, module: &Module) -> Option<Surface> {
    let LeanTy::Const(name, args) = ty else { return None };
    let converted = |param: String, owned: String, ir| Some(Surface { param, owned, ir, crossing: Crossing::Converted });
    // The type an argument of this type has when nested, as in `Array String`.
    let nested = |i: usize| surface(args.get(i)?, rt, module).map(|s| s.owned);
    match (name.as_str(), args.len()) {
        (name, 0) if scalar_surface(name).is_some() => scalar_surface(name),
        ("Nat", 0) => Some(Surface {
            param: format!("impl ::core::convert::Into<{rt}::Nat>"),
            owned: format!("{rt}::Nat"),
            ir: Ty::TObj,
            crossing: Crossing::Number("Nat"),
        }),
        ("Int", 0) => Some(Surface {
            param: format!("impl ::core::convert::Into<{rt}::Int>"),
            owned: format!("{rt}::Int"),
            ir: Ty::TObj,
            crossing: Crossing::Number("Int"),
        }),
        ("String", 0) => converted("&str".to_owned(), "::std::string::String".to_owned(), Ty::Obj),
        ("Array", 1) => {
            let item = nested(0)?;
            converted(format!("&[{item}]"), format!("::std::vec::Vec<{item}>"), Ty::Obj)
        }
        ("Option", 1) => {
            let item = format!("::core::option::Option<{}>", nested(0)?);
            converted(item.clone(), item, Ty::TObj)
        }
        ("Prod", 2) => {
            let pair = format!("({}, {})", nested(0)?, nested(1)?);
            converted(pair.clone(), pair, Ty::Obj)
        }
        (name, count) => {
            // A type of the snippet, which gets a Rust definition of its own.
            let def = module.types.iter().find(|t| t.name == name && t.params.len() == count)?;
            let mut rust = rust_type_name(def).ok()?;
            if count != 0 {
                let arguments = (0..count).map(nested).collect::<Option<Vec<_>>>()?;
                rust = format!("{rust}<{}>", arguments.join(", "));
            }
            // Taken by reference, like `&str` and slices: the value is only read.
            converted(format!("&{rust}"), rust, representation(def, args, rt, module)?)
        }
    }
}

pub(crate) const SUPPORTED_TYPES: &str = "the fixed-width integers, Bool, Char, Float, Float32, Nat, Int, String, \
                               structures and inductive types of the block, and Array, Option and pairs of these";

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
fn snake_case(name: &str) -> String {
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
fn representation(def: &TypeDef, args: &[LeanTy], rt: &str, module: &Module) -> Option<Ty> {
    match def.trivial {
        Some(index) => {
            let field = &def.ctors.first()?.fields.get(index as usize)?.ty;
            surface(&substitute(field, args), rt, module).map(|s| s.ir)
        }
        None => Some(def.ir),
    }
}

/// The Rust name of type parameter `index` of a generated type.
fn generic_name(index: usize) -> String {
    format!("T{index}")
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

/// The Rust type of a field of type `ty` in the definition of the type named `container`.
/// A type that can contain `container` again is boxed, unless a `Vec` already puts it on
/// the heap.
fn field_type(ty: &LeanTy, container: &str, on_heap: bool, rt: &str, module: &Module) -> Option<String> {
    if let LeanTy::Param(index) = ty {
        return Some(generic_name(*index as usize));
    }
    let LeanTy::Const(name, args) = ty else { return None };
    let nested = |i: usize, on_heap: bool| field_type(args.get(i)?, container, on_heap, rt, module);
    Some(match (name.as_str(), args.len()) {
        ("Array", 1) => format!("::std::vec::Vec<{}>", nested(0, true)?),
        ("Option", 1) => format!("::core::option::Option<{}>", nested(0, on_heap)?),
        ("Prod", 2) => format!("({}, {})", nested(0, on_heap)?, nested(1, on_heap)?),
        (name, count) => match module.types.iter().find(|t| t.name == name && t.params.len() == count) {
            Some(def) => {
                let mut rust = rust_type_name(def).ok()?;
                if count != 0 {
                    // A type argument sits behind the type that takes it, never inline in ours.
                    let arguments = (0..count).map(|i| nested(i, true)).collect::<Option<Vec<_>>>()?;
                    rust = format!("{rust}<{}>", arguments.join(", "));
                }
                if !on_heap && reaches(module, ty, container, &mut Vec::new()) {
                    format!("::std::boxed::Box<{rust}>")
                } else {
                    rust
                }
            }
            None => surface(ty, rt, module)?.owned,
        },
    })
}

/// A field of a constructor as the generated code sees it.
struct Field<'a> {
    def: &'a FieldDef,
    /// Its name in the Rust definition and in patterns.
    name: String,
    ty: String,
}

fn fields<'a>(def: &TypeDef, ctor: &'a CtorDef, rt: &str, module: &Module) -> Result<Vec<Field<'a>>, String> {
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
        let ty = field_type(&field.ty, &def.name, false, rt, module).ok_or_else(|| {
            format!(
                "the type `{}` has a field `{} : {}`, a type that cannot cross into Rust yet (supported: {SUPPORTED_TYPES})",
                def.name, field.name, field.pp
            )
        })?;
        let name = snake_case(&field.name);
        let name = if is_plain_identifier(&name) { name } else { format!("field{i}") };
        out.push(Field { def: field, name, ty });
    }
    Ok(out)
}

/// Statements that build the Lean object of constructor `ctor` from bindings named after
/// the fields, each a reference to the field's value. The object is the block's value.
fn build(ctor: &CtorDef, fields: &[Field], rt: &str, module: &Module) -> String {
    let c = &ctor.ctor;
    if c.size == 0 && c.usize == 0 && c.ssize == 0 {
        return format!("{rt}::box_({})", c.cidx);
    }
    let mut out = format!("let object = {rt}::alloc_ctor({}, {}, {}, {}); ", c.cidx, c.size, c.usize, c.ssize);
    for field in fields {
        let name = &field.name;
        // A scalar field holds the unboxed value; for a type without a direct conversion it
        // is taken out of the boxed form.
        let scalar = |ir: Ty| match &field.def.ty {
            LeanTy::Const(lean, args) if args.is_empty() && scalar_surface(lean).is_some() => {
                match scalar_surface(lean).map(|s| s.crossing) {
                    Some(Crossing::Scalar { to_ir, .. }) => to_ir.replace("{rt}", rt).replace("{}", &format!("(*{name})")),
                    _ => unreachable!("scalar types cross as scalars"),
                }
            }
            _ => format!(
                "{{ let boxed = {rt}::ToLean::to_lean({name}); let value = {}; {rt}::dec(boxed); value }}",
                unbox(ir, "boxed", rt)
            ),
        };
        let _ = match field.def.layout {
            Layout::Object(i) => write!(out, "{rt}::ctor_set(object, {i}, {rt}::ToLean::to_lean({name})); "),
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
    let _ = module;
    out.push_str("object");
    out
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

/// An expression that reads field `field` of constructor `ctor` out of `object`.
fn read(ctor: &CtorDef, field: &Field, rt: &str) -> String {
    let scalar = |ir: Ty, raw: String| match &field.def.ty {
        LeanTy::Const(lean, args) if args.is_empty() && scalar_surface(lean).is_some() => {
            match scalar_surface(lean).map(|s| s.crossing) {
                Some(Crossing::Scalar { from_ir, .. }) => from_ir.replace("{rt}", rt).replace("{}", &raw),
                _ => unreachable!("scalar types cross as scalars"),
            }
        }
        _ => format!("{rt}::FromLean::from_lean({})", box_(ir, &raw, rt)),
    };
    match field.def.layout {
        Layout::Object(i) => {
            format!("{{ let field = {rt}::ctor_get(object, {i}); {rt}::inc(field); {rt}::FromLean::from_lean(field) }}")
        }
        Layout::Usize(slot) => scalar(Ty::Usize, format!("{rt}::ctor_get_usize(object, {slot})")),
        Layout::Scalar { offset, ty } => scalar(
            ty,
            format!("{rt}::ctor_get_{}(object, {}, {offset})", scalar_kind(ty), ctor.ctor.size + ctor.ctor.usize),
        ),
        Layout::Erased | Layout::Other => String::new(),
    }
}

/// Whether `ty` mentions type parameter `index`.
fn mentions(ty: &LeanTy, index: u32) -> bool {
    match ty {
        LeanTy::Param(i) => *i == index,
        LeanTy::Const(_, args) => args.iter().any(|arg| mentions(arg, index)),
        _ => false,
    }
}

/// The Rust definition of one type of the snippet, with its conversions.
fn definition(def: &TypeDef, rt: &str, module: &Module) -> Result<String, String> {
    let name = rust_type_name(def)?;
    if module.types.iter().filter(|t| rust_type_name(t).as_deref() == Ok(&name)).count() > 1 {
        return Err(format!("two types of the block would both be the Rust type `{name}`"));
    }
    let ctors = def.ctors.iter().map(|c| fields(def, c, rt, module).map(|f| (c, f))).collect::<Result<Vec<_>, _>>()?;
    let mut out = String::new();
    for line in def.doc.trim().lines() {
        let _ = writeln!(out, "#[doc = {:?}]", format!(" {line}"));
    }
    let _ = writeln!(out, "#[derive(Clone, Debug, PartialEq)]");
    let is_struct = def.structure && ctors.len() == 1;
    // `<T0, T1>` after the type's name, and the same with a bound after `impl`.
    let generics = |bound: &str| match def.params.len() {
        0 => String::new(),
        count => format!("<{}>", (0..count).map(|i| generic_name(i) + bound).collect::<Vec<_>>().join(", ")),
    };
    for (i, param) in def.params.iter().enumerate() {
        let used = ctors.iter().flat_map(|(_, fields)| fields).any(|f| mentions(&f.def.ty, i as u32));
        if !used {
            return Err(format!("the type `{}` does not use its parameter `{param}` in any field", def.name));
        }
    }
    let named = |fields: &[Field]| fields.iter().map(|f| f.name.clone()).collect::<Vec<_>>().join(", ");
    // The pattern or expression of a constructor with its fields under their names.
    let shape = |ctor: &CtorDef, fields: &[Field]| {
        let variant = if is_struct { "Self".to_owned() } else { format!("Self::{}", upper_camel_case(last_component(&ctor.name))) };
        if fields.is_empty() && !is_struct {
            variant
        } else {
            format!("{variant} {{ {} }}", named(fields))
        }
    };
    if is_struct {
        let _ = writeln!(out, "pub struct {name}{} {{", generics(""));
        for field in &ctors[0].1 {
            let _ = writeln!(out, "    pub {}: {},", field.name, field.ty);
        }
        let _ = writeln!(out, "}}");
    } else {
        let _ = writeln!(out, "pub enum {name}{} {{", generics(""));
        for (ctor, fields) in &ctors {
            let variant = upper_camel_case(last_component(&ctor.name));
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

    let _ = writeln!(out, "#[allow(unused_parens, unused_unsafe)]");
    let _ = writeln!(out, "impl{} {rt}::ToLean for {name}{} {{", generics(&format!(": {rt}::ToLean")), generics(""));
    let _ = writeln!(out, "    fn to_lean(&self) -> {rt}::Obj {{");
    let _ = writeln!(out, "        #[allow(unused_unsafe)]");
    let _ = writeln!(out, "        unsafe {{");
    if let Some(index) = def.trivial {
        // Lean represents the type as its one stored field.
        let field = &ctors[0].1[index as usize];
        let _ = writeln!(out, "            {rt}::ToLean::to_lean(&self.{})", field.name);
    } else {
        let _ = writeln!(out, "            match self {{");
        for (ctor, fields) in &ctors {
            let _ = writeln!(out, "                {} => {{ {} }}", shape(ctor, fields), build(ctor, fields, rt, module));
        }
        let _ = writeln!(out, "            }}");
    }
    let _ = writeln!(out, "        }}\n    }}\n}}");

    let _ = writeln!(out, "#[allow(unused_parens, unused_unsafe)]");
    let _ = writeln!(out, "impl{} {rt}::FromLean for {name}{} {{", generics(&format!(": {rt}::FromLean")), generics(""));
    let _ = writeln!(out, "    unsafe fn from_lean(object: {rt}::Obj) -> Self {{");
    if let Some(index) = def.trivial {
        let field = &ctors[0].1[index as usize];
        let _ = writeln!(out, "        Self {{ {}: {rt}::FromLean::from_lean(object) }}", field.name);
    } else {
        let _ = writeln!(out, "        let value = match {rt}::obj_tag(object) {{");
        for (i, (ctor, fields)) in ctors.iter().enumerate() {
            let pattern = if i + 1 == ctors.len() { "_".to_owned() } else { ctor.ctor.cidx.to_string() };
            let values: Vec<String> = fields.iter().map(|f| format!("{}: {}", f.name, read(ctor, f, rt))).collect();
            let variant = if is_struct { "Self".to_owned() } else { format!("Self::{}", upper_camel_case(last_component(&ctor.name))) };
            let value = if fields.is_empty() && !is_struct { variant } else { format!("{variant} {{ {} }}", values.join(", ")) };
            let _ = writeln!(out, "            {pattern} => {value},");
        }
        let _ = writeln!(out, "        }};");
        let _ = writeln!(out, "        {rt}::dec(object);");
        let _ = writeln!(out, "        value");
    }
    let _ = writeln!(out, "    }}\n}}");
    Ok(out)
}

/// The Rust definitions of the snippet's types that exported signatures use.
pub(crate) fn definitions(module: &Module, rt: &str) -> Result<String, String> {
    module.types.iter().map(|def| definition(def, rt, module)).collect()
}

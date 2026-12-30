//! Lean's compiler IR (`Lean.IR.Decl`) as printed by the driver, and the Lean-level
//! signatures of exported functions.

use crate::json::Json;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Ty {
    U8,
    U16,
    U32,
    U64,
    Usize,
    F64,
    F32,
    /// A proof, a type, or anything else without a run-time value.
    Erased,
    /// A pointer to a heap object.
    Obj,
    /// A pointer to a heap object, or a scalar boxed in the pointer bits.
    TObj,
    /// A scalar boxed in the pointer bits.
    Tagged,
    /// The state token of `BaseIO`, not passed at run time.
    Void,
    Struct,
    Union,
}

impl Ty {
    fn parse(json: &Json) -> Result<Ty, String> {
        Ok(match json.as_str() {
            Some("u8") => Ty::U8,
            Some("u16") => Ty::U16,
            Some("u32") => Ty::U32,
            Some("u64") => Ty::U64,
            Some("usize") => Ty::Usize,
            Some("f64") => Ty::F64,
            Some("f32") => Ty::F32,
            Some("erased") => Ty::Erased,
            Some("obj") => Ty::Obj,
            Some("tobj") => Ty::TObj,
            Some("tagged") => Ty::Tagged,
            Some("void") => Ty::Void,
            Some("struct") => Ty::Struct,
            Some("union") => Ty::Union,
            _ => return Err(format!("unknown IR type {json:?}")),
        })
    }

    /// The Rust type of an unboxed scalar, or `None` for a type that needs the object runtime.
    pub fn scalar(self) -> Option<&'static str> {
        Some(match self {
            Ty::U8 => "u8",
            Ty::U16 => "u16",
            Ty::U32 => "u32",
            Ty::U64 => "u64",
            Ty::Usize => "usize",
            Ty::F64 => "f64",
            Ty::F32 => "f32",
            _ => return None,
        })
    }

    pub fn is_int(self) -> bool {
        matches!(self, Ty::U8 | Ty::U16 | Ty::U32 | Ty::U64 | Ty::Usize)
    }

    /// The name Lean prints for this type in IR dumps.
    pub fn lean_name(self) -> &'static str {
        match self {
            Ty::U8 => "u8",
            Ty::U16 => "u16",
            Ty::U32 => "u32",
            Ty::U64 => "u64",
            Ty::Usize => "usize",
            Ty::F64 => "float",
            Ty::F32 => "float32",
            Ty::Erased => "erased",
            Ty::Obj => "obj",
            Ty::TObj => "tobj",
            Ty::Tagged => "tagged",
            Ty::Void => "void",
            Ty::Struct => "struct",
            Ty::Union => "union",
        }
    }
}

pub type Var = u32;
pub type JoinPoint = u32;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Arg {
    Var(Var),
    Erased,
}

#[derive(Debug, Clone)]
pub struct Param {
    pub var: Var,
    pub ty: Ty,
    pub borrow: bool,
}

#[derive(Debug, Clone)]
pub struct Ctor {
    pub cidx: u32,
    pub size: u32,
    pub usize: u32,
    pub ssize: u32,
    pub name: String,
}

#[derive(Debug, Clone)]
pub enum Expr {
    Ctor(Ctor, Vec<Arg>),
    Reset(u32, Var),
    Reuse(Var, Ctor, bool, Vec<Arg>),
    Proj(u32, Var),
    UProj(u32, Var),
    SProj(u32, u32, Var),
    /// Full application of the function with this symbol.
    Fap(String, Vec<Arg>),
    /// Partial application: a closure.
    Pap(String, Vec<Arg>),
    /// Application of a closure.
    Ap(Var, Vec<Arg>),
    Box(Ty, Var),
    Unbox(Var),
    /// A numeral in decimal. Its type says whether it is a machine integer or a `Nat`.
    Num(String),
    Str(String),
    IsShared(Var),
}

#[derive(Debug, Clone)]
pub enum Stmt {
    Let(Var, Ty, Expr),
    /// A join point: `body` runs when a later statement of the same block jumps to it.
    JoinPoint(JoinPoint, Vec<Param>, Block),
    Set(Var, u32, Arg),
    SetTag(Var, u32),
    USet(Var, u32, Var),
    SSet(Var, u32, u32, Var, Ty),
    Inc { var: Var, n: u32, check: bool, persistent: bool },
    Dec { var: Var, n: u32, check: bool, persistent: bool },
    Del(Var),
}

#[derive(Debug, Clone)]
pub enum Terminator {
    /// Branch on a constructor index. An alternative without an index is the default.
    Case { var: Var, ty: Ty, alts: Vec<(Option<u32>, Block)> },
    Ret(Arg),
    Jmp(JoinPoint, Vec<Arg>),
    Unreachable,
}

#[derive(Debug, Clone)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub term: Terminator,
}

#[derive(Debug, Clone)]
pub enum DeclKind {
    Fn(Block),
    /// Implemented outside Lean. The string is the C symbol, if Lean names one.
    Extern(Option<String>),
}

#[derive(Debug, Clone)]
pub struct Decl {
    /// The Lean name, for messages.
    pub name: String,
    /// The mangled symbol: unique, a valid identifier, and how other declarations refer to it.
    pub sym: String,
    pub params: Vec<Param>,
    pub ret: Ty,
    pub kind: DeclKind,
}

/// A Lean type as far as a wrapper signature needs it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LeanTy {
    /// A type constant applied to type arguments, such as `UInt32` or `Array UInt8`.
    Const(String, Vec<LeanTy>),
    /// In the definition of a type: its type parameter with this index.
    Param(u32),
    /// A numeral given to a type, as the width in `BitVec 256`.
    Lit(u64),
    /// A proposition: the parameter is a proof.
    Proof,
    /// A universe: the parameter is a type.
    Sort,
    /// A function. The types of its arguments and of its result, when Lean said them: it
    /// does not for a function whose type depends on an argument.
    Fun(Option<(Vec<LeanTy>, Box<LeanTy>)>),
    Other,
}

#[derive(Debug, Clone)]
pub struct ExportParam {
    pub name: String,
    pub ty: LeanTy,
    /// The type as Lean prints it.
    pub pp: String,
}

#[derive(Debug, Clone)]
pub struct Export {
    pub decl: String,
    pub sym: String,
    /// The name given in `@[export name]`.
    pub export: String,
    pub params: Vec<ExportParam>,
    pub ret: LeanTy,
    pub ret_pp: String,
    pub doc: String,
    /// For a declaration bound to foreign code: the function of inlean's library that Lean
    /// found it to be, by name. Such a declaration is an operation of a collection.
    pub model: Option<String>,
    /// For an operation of a collection: the types of its parameters and of its result as the
    /// function of the library states them, where the types it is used at are still its type
    /// parameters. A type that is written out there, such as the `Nat` of a size, is the
    /// operation's own, and a type parameter is the place of an element. A result that an
    /// earlier version stored has none, and is read as it was then: with the crate's types
    /// throughout.
    pub stated: Option<(Vec<LeanTy>, LeanTy)>,
    /// Where the declaration's name is in the snippet: 1-based line and 0-based column of its
    /// start and end. Line 0 when Lean has no position for it.
    pub range: ((u32, u32), (u32, u32)),
}

/// Where a constructor keeps a field.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Layout {
    /// Object field number `0`.
    Object(u32),
    /// A word-sized scalar in slot `0`, counted together with the object fields.
    Usize(u32),
    /// A scalar of the given IR type, `offset` bytes after the object and word-sized fields.
    Scalar { offset: u32, ty: Ty },
    /// A proof or a type: not stored.
    Erased,
    /// Anything else Lean may do with a field, which is not translated.
    Other,
}

#[derive(Debug, Clone)]
pub struct FieldDef {
    pub name: String,
    pub ty: LeanTy,
    /// The type as Lean prints it.
    pub pp: String,
    pub layout: Layout,
}

#[derive(Debug, Clone)]
pub struct CtorDef {
    /// The full Lean name, such as `Shape.circle`.
    pub name: String,
    pub ctor: Ctor,
    pub fields: Vec<FieldDef>,
}

/// An inductive type of the snippet that an exported signature uses.
#[derive(Debug, Clone)]
pub struct TypeDef {
    pub name: String,
    /// How Lean represents a value of the type, unless `trivial` says otherwise.
    pub ir: Ty,
    /// How Lean passes a value of the type, which for a structure it represents as its one
    /// field is how it passes that field. `None` for a type with parameters.
    pub passed: Option<Ty>,
    /// The names of its type parameters.
    pub params: Vec<String>,
    /// Declared with `structure`.
    pub structure: bool,
    /// For a type with one constructor and one stored field, the index of that field: Lean
    /// represents the type as the field itself.
    pub trivial: Option<u32>,
    pub doc: String,
    pub ctors: Vec<CtorDef>,
}

/// A `Std.HashMap` or `Std.HashSet` type at the boundary, with the functions the driver
/// added to the snippet to convert it from and to an array.
#[derive(Debug, Clone)]
pub struct Adapter {
    /// The map or set type.
    pub ty: LeanTy,
    /// A map, as opposed to a set.
    pub map: bool,
    /// The symbol of the function from an `Array` of entries to the map or set.
    pub of: String,
    /// The symbol of the function from the map or set to an `Array` of entries.
    pub to: String,
}

/// Code that can run when `by` does looks inside the type `ty`: it builds a value of it or
/// takes one apart. `by` is an export or a function the driver added, and `decl` is one
/// declaration with such code.
#[derive(Debug, Clone)]
pub struct Inspected {
    pub ty: String,
    pub by: String,
    pub decl: String,
}

/// Everything the driver reports about one snippet that elaborated without errors.
#[derive(Debug, Clone, Default)]
pub struct Module {
    /// The types of the snippet that exported signatures use.
    pub types: Vec<TypeDef>,
    /// The map and set types that exported signatures use.
    pub adapters: Vec<Adapter>,
    pub exports: Vec<Export>,
    /// The exported functions and everything they reach, standard library included.
    pub decls: Vec<Decl>,
    /// The signatures of the snippet's `@[extern]` declarations, which Lean calls and does
    /// not compile. `export` is the declaration's own name.
    pub bound: Vec<Export>,
    /// Which types of the snippet the code of each export looks inside.
    pub inspected: Vec<Inspected>,
    /// The opaque types of the snippet that exported signatures use, by name: types Lean
    /// cannot look inside, so that a Rust value of any type can stand for one of theirs.
    pub opaques: Vec<String>,
    /// The crate's choice of Rust types: a Lean type as it is written, and the path of the
    /// type that implements `Primitive` for it. Not from Lean; empty until the caller sets it.
    pub primitives: Vec<(String, String)>,
    /// The Rust types the crate names for opaque types: the name of the Lean type and the
    /// path of the Rust type. Not from Lean; empty until the caller sets it.
    pub opaque_types: Vec<(String, String)>,
    /// The Rust types the crate names for foreign types, which are types the snippet defines:
    /// the name of the Lean type and the path of the Rust type. Not from Lean; empty until
    /// the caller sets it.
    pub foreign_types: Vec<(String, String)>,
    /// The collection types of the library that the snippet has held in something other than
    /// themselves, each with the name of its holder, such as `Arc`.
    pub held_in: Vec<(LeanTy, String)>,
    /// The Rust functions the crate trusts to stand behind `@[extern]` declarations: the
    /// name of the Lean declaration and the path of the function. Not from Lean; empty until
    /// the caller sets it.
    pub trusted: Vec<(String, String)>,
}

impl Module {
    pub fn decl(&self, sym: &str) -> Option<&Decl> {
        self.decls.iter().find(|d| d.sym == sym)
    }

    /// The Rust function the crate trusts to stand behind the Lean declaration `name`.
    pub fn trusted_path(&self, name: &str) -> Option<&str> {
        self.trusted.iter().find(|(lean, _)| lean == name).map(|(_, path)| path.as_str())
    }

    /// The function of inlean's library that the Lean declaration `name` is, when it is an
    /// operation of a collection: inlean's own Rust function runs for it.
    pub fn operation(&self, name: &str) -> Option<&str> {
        self.bound.iter().find(|b| b.decl == name)?.model.as_deref()
    }

    /// Whether the declaration `name`, bound to foreign code, is generic in a type.
    pub fn generic(&self, name: &str) -> bool {
        self.bound.iter().any(|b| b.decl == name && b.params.iter().any(|p| matches!(p.ty, LeanTy::Sort)))
    }

    pub fn from_json(json: &Json) -> Result<Module, String> {
        let held_in = match json.get("held") {
            Some(held) => arr(held)?
                .iter()
                .map(|entry| Ok((parse_lean_ty(field(entry, "type")?)?, string(field(entry, "holder")?)?)))
                .collect::<Result<_, String>>()?,
            None => Vec::new(),
        };
        let exports = arr(field(json, "exports")?)?.iter().map(parse_export).collect::<Result<_, _>>()?;
        let decls = arr(field(json, "decls")?)?.iter().map(parse_decl).collect::<Result<_, _>>()?;
        let types = match json.get("types") {
            Some(types) => arr(types)?.iter().map(parse_type_def).collect::<Result<_, _>>()?,
            None => Vec::new(),
        };
        let adapters = match json.get("adapters") {
            Some(adapters) => arr(adapters)?
                .iter()
                .map(|a| {
                    Ok(Adapter {
                        ty: parse_lean_ty(field(a, "type")?)?,
                        map: field(a, "kind")?.as_str() == Some("map"),
                        of: string(field(a, "of")?)?,
                        to: string(field(a, "to")?)?,
                    })
                })
                .collect::<Result<_, String>>()?,
            None => Vec::new(),
        };
        let opaques = match json.get("opaques") {
            Some(opaques) => arr(opaques)?.iter().map(string).collect::<Result<_, _>>()?,
            None => Vec::new(),
        };
        let bound = match json.get("bound") {
            Some(bound) => arr(bound)?.iter().map(parse_export).collect::<Result<_, _>>()?,
            None => Vec::new(),
        };
        let inspected = match json.get("inspected") {
            Some(items) => arr(items)?
                .iter()
                .map(|i| {
                    Ok(Inspected {
                        ty: string(field(i, "type")?)?,
                        by: string(field(i, "by")?)?,
                        decl: string(field(i, "in")?)?,
                    })
                })
                .collect::<Result<_, String>>()?,
            None => Vec::new(),
        };
        Ok(Module {
            types,
            adapters,
            exports,
            decls,
            bound,
            inspected,
            opaques,
            primitives: Vec::new(),
            opaque_types: Vec::new(),
            foreign_types: Vec::new(),
            held_in,
            trusted: Vec::new(),
        })
    }
}

fn field<'a>(json: &'a Json, key: &str) -> Result<&'a Json, String> {
    json.get(key).ok_or_else(|| format!("missing field `{key}`"))
}

fn arr(json: &Json) -> Result<&[Json], String> {
    json.as_arr().ok_or_else(|| format!("expected an array, found {json:?}"))
}

fn string(json: &Json) -> Result<String, String> {
    json.as_str().map(str::to_owned).ok_or_else(|| format!("expected a string, found {json:?}"))
}

fn number(json: &Json) -> Result<u32, String> {
    json.as_u32().ok_or_else(|| format!("expected an index, found {json:?}"))
}

fn boolean(json: &Json) -> Result<bool, String> {
    json.as_bool().ok_or_else(|| format!("expected a boolean, found {json:?}"))
}

/// The element at `index` of an instruction encoded as an array.
fn at(items: &[Json], index: usize) -> Result<&Json, String> {
    items.get(index).ok_or_else(|| format!("instruction too short: {items:?}"))
}

fn parse_arg(json: &Json) -> Result<Arg, String> {
    if json.is_null() {
        Ok(Arg::Erased)
    } else {
        number(json).map(Arg::Var)
    }
}

fn parse_args(json: &Json) -> Result<Vec<Arg>, String> {
    arr(json)?.iter().map(parse_arg).collect()
}

fn parse_params(json: &Json) -> Result<Vec<Param>, String> {
    arr(json)?
        .iter()
        .map(|p| {
            let p = arr(p)?;
            Ok(Param { var: number(at(p, 0)?)?, ty: Ty::parse(at(p, 1)?)?, borrow: boolean(at(p, 2)?)? })
        })
        .collect()
}

fn parse_ctor(json: &Json) -> Result<Ctor, String> {
    let c = arr(json)?;
    Ok(Ctor {
        cidx: number(at(c, 0)?)?,
        size: number(at(c, 1)?)?,
        usize: number(at(c, 2)?)?,
        ssize: number(at(c, 3)?)?,
        name: string(at(c, 4)?)?,
    })
}

fn parse_expr(json: &Json) -> Result<Expr, String> {
    let e = arr(json)?;
    let tag = at(e, 0)?.as_str().ok_or("expression without a tag")?;
    Ok(match tag {
        "ctor" => Expr::Ctor(parse_ctor(at(e, 1)?)?, parse_args(at(e, 2)?)?),
        "reset" => Expr::Reset(number(at(e, 1)?)?, number(at(e, 2)?)?),
        "reuse" => Expr::Reuse(number(at(e, 1)?)?, parse_ctor(at(e, 2)?)?, boolean(at(e, 3)?)?, parse_args(at(e, 4)?)?),
        "proj" => Expr::Proj(number(at(e, 1)?)?, number(at(e, 2)?)?),
        "uproj" => Expr::UProj(number(at(e, 1)?)?, number(at(e, 2)?)?),
        "sproj" => Expr::SProj(number(at(e, 1)?)?, number(at(e, 2)?)?, number(at(e, 3)?)?),
        "fap" => Expr::Fap(string(at(e, 1)?)?, parse_args(at(e, 2)?)?),
        "pap" => Expr::Pap(string(at(e, 1)?)?, parse_args(at(e, 2)?)?),
        "ap" => Expr::Ap(number(at(e, 1)?)?, parse_args(at(e, 2)?)?),
        "box" => Expr::Box(Ty::parse(at(e, 1)?)?, number(at(e, 2)?)?),
        "unbox" => Expr::Unbox(number(at(e, 1)?)?),
        "num" => Expr::Num(string(at(e, 1)?)?),
        "str" => Expr::Str(string(at(e, 1)?)?),
        "isShared" => Expr::IsShared(number(at(e, 1)?)?),
        _ => return Err(format!("unknown expression `{tag}`")),
    })
}

fn parse_block(json: &Json) -> Result<Block, String> {
    let items = arr(json)?;
    let (last, init) = items.split_last().ok_or("empty block")?;
    let mut stmts = Vec::with_capacity(init.len());
    for item in init {
        let s = arr(item)?;
        let tag = at(s, 0)?.as_str().ok_or("statement without a tag")?;
        stmts.push(match tag {
            "let" => Stmt::Let(number(at(s, 1)?)?, Ty::parse(at(s, 2)?)?, parse_expr(at(s, 3)?)?),
            "jp" => Stmt::JoinPoint(number(at(s, 1)?)?, parse_params(at(s, 2)?)?, parse_block(at(s, 3)?)?),
            "set" => Stmt::Set(number(at(s, 1)?)?, number(at(s, 2)?)?, parse_arg(at(s, 3)?)?),
            "setTag" => Stmt::SetTag(number(at(s, 1)?)?, number(at(s, 2)?)?),
            "uset" => Stmt::USet(number(at(s, 1)?)?, number(at(s, 2)?)?, number(at(s, 3)?)?),
            "sset" => Stmt::SSet(
                number(at(s, 1)?)?,
                number(at(s, 2)?)?,
                number(at(s, 3)?)?,
                number(at(s, 4)?)?,
                Ty::parse(at(s, 5)?)?,
            ),
            "inc" | "dec" => {
                let (var, n) = (number(at(s, 1)?)?, number(at(s, 2)?)?);
                let (check, persistent) = (boolean(at(s, 3)?)?, boolean(at(s, 4)?)?);
                if tag == "inc" {
                    Stmt::Inc { var, n, check, persistent }
                } else {
                    Stmt::Dec { var, n, check, persistent }
                }
            }
            "del" => Stmt::Del(number(at(s, 1)?)?),
            _ => return Err(format!("unknown statement `{tag}`")),
        });
    }
    let t = arr(last)?;
    let tag = at(t, 0)?.as_str().ok_or("terminator without a tag")?;
    let term = match tag {
        "case" => {
            let alts = arr(at(t, 4)?)?
                .iter()
                .map(|alt| {
                    let alt = arr(alt)?;
                    let cidx = at(alt, 0)?;
                    let cidx = if cidx.is_null() { None } else { Some(number(cidx)?) };
                    Ok((cidx, parse_block(at(alt, 1)?)?))
                })
                .collect::<Result<_, String>>()?;
            Terminator::Case { var: number(at(t, 1)?)?, ty: Ty::parse(at(t, 2)?)?, alts }
        }
        "ret" => Terminator::Ret(parse_arg(at(t, 1)?)?),
        "jmp" => Terminator::Jmp(number(at(t, 1)?)?, parse_args(at(t, 2)?)?),
        "unreachable" => Terminator::Unreachable,
        _ => return Err(format!("block ends in `{tag}`, which is not a terminator")),
    };
    Ok(Block { stmts, term })
}

fn parse_decl(json: &Json) -> Result<Decl, String> {
    let kind = match json.get("body") {
        Some(body) => DeclKind::Fn(parse_block(body)?),
        None => DeclKind::Extern(field(json, "extern")?.as_str().map(str::to_owned)),
    };
    Ok(Decl {
        name: string(field(json, "name")?)?,
        sym: string(field(json, "sym")?)?,
        params: parse_params(field(json, "params")?)?,
        ret: Ty::parse(field(json, "type")?)?,
        kind,
    })
}

fn parse_lean_ty(json: &Json) -> Result<LeanTy, String> {
    Ok(match field(json, "kind")?.as_str() {
        Some("const") => LeanTy::Const(
            string(field(json, "name")?)?,
            arr(field(json, "args")?)?.iter().map(parse_lean_ty).collect::<Result<_, _>>()?,
        ),
        Some("param") => LeanTy::Param(number(field(json, "index")?)?),
        // A numeral too large to be a width or a size is as good as any other term.
        Some("nat") => string(field(json, "value")?)?.parse().map_or(LeanTy::Other, LeanTy::Lit),
        Some("proof") => LeanTy::Proof,
        Some("sort") => LeanTy::Sort,
        Some("fun") => LeanTy::Fun(match (json.get("params"), json.get("ret")) {
            (Some(params), Some(ret)) => {
                let params = arr(params)?.iter().map(parse_lean_ty).collect::<Result<_, _>>()?;
                Some((params, Box::new(parse_lean_ty(ret)?)))
            }
            _ => None,
        }),
        _ => LeanTy::Other,
    })
}

fn parse_export(json: &Json) -> Result<Export, String> {
    let params = arr(field(json, "params")?)?
        .iter()
        .map(|p| {
            Ok(ExportParam {
                name: string(field(p, "name")?)?,
                ty: parse_lean_ty(field(p, "type")?)?,
                pp: string(field(p, "pp")?)?,
            })
        })
        .collect::<Result<_, String>>()?;
    Ok(Export {
        decl: string(field(json, "decl")?)?,
        sym: string(field(json, "sym")?)?,
        export: string(field(json, "export")?)?,
        params,
        ret: parse_lean_ty(field(json, "ret")?)?,
        ret_pp: string(field(json, "retPp")?)?,
        doc: string(field(json, "doc")?)?,
        model: json.get("model").and_then(Json::as_str).map(str::to_owned),
        stated: match json.get("stated") {
            Some(stated) => {
                let params = arr(field(stated, "params")?)?.iter().map(parse_lean_ty).collect::<Result<_, String>>()?;
                Some((params, parse_lean_ty(field(stated, "ret")?)?))
            }
            None => None,
        },
        range: {
            let at = |key: &str| json.get(key).and_then(Json::as_u32).unwrap_or(0);
            ((at("line"), at("col")), (at("endLine"), at("endCol")))
        },
    })
}

fn parse_layout(json: &Json) -> Result<Layout, String> {
    let l = arr(json)?;
    Ok(match at(l, 0)?.as_str() {
        Some("object") => Layout::Object(number(at(l, 1)?)?),
        Some("usize") => Layout::Usize(number(at(l, 1)?)?),
        Some("scalar") => Layout::Scalar { offset: number(at(l, 2)?)?, ty: Ty::parse(at(l, 3)?)? },
        Some("erased") => Layout::Erased,
        _ => Layout::Other,
    })
}

fn parse_type_def(json: &Json) -> Result<TypeDef, String> {
    let ctors = arr(field(json, "ctors")?)?
        .iter()
        .map(|c| {
            let fields = arr(field(c, "fields")?)?
                .iter()
                .map(|f| {
                    Ok(FieldDef {
                        name: string(field(f, "name")?)?,
                        ty: parse_lean_ty(field(f, "type")?)?,
                        pp: string(field(f, "pp")?)?,
                        layout: parse_layout(field(f, "layout")?)?,
                    })
                })
                .collect::<Result<Vec<_>, String>>()?;
            if fields.len() != number(field(c, "arity")?)? as usize {
                return Err("a constructor's layout does not cover its fields".to_owned());
            }
            Ok(CtorDef { name: string(field(c, "name")?)?, ctor: parse_ctor(field(c, "ctor")?)?, fields })
        })
        .collect::<Result<_, String>>()?;
    Ok(TypeDef {
        name: string(field(json, "name")?)?,
        ir: Ty::parse(field(json, "ir")?)?,
        passed: match json.get("passed") {
            Some(passed) if !passed.is_null() => Some(Ty::parse(passed)?),
            _ => None,
        },
        params: match json.get("params") {
            Some(params) => arr(params)?.iter().map(string).collect::<Result<_, _>>()?,
            None => Vec::new(),
        },
        structure: boolean(field(json, "structure")?)?,
        trivial: field(json, "trivial")?.as_u32(),
        doc: json.get("doc").and_then(Json::as_str).unwrap_or_default().to_owned(),
        ctors,
    })
}

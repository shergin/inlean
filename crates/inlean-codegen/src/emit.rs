//! Translation of Lean IR to Rust source.
//!
//! The translation follows Lean's own C emitter instruction by instruction. Two constructs
//! have no direct Rust form because Rust has no `goto`:
//!
//! * A join point is a block that later code of the same scope jumps to with arguments. It
//!   becomes a labeled block that evaluates to the arguments, followed by the join point's
//!   body: `let (p,) = 'j_1: { ...; break 'j_1 (v,); }; <body using p>`. This is enough
//!   because jumps only go forward, to join points declared earlier in an enclosing scope.
//! * A self tail call becomes a reassignment of the parameters and `continue` of a loop
//!   around the function body.
//!
//! Only functions over unboxed scalars are translated so far. Anything that needs a heap
//! object is reported as [`Unsupported`] rather than translated.

use crate::ir::{Arg, Block, Decl, DeclKind, Export, Expr, JoinPoint, LeanTy, Module, Param, Stmt, Terminator, Ty, Var};
use std::collections::HashMap;
use std::fmt::Write;

/// A function that cannot be translated, and why.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unsupported {
    /// The Lean name of the exported declaration that cannot be translated, or of the
    /// function itself when no export reaches it.
    pub decl: String,
    pub message: String,
    /// Where the exported declaration is in the snippet; see [`Export::range`]. Line 0 when
    /// there is no position.
    pub range: ((u32, u32), (u32, u32)),
}

/// Whether `name` is `owner._closed_<n>`: a closed subterm of `owner` that Lean's compiler
/// turned into a constant of its own.
fn is_lifted_constant_of(name: &str, owner: &str) -> bool {
    name.strip_prefix(owner)
        .and_then(|rest| rest.strip_prefix("._closed_"))
        .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
}

/// The functions `block` calls or makes closures of, by symbol.
fn callees<'a>(block: &'a Block, out: &mut Vec<&'a str>) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let(_, _, Expr::Fap(sym, _) | Expr::Pap(sym, _)) => out.push(sym),
            Stmt::JoinPoint(_, _, body) => callees(body, out),
            _ => {}
        }
    }
    if let Terminator::Case { alts, .. } = &block.term {
        for (_, body) in alts {
            callees(body, out);
        }
    }
}

/// The first function reachable from `root`, `root` included, that could not be translated.
fn first_failure<'a>(
    module: &'a Module,
    translated: &'a HashMap<&str, Result<String, String>>,
    root: &'a str,
) -> Option<(&'a Decl, &'a str)> {
    let mut seen: Vec<&str> = Vec::new();
    let mut todo = vec![root];
    while let Some(sym) = todo.pop() {
        if seen.contains(&sym) {
            continue;
        }
        seen.push(sym);
        let Some(decl) = module.decl(sym) else { continue };
        if let Some(Err(message)) = translated.get(sym) {
            return Some((decl, message));
        }
        if let DeclKind::Fn(body) = &decl.kind {
            let mut called = Vec::new();
            callees(body, &mut called);
            // Reversed, so that the stack is popped in the order of the calls in the source.
            todo.extend(called.into_iter().rev());
        }
    }
    None
}

/// Translates `module` to Rust items: a hidden module named `module_name` holding one
/// function per Lean declaration, and next to it one public wrapper per exported function.
///
/// `runtime` is the path of the runtime crate as the generated code should name it.
///
/// A snippet reaches many standard library functions, so a construct that cannot be
/// translated usually fails in several of them at once. Each exported function is reported
/// once, with the first reason on the way from it.
pub fn emit(module: &Module, module_name: &str, runtime: &str) -> Result<String, Vec<Unsupported>> {
    let mut translated: HashMap<&str, Result<String, String>> = HashMap::new();
    for decl in &module.decls {
        if let DeclKind::Fn(body) = &decl.kind {
            translated.insert(&decl.sym, FnEmitter::new(module, decl).function(body));
        }
    }
    let mut errors = Vec::new();
    let mut wrappers = String::new();
    for export in &module.exports {
        // A signature that cannot cross into Rust is the clearer thing to report.
        let result = wrapper(module, export, module_name).and_then(|code| {
            match first_failure(module, &translated, &export.sym) {
                None => Ok(code),
                // A constant Lean lifted out of the function is part of the function as written.
                Some((decl, message)) if decl.sym == export.sym || is_lifted_constant_of(&decl.name, &export.decl) => {
                    Err(message.to_owned())
                }
                Some((decl, message)) => Err(format!("reaches `{}`, which {message}", decl.name)),
            }
        });
        match result {
            Ok(code) => wrappers.push_str(&code),
            Err(message) => errors.push(Unsupported { decl: export.decl.clone(), message, range: export.range }),
        }
    }
    if errors.is_empty() {
        // The driver only reports what the exports reach, so this is for callers that pass
        // other functions: nothing is dropped silently.
        for decl in &module.decls {
            if let Some(Err(message)) = translated.get(decl.sym.as_str()) {
                errors.push(Unsupported { decl: decl.name.clone(), message: message.clone(), range: ((0, 0), (0, 0)) });
            }
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    let functions: String =
        module.decls.iter().filter_map(|d| translated.get(d.sym.as_str())).filter_map(|r| r.as_deref().ok()).collect();
    let mut out = String::new();
    if !functions.is_empty() {
        out.push_str("#[doc(hidden)]\n");
        out.push_str(
            "#[allow(dead_code, non_snake_case, unreachable_code, unused_assignments, unused_labels, unused_mut, \
             unused_parens, unused_variables, clippy::all)]\n",
        );
        let _ = writeln!(out, "mod {module_name} {{");
        let _ = writeln!(out, "    pub use {runtime} as rt;");
        out.push_str(&functions);
        out.push_str("}\n");
    }
    out.push_str(&wrappers);
    Ok(out)
}

fn needs_objects(what: &str) -> String {
    format!("uses {what}, which needs Lean's heap objects; only code over fixed-width integers, `Bool`, `Char` and floats is translated so far")
}

/// The Rust type of a variable of IR type `ty`.
fn rust_ty(ty: Ty) -> Result<&'static str, String> {
    match ty {
        Ty::Erased => Ok("()"),
        _ => ty.scalar().ok_or_else(|| needs_objects(&format!("a value of IR type `{}`", ty.lean_name()))),
    }
}

fn indent(level: usize) -> String {
    "    ".repeat(level)
}

/// `(a, b,)`: a tuple of any arity, including one and zero.
fn tuple(items: &[String]) -> String {
    let mut out = String::from("(");
    for item in items {
        out.push_str(item);
        out.push_str(", ");
    }
    out.truncate(out.trim_end().len());
    out.push(')');
    out
}

fn describe(expr: &Expr) -> &'static str {
    match expr {
        Expr::Ctor(..) | Expr::Reset(..) | Expr::Reuse(..) => "a constructor",
        Expr::Proj(..) | Expr::UProj(..) | Expr::SProj(..) => "a field of a structure",
        Expr::Pap(..) | Expr::Ap(..) => "a closure",
        Expr::Box(..) | Expr::Unbox(..) => "a boxed value",
        Expr::Str(..) => "a string",
        Expr::IsShared(..) => "a reference count",
        Expr::Num(..) => "a `Nat` literal",
        Expr::Fap(..) => "a call",
    }
}

fn has_self_tail_call(block: &Block, sym: &str) -> bool {
    let nested = block.stmts.iter().any(|stmt| match stmt {
        Stmt::JoinPoint(_, _, body) => has_self_tail_call(body, sym),
        _ => false,
    });
    let here = match (block.stmts.last(), &block.term) {
        (Some(Stmt::Let(x, _, Expr::Fap(callee, _))), Terminator::Ret(Arg::Var(r))) => x == r && callee == sym,
        _ => false,
    };
    let in_alts = match &block.term {
        Terminator::Case { alts, .. } => alts.iter().any(|(_, b)| has_self_tail_call(b, sym)),
        _ => false,
    };
    nested || here || in_alts
}

struct FnEmitter<'a> {
    module: &'a Module,
    decl: &'a Decl,
    out: String,
    /// `Nat` literals small enough to live in a tagged pointer, by variable. They are not
    /// emitted; a call that only converts one to a machine integer is folded instead.
    nat_literals: HashMap<Var, String>,
    /// Join points that a `jmp` at the current position may target, with their parameters.
    join_points: Vec<(JoinPoint, &'a [Param])>,
}

impl<'a> FnEmitter<'a> {
    fn new(module: &'a Module, decl: &'a Decl) -> Self {
        FnEmitter { module, decl, out: String::new(), nat_literals: HashMap::new(), join_points: Vec::new() }
    }

    fn function(mut self, body: &'a Block) -> Result<String, String> {
        let looped = has_self_tail_call(body, &self.decl.sym);
        let mut params = Vec::new();
        for p in self.decl.params.iter().filter(|p| p.ty != Ty::Void) {
            params.push(format!("{}x_{}: {}", if looped { "mut " } else { "" }, p.var, rust_ty(p.ty)?));
        }
        let ret = rust_ty(self.decl.ret)?;
        let _ = writeln!(self.out, "    pub fn {}({}) -> {ret} {{", self.decl.sym, params.join(", "));
        if looped {
            let _ = writeln!(self.out, "        'start: loop {{");
            self.block(body, 3)?;
            let _ = writeln!(self.out, "        }}");
        } else {
            self.block(body, 2)?;
        }
        let _ = writeln!(self.out, "    }}");
        Ok(self.out)
    }

    fn block(&mut self, block: &'a Block, level: usize) -> Result<(), String> {
        self.statements(&block.stmts, &block.term, level)
    }

    fn statements(&mut self, stmts: &'a [Stmt], term: &'a Terminator, level: usize) -> Result<(), String> {
        let ind = indent(level);
        for (i, stmt) in stmts.iter().enumerate() {
            match stmt {
                Stmt::JoinPoint(j, params, body) => {
                    // The rest of this block is the scope that may jump to `j`.
                    let names: Vec<String> = params.iter().map(|p| format!("x_{}", p.var)).collect();
                    let types = params.iter().map(|p| rust_ty(p.ty).map(str::to_owned)).collect::<Result<Vec<_>, _>>()?;
                    let _ = writeln!(self.out, "{ind}let {}: {} = 'j_{j}: {{", tuple(&names), tuple(&types));
                    self.join_points.push((*j, params));
                    self.statements(&stmts[i + 1..], term, level + 1)?;
                    self.join_points.pop();
                    let _ = writeln!(self.out, "{ind}}};");
                    return self.block(body, level);
                }
                Stmt::Let(x, _, Expr::Fap(callee, args))
                    if i + 1 == stmts.len()
                        && *callee == self.decl.sym
                        && matches!(term, Terminator::Ret(Arg::Var(r)) if r == x) =>
                {
                    return self.tail_call(args, level);
                }
                Stmt::Let(x, ty, expr) => self.let_(*x, *ty, expr, level)?,
                Stmt::Set(..) | Stmt::SetTag(..) | Stmt::USet(..) | Stmt::SSet(..) => {
                    return Err(needs_objects("an in-place update of a structure"));
                }
                Stmt::Inc { .. } | Stmt::Dec { .. } | Stmt::Del(..) => {
                    return Err(needs_objects("a reference count"));
                }
            }
        }
        self.terminator(term, level)
    }

    fn let_(&mut self, x: Var, ty: Ty, expr: &Expr, level: usize) -> Result<(), String> {
        let ind = indent(level);
        match expr {
            Expr::Num(digits) if ty.is_int() => {
                let _ = writeln!(self.out, "{ind}let x_{x}: {} = {digits};", rust_ty(ty)?);
            }
            Expr::Num(digits) if ty == Ty::Tagged => {
                self.nat_literals.insert(x, digits.clone());
            }
            Expr::Fap(callee, args) => {
                let callee = self.module.decl(callee).ok_or_else(|| format!("refers to `{callee}`, which Lean did not report"))?;
                let value = self.call(callee, args)?;
                let _ = writeln!(self.out, "{ind}let x_{x}: {} = {value};", rust_ty(ty)?);
            }
            other => return Err(needs_objects(describe(other))),
        }
        Ok(())
    }

    /// An argument passed where a value of type `expected` is required.
    fn arg(&self, arg: Arg, expected: Ty) -> Result<String, String> {
        match arg {
            Arg::Var(v) if self.nat_literals.contains_key(&v) => Err(needs_objects("a `Nat` value")),
            Arg::Var(v) => Ok(format!("x_{v}")),
            Arg::Erased if expected == Ty::Erased => Ok("()".to_owned()),
            Arg::Erased => Err(needs_objects(&format!("an erased value passed as `{}`", expected.lean_name()))),
        }
    }

    fn call(&self, callee: &Decl, args: &[Arg]) -> Result<String, String> {
        if args.len() != callee.params.len() {
            return Err(format!("calls `{}` with {} arguments instead of {}", callee.name, args.len(), callee.params.len()));
        }
        if matches!(callee.name.as_str(), "Float.ofScientific" | "Float32.ofScientific") {
            // What the user wrote is `0.5`; Lean builds it from `Nat` values at run time.
            return Err("uses a float literal, which cannot be translated yet".to_owned());
        }
        let pairs = callee.params.iter().zip(args);
        match &callee.kind {
            DeclKind::Extern(Some(symbol)) => {
                if let Some(folded) = self.fold_of_nat(symbol, args) {
                    return Ok(folded);
                }
                let path = inlean_runtime::scalar::resolve(symbol).ok_or_else(|| {
                    format!("calls `{}` (`{symbol}` in Lean's runtime), which is not available yet", callee.name)
                })?;
                // As in C: proofs and types are not passed to runtime functions.
                let rendered = pairs
                    .filter(|(p, _)| !matches!(p.ty, Ty::Erased | Ty::Void))
                    .map(|(p, a)| self.arg(*a, p.ty))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(format!("rt::{path}({})", rendered.join(", ")))
            }
            DeclKind::Extern(None) => Err(format!("calls `{}`, which has no Lean implementation to translate", callee.name)),
            DeclKind::Fn(_) => {
                let rendered =
                    pairs.filter(|(p, _)| p.ty != Ty::Void).map(|(p, a)| self.arg(*a, p.ty)).collect::<Result<Vec<_>, _>>()?;
                Ok(format!("{}({})", callee.sym, rendered.join(", ")))
            }
        }
    }

    /// Lean leaves `IntN.ofNat <literal>` and friends as a run-time conversion of a `Nat`.
    /// With the literal known the result is a constant: the literal modulo the width.
    fn fold_of_nat(&self, symbol: &str, args: &[Arg]) -> Option<String> {
        let ty = match symbol {
            "lean_uint8_of_nat" | "lean_int8_of_nat" => "u8",
            "lean_uint16_of_nat" | "lean_int16_of_nat" => "u16",
            "lean_uint32_of_nat" | "lean_int32_of_nat" => "u32",
            "lean_uint64_of_nat" | "lean_int64_of_nat" => "u64",
            "lean_usize_of_nat" | "lean_isize_of_nat" => "usize",
            _ => return None,
        };
        let [Arg::Var(v)] = args else { return None };
        // A tagged literal is below 2^32, so it fits `u64` and the cast below is the reduction.
        let value: u64 = self.nat_literals.get(v)?.parse().ok()?;
        Some(format!("({value}u64 as {ty})"))
    }

    fn tail_call(&mut self, args: &[Arg], level: usize) -> Result<(), String> {
        let ind = indent(level);
        let params: Vec<&Param> = self.decl.params.iter().collect();
        if args.len() != params.len() {
            return Err("calls itself with the wrong number of arguments".to_owned());
        }
        // All new values are computed before any parameter is overwritten.
        let _ = writeln!(self.out, "{ind}{{");
        for (i, (p, a)) in params.iter().zip(args).enumerate() {
            if p.ty != Ty::Void {
                let _ = writeln!(self.out, "{ind}    let t_{i}: {} = {};", rust_ty(p.ty)?, self.arg(*a, p.ty)?);
            }
        }
        for (i, p) in params.iter().enumerate() {
            if p.ty != Ty::Void {
                let _ = writeln!(self.out, "{ind}    x_{} = t_{i};", p.var);
            }
        }
        let _ = writeln!(self.out, "{ind}    continue 'start;");
        let _ = writeln!(self.out, "{ind}}}");
        Ok(())
    }

    fn terminator(&mut self, term: &'a Terminator, level: usize) -> Result<(), String> {
        let ind = indent(level);
        match term {
            Terminator::Ret(arg) => {
                let _ = writeln!(self.out, "{ind}return {};", self.arg(*arg, self.decl.ret)?);
            }
            Terminator::Jmp(j, args) => {
                let Some((_, params)) = self.join_points.iter().rev().find(|(id, _)| id == j) else {
                    return Err(format!("jumps to join point {j} from outside its scope"));
                };
                if args.len() != params.len() {
                    return Err(format!("jumps to join point {j} with the wrong number of arguments"));
                }
                let rendered = params.iter().zip(args).map(|(p, a)| self.arg(*a, p.ty)).collect::<Result<Vec<_>, _>>()?;
                let _ = writeln!(self.out, "{ind}break 'j_{j} {};", tuple(&rendered));
            }
            Terminator::Unreachable => {
                let _ = writeln!(self.out, "{ind}rt::unreachable();");
            }
            Terminator::Case { var, ty, alts } => {
                if !ty.is_int() {
                    return Err(needs_objects("a `match` on a value that is not a plain enumeration"));
                }
                // As in C: without an explicit default, the last alternative is the default.
                let default = alts.iter().position(|(cidx, _)| cidx.is_none()).or(alts.len().checked_sub(1));
                let default = default.ok_or("has a `case` without alternatives")?;
                let _ = writeln!(self.out, "{ind}match x_{var} {{");
                for (i, (cidx, body)) in alts.iter().enumerate() {
                    if i == default {
                        continue;
                    }
                    let cidx = cidx.ok_or("has a `case` with two defaults")?;
                    let _ = writeln!(self.out, "{ind}    {cidx} => {{");
                    self.block(body, level + 2)?;
                    let _ = writeln!(self.out, "{ind}    }}");
                }
                let _ = writeln!(self.out, "{ind}    _ => {{");
                self.block(&alts[default].1, level + 2)?;
                let _ = writeln!(self.out, "{ind}    }}");
                let _ = writeln!(self.out, "{ind}}}");
            }
        }
        Ok(())
    }
}

/// How a Lean type appears in the signature of a Rust wrapper.
struct Surface {
    rust: &'static str,
    /// The IR type the compiler uses for it.
    ir: Ty,
    /// Converts a Rust value to its IR form; `{}` is the value.
    to_ir: &'static str,
    /// Converts an IR value to Rust; `{}` is the value.
    from_ir: &'static str,
}

fn surface(ty: &LeanTy) -> Option<Surface> {
    let LeanTy::Const(name, args) = ty else { return None };
    if !args.is_empty() {
        return None;
    }
    let same = |rust, ir| Surface { rust, ir, to_ir: "{}", from_ir: "{}" };
    Some(match name.as_str() {
        "UInt8" => same("u8", Ty::U8),
        "UInt16" => same("u16", Ty::U16),
        "UInt32" => same("u32", Ty::U32),
        "UInt64" => same("u64", Ty::U64),
        "USize" => same("usize", Ty::Usize),
        "Float" => same("f64", Ty::F64),
        "Float32" => same("f32", Ty::F32),
        "Int8" => Surface { rust: "i8", ir: Ty::U8, to_ir: "{} as u8", from_ir: "{} as i8" },
        "Int16" => Surface { rust: "i16", ir: Ty::U16, to_ir: "{} as u16", from_ir: "{} as i16" },
        "Int32" => Surface { rust: "i32", ir: Ty::U32, to_ir: "{} as u32", from_ir: "{} as i32" },
        "Int64" => Surface { rust: "i64", ir: Ty::U64, to_ir: "{} as u64", from_ir: "{} as i64" },
        "ISize" => Surface { rust: "isize", ir: Ty::Usize, to_ir: "{} as usize", from_ir: "{} as isize" },
        "Bool" => Surface { rust: "bool", ir: Ty::U8, to_ir: "{} as u8", from_ir: "{} != 0" },
        "Char" => Surface { rust: "char", ir: Ty::U32, to_ir: "{} as u32", from_ir: "rt::char_of_u32({})" },
        _ => return None,
    })
}

const SUPPORTED_TYPES: &str =
    "UInt8, UInt16, UInt32, UInt64, USize, Int8, Int16, Int32, Int64, ISize, Bool, Char, Float and Float32";

const KEYWORDS: &[&str] = &[
    "abstract", "as", "async", "await", "become", "box", "break", "const", "continue", "crate", "do", "dyn", "else",
    "enum", "extern", "false", "final", "fn", "for", "gen", "if", "impl", "in", "let", "loop", "macro", "match", "mod",
    "move", "mut", "override", "priv", "pub", "ref", "return", "self", "Self", "static", "struct", "super", "trait",
    "true", "try", "type", "typeof", "unsafe", "unsized", "use", "virtual", "where", "while", "yield",
];

fn is_plain_identifier(name: &str) -> bool {
    let mut chars = name.chars();
    let first_ok = chars.next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_');
    first_ok && name != "_" && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') && !KEYWORDS.contains(&name)
}

fn wrapper(module: &Module, export: &Export, module_name: &str) -> Result<String, String> {
    let decl = module.decl(&export.sym).ok_or("is exported but Lean did not report its code")?;
    if !is_plain_identifier(&export.export) {
        return Err(format!("is exported as `{}`, which is not a usable Rust function name", export.export));
    }
    if export.params.len() != decl.params.len() {
        return Err("does not take its arguments the way its type says; write every argument before the colon".to_owned());
    }
    let mut params = Vec::new();
    let mut args = Vec::new();
    let mut signature = String::new();
    for (i, (param, ir)) in export.params.iter().zip(&decl.params).enumerate() {
        let _ = write!(signature, " ({} : {})", param.name, param.pp);
        let surface = match &param.ty {
            LeanTy::Proof => {
                return Err(format!(
                    "takes a proof (`{} : {}`), which a Rust caller cannot supply; export a function that is total on its argument types",
                    param.name, param.pp
                ));
            }
            LeanTy::Sort => {
                return Err(format!("is polymorphic (`{} : {}`); export it at concrete types", param.name, param.pp));
            }
            ty => surface(ty).ok_or_else(|| {
                format!(
                    "takes `{} : {}`, a type that cannot cross into Rust yet (supported: {SUPPORTED_TYPES})",
                    param.name, param.pp
                )
            })?,
        };
        if surface.ir != ir.ty {
            return Err(format!(
                "has parameter `{}` of IR type `{}` where `{}` is `{}`",
                param.name,
                ir.ty.lean_name(),
                param.pp,
                surface.ir.lean_name()
            ));
        }
        let taken = |name: &str| params.iter().any(|p: &String| p.split(':').next() == Some(name));
        let name = if is_plain_identifier(&param.name) && !taken(&param.name) { param.name.clone() } else { format!("arg{i}") };
        params.push(format!("{name}: {}", surface.rust));
        args.push(surface.to_ir.replace("{}", &name));
    }
    let result = surface(&export.ret).ok_or_else(|| {
        format!("returns `{}`, a type that cannot cross into Rust yet (supported: {SUPPORTED_TYPES})", export.ret_pp)
    })?;
    if result.ir != decl.ret {
        return Err(format!("returns IR type `{}` where `{}` is `{}`", decl.ret.lean_name(), export.ret_pp, result.ir.lean_name()));
    }
    let mut out = String::new();
    for line in export.doc.trim().lines() {
        let _ = writeln!(out, "#[doc = {:?}]", format!(" {line}"));
    }
    if !export.doc.trim().is_empty() {
        out.push_str("#[doc = \"\"]\n");
    }
    let lean_signature = format!(" Lean: `{}{signature} : {}`", export.decl, export.ret_pp);
    let _ = writeln!(out, "#[doc = {lean_signature:?}]");
    let _ = writeln!(out, "pub fn {}({}) -> {} {{", export.export, params.join(", "), result.rust);
    let _ = writeln!(out, "    #[allow(unused_imports)]");
    let _ = writeln!(out, "    use {module_name}::rt;");
    let _ = writeln!(out, "    let result = {module_name}::{}({});", decl.sym, args.join(", "));
    let _ = writeln!(out, "    {}", result.from_ir.replace("{}", "result"));
    let _ = writeln!(out, "}}");
    Ok(out)
}

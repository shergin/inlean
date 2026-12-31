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
//! A snippet whose functions use only unboxed scalars, and in which no type that carries a proof
//! crosses the boundary, is translated to safe Rust. Otherwise
//! every function of the snippet is an `unsafe fn` over the runtime's objects, with the
//! reference counting Lean's compiler inserted, exactly as the C emitter would write it.

use crate::boundary::{self, is_plain_identifier, surface, Signature, SUPPORTED_TYPES};
use crate::ir::{Arg, Block, Decl, DeclKind, Export, ExportParam, Expr, JoinPoint, LeanTy, Module, Param, Stmt, Terminator, Ty, Var};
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
    // Safe Rust if the snippet allows it; the object runtime otherwise. A function that relies on
    // a proof is not safe to call with any number, even if a number is all it takes.
    if boundary::carries_proofs(module) {
        return emit_as(module, module_name, runtime, true);
    }
    emit_as(module, module_name, runtime, false).or_else(|_| emit_as(module, module_name, runtime, true))
}

fn emit_as(module: &Module, module_name: &str, runtime: &str, objects: bool) -> Result<String, Vec<Unsupported>> {
    // A type that cannot be given a Rust definition explains more than the signature that
    // mentions it would.
    let definitions = boundary::definitions(module, runtime, module_name).map_err(|message| {
        let (decl, range) = module.exports.first().map(|e| (e.decl.clone(), e.range)).unwrap_or_default();
        vec![Unsupported { decl, message: format!("cannot be exported: {message}"), range }]
    })?;
    let mut translated: HashMap<&str, Result<String, String>> = HashMap::new();
    let mut errors = Vec::new();
    // The functions that stand between the snippet's code and the Rust functions the crate
    // trusts. They sit beside the snippet's module, where the names of the boundary resolve.
    let mut shims = String::new();
    for decl in &module.decls {
        let trusted = module.trusted_path(&decl.name);
        let binding = match (&decl.kind, module.operation(&decl.name)) {
            // An operation of a collection runs inlean's own function, whatever the crate lists.
            (DeclKind::Extern(_), Some(model)) => Some(match library_function(model) {
                Some(_) if accumulates(model) && !module.generic(&decl.name) => Err(format!(
                    "is `{model}` of inlean's library with the type it accumulates fixed; the Rust function is \
                     generic in that type, so the declaration takes it as a parameter (`{{β : Type}}`), as the one \
                     that `instantiate` writes does"
                )),
                Some(function) => Ok((format!("{runtime}::collections::{function}"), Trust::Library)),
                None => Err(format!("is `{model}` of inlean's library, which this version of inlean has no Rust function for")),
            }),
            (DeclKind::Extern(_), None) => trusted.map(|path| Ok((path.to_owned(), Trust::Crate))),
            (DeclKind::Fn(body), _) => {
                let function = FnEmitter::new(module, decl, objects, module_name).function(body);
                // Listing it promises that Rust code runs. Here Lean's own code would.
                let listed = "is listed under `[package.metadata.inlean.trusted]` in Cargo.toml, but it is not \
                              `@[extern]` in this block, so no Rust function would run for it";
                translated.insert(&decl.sym, if trusted.is_some() { Err(listed.to_owned()) } else { function });
                None
            }
        };
        let Some(binding) = binding else { continue };
        match binding.and_then(|(path, trust)| shim(module, decl, &path, trust, module_name, runtime)) {
            Ok(code) => {
                shims.push_str(&code);
                translated.insert(&decl.sym, Ok(String::new()));
            }
            Err(message) => {
                translated.insert(&decl.sym, Err(message));
            }
        }
    }
    let mut wrappers = String::new();
    for export in &module.exports {
        // A signature that cannot cross into Rust is the clearer thing to report.
        let checked = wrapper(module, export, module_name, runtime, objects).and_then(|code| {
            match boundary::inspection_problem(&export.decl, module) {
                Some(problem) => Err(problem),
                None => Ok(code),
            }
        });
        let result = checked.and_then(|code| {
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
    if let Some(problem) = boundary::inspection_elsewhere(module) {
        let (decl, range) = module.exports.first().map(|e| (e.decl.clone(), e.range)).unwrap_or_default();
        errors.push(Unsupported { decl, message: format!("needs code at the boundary that {problem}"), range });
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
            "#[allow(dead_code, non_snake_case, non_upper_case_globals, unreachable_code, unsafe_op_in_unsafe_fn, \
             unused_assignments, unused_imports, unused_labels, unused_mut, unused_parens, unused_unsafe, unused_variables, \
             clippy::all)]\n",
        );
        let _ = writeln!(out, "mod {module_name} {{");
        let _ = writeln!(out, "    pub use {runtime} as rt;");
        out.push_str(&functions);
        out.push_str("}\n");
    }
    out.push_str(&definitions);
    out.push_str(&shims);
    out.push_str(&wrappers);
    Ok(out)
}

/// Whose word it is that a Rust function computes what a Lean declaration says.
#[derive(Clone, Copy, PartialEq)]
enum Trust {
    /// The crate's, which lists the function in its `Cargo.toml`.
    Crate,
    /// inlean's: the declaration is an operation of a collection of its library.
    Library,
}

/// Whether the Rust function for the operation with this model is generic in a type: a fold
/// is, in what it accumulates. The function gives its step such a value by value, which the
/// function between Lean's code and it does only for a type the declaration is generic in, so
/// a declaration bound to a fold has to be generic in that type too.
fn accumulates(model: &str) -> bool {
    model.ends_with(".foldl") || model.ends_with(".fold")
}

/// The function of the runtime's `collections` module that runs for an operation of inlean's
/// library, by the name of the operation's model. This list and the library's own are the two
/// halves of what inlean trusts about its collections, and each entry has a test against Lean.
fn library_function(model: &str) -> Option<&'static str> {
    Some(match model.strip_prefix("Inlean.")? {
        "Vec.Model.empty" => "vec::empty",
        "Vec.Model.push" => "vec::push",
        "Vec.Model.pop" => "vec::pop",
        "Vec.Model.back?" => "vec::back",
        "Vec.Model.size" => "vec::size",
        "Vec.Model.get?" => "vec::get",
        "Vec.Model.get" => "vec::index",
        "Vec.Model.getD" => "vec::get_or",
        "Vec.Model.set" => "vec::set",
        "Vec.Model.truncate" => "vec::truncate",
        "Vec.Model.append" => "vec::append",
        "Vec.Model.reverse" => "vec::reverse",
        "Vec.Model.toArray" => "vec::to_array",
        "Vec.Model.ofArray" => "vec::of_array",
        "Vec.Model.foldl" => "vec::foldl",
        "Vec.Model.any" => "vec::any",
        "Vec.Model.all" => "vec::all",
        "Vec.Model.filter" => "vec::filter",
        "Vec.Model.map" => "vec::map",
        "Vec.Model.find?" => "vec::find",
        "VecDeque.Model.empty" => "vec_deque::empty",
        "VecDeque.Model.pushBack" => "vec_deque::push_back",
        "VecDeque.Model.pushFront" => "vec_deque::push_front",
        "VecDeque.Model.popBack" => "vec_deque::pop_back",
        "VecDeque.Model.popFront" => "vec_deque::pop_front",
        "VecDeque.Model.front?" => "vec_deque::front",
        "VecDeque.Model.back?" => "vec_deque::back",
        "VecDeque.Model.size" => "vec_deque::size",
        "VecDeque.Model.get?" => "vec_deque::get",
        "VecDeque.Model.getD" => "vec_deque::get_or",
        "VecDeque.Model.toArray" => "vec_deque::to_array",
        "VecDeque.Model.ofArray" => "vec_deque::of_array",
        "VecDeque.Model.foldl" => "vec_deque::foldl",
        "VecDeque.Model.any" => "vec_deque::any",
        "VecDeque.Model.all" => "vec_deque::all",
        "VecDeque.Model.filter" => "vec_deque::filter",
        "VecDeque.Model.map" => "vec_deque::map",
        "VecDeque.Model.find?" => "vec_deque::find",
        "HashMap.Model.empty" => "hash_map::empty",
        "HashMap.Model.insert" => "hash_map::insert",
        "HashMap.Model.erase" => "hash_map::erase",
        "HashMap.Model.get?" => "hash_map::get",
        "HashMap.Model.getD" => "hash_map::get_or",
        "HashMap.Model.contains" => "hash_map::contains",
        "HashMap.Model.size" => "hash_map::size",
        "HashMap.Model.toArray" => "hash_map::to_array",
        "HashMap.Model.keys" => "hash_map::keys",
        "HashMap.Model.values" => "hash_map::values",
        "HashMap.Model.fold" => "hash_map::fold",
        "HashMap.Model.any" => "hash_map::any",
        "HashMap.Model.all" => "hash_map::all",
        "HashMap.Model.filter" => "hash_map::filter",
        "HashSet.Model.empty" => "hash_set::empty",
        "HashSet.Model.insert" => "hash_set::insert",
        "HashSet.Model.erase" => "hash_set::erase",
        "HashSet.Model.contains" => "hash_set::contains",
        "HashSet.Model.size" => "hash_set::size",
        "HashSet.Model.toArray" => "hash_set::to_array",
        "HashSet.Model.fold" => "hash_set::fold",
        "HashSet.Model.any" => "hash_set::any",
        "HashSet.Model.all" => "hash_set::all",
        "HashSet.Model.filter" => "hash_set::filter",
        _ => return None,
    })
}

/// The name of the function that stands between the snippet's code and the Rust function
/// behind `decl`. It carries the name of the snippet's module, which is unique to the block.
fn shim_name(module_name: &str, decl: &Decl) -> String {
    format!("{module_name}_{}", decl.sym)
}

/// The function the snippet's code calls where Lean calls `decl`, a declaration the crate
/// binds to the Rust function at `path`. It turns Lean's arguments into Rust values, calls
/// the function, and turns the result into a Lean value.
///
/// This is an export read in the other direction, with the same codecs. An argument Lean
/// gives up arrives as the Rust value. One it only lends, written `@&` in Lean, arrives as a
/// reference, and where the Lean object holds the Rust value that reference points into it.
fn shim(module: &Module, decl: &Decl, path: &str, trust: Trust, module_name: &str, runtime: &str) -> Result<String, String> {
    let bound = module.bound.iter().find(|b| b.sym == decl.sym).ok_or("is bound to a Rust function, but Lean did not report its signature")?;
    // An operation of the library has types of its own, such as the `Nat` of a size, which the
    // runtime's function takes and returns as inlean's Rust types. Only the elements are of the
    // Rust types the crate chose. A function of the crate has the crate's types throughout.
    let stated = bound.stated.as_ref().filter(|(params, _)| trust == Trust::Library && params.len() == bound.params.len());
    let stated_param = |i: usize| stated.map(|(params, _)| &params[i]);
    if bound.params.len() != decl.params.len() {
        return Err("does not take its arguments the way its type says; write every argument before the colon".to_owned());
    }
    let repr = |ty: Ty| match ty.scalar() {
        Some(scalar) => scalar.to_owned(),
        None => format!("{runtime}::Obj"),
    };
    let mut params = Vec::new();
    // The body. First what is made before the call: the Rust values of the arguments Lean gives
    // up, and the Lean values of the ones it lends, which keep their references.
    let mut body = Vec::new();
    let mut lent = Vec::new();
    // The arguments Lean gives up, each with its codec and its place in `body`.
    let mut given_up = Vec::new();
    let mut args = Vec::new();
    // Where Lean proved something of what it passes, the function is `unsafe` whatever it takes:
    // the claim that Lean passed the arguments is the caller's.
    let proofs = boundary::carries_proofs(module);
    let mut objects = proofs;
    // The Rust types of the values that the Rust function gives to a Lean function it takes.
    let mut given = Vec::new();
    for (i, (param, ir)) in bound.params.iter().zip(&decl.params).enumerate() {
        if matches!(ir.ty, Ty::Erased | Ty::Void) {
            // A proof, or a type the declaration is generic in: Lean passes nothing for it,
            // and the Rust function has no such parameter. It is generic in the type too.
            continue;
        }
        if let LeanTy::Fun(shape) = &param.ty {
            let Some((takes, gives)) = shape else {
                return Err(format!(
                    "takes `{} : {}`, a function whose type depends on its argument, which has no Rust type",
                    param.name, param.pp
                ));
            };
            let closure = callback(module, param, takes, gives, stated_param(i), i, module_name, runtime)?;
            // What the Lean function is given goes into Lean, and what it makes of it can be
            // part of a closed term, whose value Lean keeps for every thread, as much as what
            // the Rust function returns can. So the Rust values it holds must be `Sync` too.
            for ty in takes {
                boundary::held_types(ty, runtime, module, module_name, &mut Vec::new(), &mut given);
            }
            objects = true;
            params.push(format!("x_{i}: {}", repr(ir.ty)));
            // A function Lean lends stays Lean's. One it gives up is released after the call.
            let function = format!("{runtime}::Function::from_raw(x_{i})");
            body.push(match ir.borrow {
                true => format!("let f{i} = ::core::mem::ManuallyDrop::new({function});"),
                false => format!("let f{i} = {function};"),
            });
            args.push(closure);
            continue;
        }
        if let Some(problem) = boundary::held_problem(&param.ty, module, Signature::Bound) {
            return Err(format!("takes `{} : {}`, but {problem}", param.name, param.pp));
        }
        let surface = boundary::surface_as(&param.ty, stated_param(i), runtime, module, module_name, Signature::Bound).ok_or_else(|| {
            format!(
                "takes `{} : {}`, a type that cannot cross into Rust yet (supported: {SUPPORTED_TYPES})",
                param.name, param.pp
            )
        })?;
        if surface.ir != ir.ty {
            return Err(format!(
                "has parameter `{}` of IR type `{}` where `{}` is `{}`",
                param.name,
                ir.ty.lean_name(),
                param.pp,
                surface.ir.lean_name()
            ));
        }
        let codec = &surface.codec;
        params.push(format!("x_{i}: {}", repr(ir.ty)));
        if ir.ty.scalar().is_some() {
            let from = if proofs { "from_raw" } else { "from_scalar" };
            args.push(format!("<{codec} as {runtime}::Codec>::from_lean({runtime}::Value::<{codec}>::{from}(x_{i}))"));
        } else if ir.borrow {
            objects = true;
            body.push(format!("let l{i} = ::core::mem::ManuallyDrop::new({runtime}::Value::<{codec}>::from_raw(x_{i}));"));
            lent.push((i, codec.clone()));
            args.push(format!("a{i}"));
        } else {
            objects = true;
            given_up.push((i, codec.clone(), body.len()));
            body.push(format!("let a{i} = <{codec} as {runtime}::Codec>::from_lean({runtime}::Value::<{codec}>::from_raw(x_{i}));"));
            args.push(format!("a{i}"));
        }
    }
    if let Some(problem) = boundary::held_problem(&bound.ret, module, Signature::Bound) {
        return Err(format!("returns `{}`, but {problem}", bound.ret_pp));
    }
    // What the function returns becomes a Lean value in the middle of a computation, and Lean's
    // code takes it for the one value that the declaration is at these arguments.
    if let Some(what) = boundary::rebuilt(&bound.ret, module) {
        return Err(format!(
            "returns `{}`, but a Rust function cannot return into Lean a value that is or holds {what}; return the \
             entries as an array, in an order its model states, such as sorted by key, and build it from them in Lean",
            bound.ret_pp
        ));
    }
    let stated_ret = stated.map(|(_, ret)| ret);
    let result = boundary::surface_as(&bound.ret, stated_ret, runtime, module, module_name, Signature::Bound).ok_or_else(|| {
        format!("returns `{}`, a type that cannot cross into Rust yet (supported: {SUPPORTED_TYPES})", bound.ret_pp)
    })?;
    if result.ir != decl.ret {
        return Err(format!("returns IR type `{}` where `{}` is `{}`", decl.ret.lean_name(), bound.ret_pp, result.ir.lean_name()));
    }
    objects |= decl.ret.scalar().is_none();
    let codec = &result.codec;
    let mut call = format!("{path}({})", args.join(", "));
    for (i, codec) in lent.iter().rev() {
        call = format!("<{codec} as {runtime}::Codec>::lend(&l{i}, |a{i}| {call})");
    }
    // A function that takes a value Lean holds as it is and returns one of the same type, as
    // `Vec.set` does, usually returns the value it took, changed. The value then stays in its
    // object, where taking it out would free the object for the result to need a new one.
    let kept = codec.starts_with(&format!("{runtime}::codec::Opaque<"));
    if let Some((i, _, at)) = given_up.iter().find(|(_, taken, _)| kept && taken == codec) {
        body[*at] = format!("let v{i} = {runtime}::Value::<{codec}>::from_raw(x_{i});");
        body.push(format!("<{codec}>::update(v{i}, |a{i}| {call}).into_raw()"));
    } else {
        body.push(format!("let result = {call};"));
        body.push(format!("<{codec} as {runtime}::Codec>::into_lean(result).into_raw()"));
    }
    // Lean keeps the value of a closed term for every thread. A value the function returns
    // can be part of one, so the Rust values it holds must be `Sync`.
    let mut held = Vec::new();
    boundary::held_types(&bound.ret, runtime, module, module_name, &mut Vec::new(), &mut held);
    let mut out = String::new();
    let whose = match trust {
        Trust::Crate => "trusted, not checked",
        Trust::Library => "an operation of inlean's library",
    };
    let _ = writeln!(out, "#[doc = {:?}]", format!(" `{}`, which runs `{path}`: {whose}.", decl.name));
    let _ = writeln!(out, "#[doc(hidden)]");
    // The code that calls it is in another module, which rustc may compile apart from this one.
    let _ = writeln!(out, "#[inline]");
    let _ = writeln!(out, "#[allow(dead_code, non_snake_case, unused_parens, unused_unsafe, unused_variables, clippy::all)]");
    let qualifier = if objects { "unsafe " } else { "" };
    // A declaration that is generic in a type has a lifetime for the values of that type.
    let lifetime = if bound.params.iter().any(|p| matches!(p.ty, LeanTy::Sort)) { "<'a>" } else { "" };
    let name = shim_name(module_name, decl);
    let _ = writeln!(out, "{qualifier}fn {name}{lifetime}({}) -> {} {{", params.join(", "), repr(decl.ret));
    for path in &held {
        let _ = writeln!(out, "    {runtime}::codec::returned_by_a_trusted_function::<{path}>();");
    }
    for path in &given {
        let _ = writeln!(out, "    {runtime}::codec::given_to_a_lean_function::<{path}>();");
    }
    // Lean's code takes a declaration without parameters for a constant: it reads the value
    // wherever the declaration is named, and never counts a reference to it. So an object is
    // made once and kept, as for a constant of the snippet's own.
    let constant = decl.params.is_empty() && decl.ret.scalar().is_none();
    if constant {
        let _ = writeln!(out, "    static VALUE: {runtime}::Constant = {runtime}::Constant::new();");
        let _ = writeln!(out, "    unsafe fn init() -> {runtime}::Obj {{");
    }
    // What Lean passes is a value of the parameter's type; the claim is Lean's compiler's.
    let (open, close) = if objects { ("    unsafe {\n", "    }\n") } else { ("", "") };
    out.push_str(open);
    for statement in &body {
        let _ = writeln!(out, "        {statement}");
    }
    out.push_str(close);
    if constant {
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out, "    unsafe {{ VALUE.get(init) }}");
    }
    let _ = writeln!(out, "}}");
    Ok(out)
}

/// The Rust closure through which a Rust function calls the Lean function it was given as the
/// parameter `param`, number `index`, of a declaration bound to it.
///
/// Lean's closures take and return objects. So each call converts the Rust arguments to Lean
/// values of their own, as objects, and the object that comes back to the Rust value. An
/// argument arrives by reference: Lean gets a copy, because what the function returns goes
/// back into Lean as it is, and could carry a value that was only lent. A value of a type the
/// declaration is generic in is the Lean value already, and is passed on.
///
/// The closure borrows the function from the frame it is made in and holds a Lean object, so
/// the Rust function can neither keep it past the call nor send it to another thread.
fn callback(
    module: &Module,
    param: &ExportParam,
    takes: &[LeanTy],
    gives: &LeanTy,
    stated: Option<&LeanTy>,
    index: usize,
    module_name: &str,
    runtime: &str,
) -> Result<String, String> {
    let problem = |what: &str, reason: String| format!("takes `{} : {}`, a function {what} {reason}", param.name, param.pp);
    let cannot_cross = || format!("a type that cannot cross into Rust yet (supported: {SUPPORTED_TYPES})");
    // For a function that an operation of the library takes: its type as the library states it,
    // which says what in it is the operation's own, such as the `Bool` a test returns.
    let (stated_takes, stated_gives) = match stated {
        Some(LeanTy::Fun(Some((params, ret)))) if params.len() == takes.len() => (Some(params), Some(&**ret)),
        _ => (None, None),
    };
    let mut parameters = Vec::new();
    let mut arguments = Vec::new();
    for (j, ty) in takes.iter().enumerate() {
        if let Some(reason) = boundary::held_problem(ty, module, Signature::Bound) {
            return Err(problem("whose argument cannot cross:", reason));
        }
        // As for what a function bound to Rust returns: it becomes a Lean value on the way.
        if let Some(what) = boundary::rebuilt(ty, module) {
            let reason = format!("Rust cannot give a Lean function a value that is or holds {what}");
            return Err(problem("whose argument cannot cross:", reason));
        }
        let stated = stated_takes.map(|params| &params[j]);
        let surface = boundary::surface_as(ty, stated, runtime, module, module_name, Signature::Bound)
            .ok_or_else(|| problem("over", cannot_cross()))?;
        let codec = &surface.codec;
        match ty {
            LeanTy::Param(_) => {
                parameters.push(format!("p{j}: {}", surface.owned));
                arguments.push(format!("p{j}.into_raw()"));
            }
            _ => {
                parameters.push(format!("p{j}: &{}", surface.owned));
                arguments.push(format!("<{codec} as {runtime}::Codec>::to_lean(p{j}).into_object()"));
            }
        }
    }
    if let Some(reason) = boundary::held_problem(gives, module, Signature::Bound) {
        return Err(problem("whose result cannot cross:", reason));
    }
    let result = boundary::surface_as(gives, stated_gives, runtime, module, module_name, Signature::Bound)
        .ok_or_else(|| problem("that returns", cannot_cross()))?;
    let codec = &result.codec;
    Ok(format!(
        "|{}| -> {} {{ <{codec} as {runtime}::Codec>::from_lean({runtime}::Value::<{codec}>::take(f{index}.call(&[{}]))) }}",
        parameters.join(", "),
        result.owned,
        arguments.join(", ")
    ))
}

/// The declarations bound to Rust functions that code reachable from `root` calls, each with
/// the path of its function, by name.
fn trusted_reached<'a>(module: &'a Module, root: &'a str) -> Vec<(&'a str, &'a str)> {
    let mut found = Vec::new();
    let mut seen: Vec<&str> = Vec::new();
    let mut todo = vec![root];
    while let Some(sym) = todo.pop() {
        if seen.contains(&sym) {
            continue;
        }
        seen.push(sym);
        let Some(decl) = module.decl(sym) else { continue };
        match &decl.kind {
            DeclKind::Fn(body) => callees(body, &mut todo),
            // An operation of the library runs inlean's function, whatever the crate lists.
            DeclKind::Extern(_) if module.operation(&decl.name).is_some() => {}
            DeclKind::Extern(_) => found.extend(module.trusted_path(&decl.name).map(|path| (decl.name.as_str(), path))),
        }
    }
    found.sort();
    found
}

fn needs_objects(what: &str) -> String {
    format!("uses {what}, which needs Lean's heap objects; only code over fixed-width integers, `Bool`, `Char` and floats is translated so far")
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

/// How often a function uses a variable, by what the use needs of it.
#[derive(Default, Clone, Copy)]
struct Uses {
    /// As the index of an `arr[i]!`, which only needs its number.
    index: u32,
    /// As the default of an `arr[i]!`, which the runtime does not read.
    default: u32,
    /// To give up a reference to it.
    dec: u32,
    /// Anything else, which needs the value itself.
    other: u32,
}

/// The parts of an `arr[i]!`: the default, the array and the index.
struct ArrayRead<'a> {
    /// Whether the element is only borrowed from the array.
    borrowed: bool,
    parts: [&'a Arg; 3],
}

struct FnEmitter<'a> {
    module: &'a Module,
    decl: &'a Decl,
    /// Whether values may be heap objects. Without it the output is safe Rust.
    objects: bool,
    out: String,
    /// In safe Rust only: `Nat` literals small enough to live in a tagged pointer, by
    /// variable. They are not emitted; a call that only converts one to a machine integer is
    /// folded instead.
    nat_literals: HashMap<Var, String>,
    /// With objects only: how the function uses each variable.
    uses: HashMap<Var, Uses>,
    /// With objects only: `Nat`s made of a machine integer that only serve as the index of an
    /// `arr[i]!`, with the variable of the integer. They are not emitted; the array is read at
    /// the integer.
    indexes: HashMap<Var, Var>,
    /// Join points that a `jmp` at the current position may target, with their parameters.
    join_points: Vec<(JoinPoint, &'a [Param])>,
    /// The name of the snippet's module, which the functions beside it are named after.
    module_name: &'a str,
}

/// The suffix of the runtime's accessors for a scalar field of this type.
fn field_kind(ty: Ty) -> Option<&'static str> {
    Some(match ty {
        Ty::U8 => "uint8",
        Ty::U16 => "uint16",
        Ty::U32 => "uint32",
        Ty::U64 => "uint64",
        Ty::F64 => "float",
        Ty::F32 => "float32",
        _ => return None,
    })
}

impl<'a> FnEmitter<'a> {
    fn new(module: &'a Module, decl: &'a Decl, objects: bool, module_name: &'a str) -> Self {
        FnEmitter {
            module,
            decl,
            objects,
            out: String::new(),
            nat_literals: HashMap::new(),
            uses: HashMap::new(),
            indexes: HashMap::new(),
            join_points: Vec::new(),
            module_name,
        }
    }

    /// Whether `callee` is a declaration that a Rust function runs for: one the crate binds
    /// to a function of its own, or an operation of a collection of inlean's library.
    fn is_bound(&self, callee: &Decl) -> bool {
        let listed = self.module.trusted_path(&callee.name).is_some() || self.module.operation(&callee.name).is_some();
        matches!(callee.kind, DeclKind::Extern(_)) && listed
    }

    /// The Rust type of a variable of IR type `ty`.
    fn ty(&self, ty: Ty) -> Result<&'static str, String> {
        match ty {
            _ if ty.scalar().is_some() => Ok(ty.scalar().unwrap_or_default()),
            Ty::Struct | Ty::Union => Err("uses an unboxed structure, which is not translated".to_owned()),
            // In C a proof or a type is passed as a dummy object, which keeps every function
            // callable through a closure. Safe Rust has no closures to serve and uses `()`.
            Ty::Erased if !self.objects => Ok("()"),
            _ if self.objects => Ok("rt::Obj"),
            _ => Err(needs_objects(&format!("a value of IR type `{}`", ty.lean_name()))),
        }
    }

    fn is_object(ty: Ty) -> bool {
        ty.scalar().is_none()
    }

    /// The parts of the call of `callee` with `args` if it is an `arr[i]!`.
    fn array_read<'b>(&self, callee: &Decl, args: &'b [Arg]) -> Option<ArrayRead<'b>> {
        let borrowed = match &callee.kind {
            DeclKind::Extern(Some(symbol)) if symbol == "lean_array_get_borrowed" => true,
            DeclKind::Extern(Some(symbol)) if symbol == "lean_array_get" => false,
            _ => return None,
        };
        if self.is_bound(callee) || callee.params.len() != args.len() {
            return None;
        }
        // Without the type of the elements, which is not passed.
        let passed = callee.params.iter().zip(args).filter(|(p, _)| !matches!(p.ty, Ty::Erased | Ty::Void)).map(|(_, a)| a);
        let parts = passed.collect::<Vec<_>>().try_into().ok()?;
        Some(ArrayRead { borrowed, parts })
    }

    /// Adds up in `self.uses` how `block` uses each variable.
    fn count_uses(&mut self, block: &Block) {
        for stmt in &block.stmts {
            match stmt {
                Stmt::Let(_, _, Expr::Fap(sym, args)) => {
                    let read = self.module.decl(sym).and_then(|callee| self.array_read(callee, args));
                    if let Some(ArrayRead { parts: [default, array, index], .. }) = read {
                        self.use_arg(default, |uses| &mut uses.default);
                        self.use_arg(array, |uses| &mut uses.other);
                        self.use_arg(index, |uses| &mut uses.index);
                    } else {
                        args.iter().for_each(|arg| self.use_arg(arg, |uses| &mut uses.other));
                    }
                }
                Stmt::Let(_, _, expr) => match expr {
                    Expr::Ctor(_, args) | Expr::Pap(_, args) | Expr::Fap(_, args) => {
                        args.iter().for_each(|arg| self.use_arg(arg, |uses| &mut uses.other));
                    }
                    Expr::Reuse(x, _, _, args) | Expr::Ap(x, args) => {
                        self.use_arg(&Arg::Var(*x), |uses| &mut uses.other);
                        args.iter().for_each(|arg| self.use_arg(arg, |uses| &mut uses.other));
                    }
                    Expr::Reset(_, x)
                    | Expr::Proj(_, x)
                    | Expr::UProj(_, x)
                    | Expr::SProj(_, _, x)
                    | Expr::Box(_, x)
                    | Expr::Unbox(x)
                    | Expr::IsShared(x) => self.use_arg(&Arg::Var(*x), |uses| &mut uses.other),
                    Expr::Num(_) | Expr::Str(_) => {}
                },
                Stmt::JoinPoint(_, _, body) => self.count_uses(body),
                Stmt::Set(x, _, value) => {
                    self.use_arg(&Arg::Var(*x), |uses| &mut uses.other);
                    self.use_arg(value, |uses| &mut uses.other);
                }
                Stmt::USet(x, _, value) | Stmt::SSet(x, _, _, value, _) => {
                    self.use_arg(&Arg::Var(*x), |uses| &mut uses.other);
                    self.use_arg(&Arg::Var(*value), |uses| &mut uses.other);
                }
                Stmt::SetTag(x, _) | Stmt::Inc { var: x, .. } | Stmt::Del(x) => {
                    self.use_arg(&Arg::Var(*x), |uses| &mut uses.other);
                }
                Stmt::Dec { var, .. } => self.use_arg(&Arg::Var(*var), |uses| &mut uses.dec),
            }
        }
        match &block.term {
            Terminator::Case { var, alts, .. } => {
                self.use_arg(&Arg::Var(*var), |uses| &mut uses.other);
                alts.iter().for_each(|(_, body)| self.count_uses(body));
            }
            Terminator::Ret(arg) => self.use_arg(arg, |uses| &mut uses.other),
            Terminator::Jmp(_, args) => args.iter().for_each(|arg| self.use_arg(arg, |uses| &mut uses.other)),
            Terminator::Unreachable => {}
        }
    }

    fn use_arg(&mut self, arg: &Arg, kind: fn(&mut Uses) -> &mut u32) {
        if let Arg::Var(x) = arg {
            *kind(self.uses.entry(*x).or_default()) += 1;
        }
    }

    /// Whether `x`, the result of the call of `callee` with `args`, is not needed: every use of
    /// it is in an `arr[i]!` that does without. That is the `Nat` of a machine integer that is
    /// only an index, and a constant that is only a default.
    fn does_without(&mut self, x: Var, callee: &Decl, args: &[Arg]) -> bool {
        let Some(uses) = self.uses.get(&x).copied().filter(|uses| uses.other == 0) else { return false };
        match (&callee.kind, args) {
            (DeclKind::Extern(Some(symbol)), [Arg::Var(integer)])
                if uses.index > 0
                    && uses.default == 0
                    && !self.is_bound(callee)
                    && matches!(
                        symbol.as_str(),
                        "lean_uint8_to_nat" | "lean_uint16_to_nat" | "lean_uint32_to_nat" | "lean_uint64_to_nat" | "lean_usize_to_nat"
                    ) =>
            {
                self.indexes.insert(x, *integer);
                true
            }
            (DeclKind::Fn(_), []) => uses.default > 0 && uses.index == 0 && uses.dec == 0,
            _ => false,
        }
    }

    fn function(mut self, body: &'a Block) -> Result<String, String> {
        if self.objects {
            self.count_uses(body);
        }
        let looped = has_self_tail_call(body, &self.decl.sym);
        let mut params = Vec::new();
        for p in self.decl.params.iter().filter(|p| p.ty != Ty::Void) {
            params.push(format!("{}x_{}: {}", if looped { "mut " } else { "" }, p.var, self.ty(p.ty)?));
        }
        let ret = self.ty(self.decl.ret)?;
        let qualifier = if self.objects { "unsafe " } else { "" };
        let _ = writeln!(self.out, "    pub {qualifier}fn {}({}) -> {ret} {{", self.decl.sym, params.join(", "));
        // An object constant is computed once and then shared, as Lean's own code does.
        let constant = self.objects && params.is_empty() && Self::is_object(self.decl.ret);
        let level = if constant {
            let _ = writeln!(self.out, "        static VALUE: rt::Constant = rt::Constant::new();");
            let _ = writeln!(self.out, "        unsafe fn init() -> rt::Obj {{");
            3
        } else {
            2
        };
        if looped {
            let _ = writeln!(self.out, "{}'start: loop {{", indent(level));
            self.block(body, level + 1)?;
            let _ = writeln!(self.out, "{}}}", indent(level));
        } else {
            self.block(body, level)?;
        }
        if constant {
            let _ = writeln!(self.out, "        }}");
            let _ = writeln!(self.out, "        VALUE.get(init)");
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
                    let types = params.iter().map(|p| self.ty(p.ty).map(str::to_owned)).collect::<Result<Vec<_>, _>>()?;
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
                _ if !self.objects => {
                    return Err(needs_objects(match stmt {
                        Stmt::Inc { .. } | Stmt::Dec { .. } | Stmt::Del(..) => "a reference count",
                        _ => "an in-place update of a structure",
                    }));
                }
                Stmt::Set(x, i, value) => {
                    let _ = writeln!(self.out, "{ind}rt::ctor_set(x_{x}, {i}, {});", self.arg(*value, Ty::TObj)?);
                }
                Stmt::SetTag(x, tag) => {
                    let _ = writeln!(self.out, "{ind}rt::ctor_set_tag(x_{x}, {tag});");
                }
                Stmt::USet(x, slot, value) => {
                    let _ = writeln!(self.out, "{ind}rt::ctor_set_usize(x_{x}, {slot}, x_{value});");
                }
                Stmt::SSet(x, slots, offset, value, ty) => {
                    let kind = field_kind(*ty).ok_or("stores a scalar field of an unexpected type")?;
                    let _ = writeln!(self.out, "{ind}rt::ctor_set_{kind}(x_{x}, {slots}, {offset}, x_{value});");
                }
                // The `Nat` was not made.
                Stmt::Dec { var, .. } if self.indexes.contains_key(var) => {}
                // A persistent object is not counted.
                Stmt::Inc { persistent: true, .. } | Stmt::Dec { persistent: true, .. } => {}
                Stmt::Inc { var, n, check, .. } => {
                    let name = if *check { "inc" } else { "inc_ref" };
                    let _ = match n {
                        1 => writeln!(self.out, "{ind}rt::{name}(x_{var});"),
                        _ => writeln!(self.out, "{ind}rt::{name}_n(x_{var}, {n});"),
                    };
                }
                Stmt::Dec { var, check, .. } => {
                    let name = if *check { "dec" } else { "dec_ref" };
                    let _ = writeln!(self.out, "{ind}rt::{name}(x_{var});");
                }
                Stmt::Del(x) => {
                    let _ = writeln!(self.out, "{ind}rt::free_object(x_{x});");
                }
            }
        }
        self.terminator(term, level)
    }

    fn let_(&mut self, x: Var, ty: Ty, expr: &Expr, level: usize) -> Result<(), String> {
        let ind = indent(level);
        let value = match expr {
            Expr::Num(digits) if ty.is_int() => digits.clone(),
            Expr::Num(digits) if !self.objects && ty == Ty::Tagged => {
                self.nat_literals.insert(x, digits.clone());
                return Ok(());
            }
            Expr::Fap(callee, args) => {
                let callee = self.module.decl(callee).ok_or_else(|| format!("refers to `{callee}`, which Lean did not report"))?;
                if self.objects && self.does_without(x, callee, args) {
                    return Ok(());
                }
                self.call(callee, args)?
            }
            other if !self.objects => return Err(needs_objects(describe(other))),
            // As in C: a literal below 2^32 is built from a machine integer, a larger one from its digits.
            Expr::Num(digits) => match digits.parse::<u32>() {
                Ok(small) => format!("rt::nat::unsigned_to_nat({small})"),
                Err(_) => format!("rt::nat::cstr_to_nat({digits:?})"),
            },
            Expr::Str(text) => format!("rt::string::mk_string({text:?})"),
            Expr::Ctor(ctor, args) if ctor.size == 0 && ctor.usize == 0 && ctor.ssize == 0 && args.is_empty() => {
                format!("rt::box_({})", ctor.cidx)
            }
            Expr::Ctor(ctor, args) => {
                let _ = writeln!(
                    self.out,
                    "{ind}let x_{x}: rt::Obj = rt::alloc_ctor({}, {}, {}, {});",
                    ctor.cidx, ctor.size, ctor.usize, ctor.ssize
                );
                return self.set_fields(x, args, level);
            }
            Expr::Reset(fields, y) => format!("rt::reset(x_{y}, {fields})"),
            Expr::Reuse(y, ctor, update_tag, args) => {
                let _ = writeln!(
                    self.out,
                    "{ind}let x_{x}: rt::Obj = rt::reuse(x_{y}, {}, {}, {}, {}, {update_tag});",
                    ctor.cidx, ctor.size, ctor.usize, ctor.ssize
                );
                return self.set_fields(x, args, level);
            }
            Expr::Proj(i, y) => format!("rt::ctor_get(x_{y}, {i})"),
            Expr::UProj(slot, y) => format!("rt::ctor_get_usize(x_{y}, {slot})"),
            Expr::SProj(slots, offset, y) => {
                let kind = field_kind(ty).ok_or("reads a scalar field of an unexpected type")?;
                format!("rt::ctor_get_{kind}(x_{y}, {slots}, {offset})")
            }
            Expr::Pap(callee, args) => {
                let callee = self.module.decl(callee).ok_or_else(|| format!("refers to `{callee}`, which Lean did not report"))?;
                let arity = callee.params.len();
                let uniform = callee.params.iter().all(|p| Self::is_object(p.ty)) && Self::is_object(callee.ret);
                // A declaration bound to a Rust function is never the function of a closure:
                // Lean makes one of a function of its own that calls the declaration.
                if !matches!(callee.kind, DeclKind::Fn(_)) || !uniform {
                    return Err(format!("makes a closure of `{}`, which is not a function over objects", callee.name));
                }
                if arity > 16 {
                    return Err(format!("makes a closure of `{}`, which takes more than 16 arguments", callee.name));
                }
                let signature = vec!["rt::Obj"; arity].join(", ");
                let _ = writeln!(
                    self.out,
                    "{ind}let x_{x}: rt::Obj = rt::alloc_closure({} as unsafe fn({signature}) -> rt::Obj as *const (), {arity}, {});",
                    callee.sym,
                    args.len()
                );
                for (i, arg) in args.iter().enumerate() {
                    let _ = writeln!(self.out, "{ind}rt::closure_set(x_{x}, {i}, {});", self.arg(*arg, Ty::TObj)?);
                }
                return Ok(());
            }
            Expr::Ap(f, args) => {
                let rendered = args.iter().map(|a| self.arg(*a, Ty::TObj)).collect::<Result<Vec<_>, _>>()?;
                format!("rt::apply(x_{f}, &[{}])", rendered.join(", "))
            }
            Expr::Box(from, y) => match from {
                Ty::U32 => format!("rt::box_uint32(x_{y})"),
                Ty::U64 => format!("rt::box_uint64(x_{y})"),
                Ty::Usize => format!("rt::box_usize(x_{y})"),
                Ty::F64 => format!("rt::box_float(x_{y})"),
                Ty::F32 => format!("rt::box_float32(x_{y})"),
                _ => format!("rt::box_(x_{y} as usize)"),
            },
            Expr::Unbox(y) => match ty {
                Ty::U32 => format!("rt::unbox_uint32(x_{y})"),
                Ty::U64 => format!("rt::unbox_uint64(x_{y})"),
                Ty::Usize => format!("rt::unbox_usize(x_{y})"),
                Ty::F64 => format!("rt::unbox_float(x_{y})"),
                Ty::F32 => format!("rt::unbox_float32(x_{y})"),
                _ => format!("rt::unbox(x_{y}) as {}", self.ty(ty)?),
            },
            Expr::IsShared(y) => format!("(!rt::is_exclusive(x_{y})) as u8"),
        };
        let _ = writeln!(self.out, "{ind}let x_{x}: {} = {value};", self.ty(ty)?);
        Ok(())
    }

    fn set_fields(&mut self, x: Var, args: &[Arg], level: usize) -> Result<(), String> {
        for (i, arg) in args.iter().enumerate() {
            let _ = writeln!(self.out, "{}rt::ctor_set(x_{x}, {i}, {});", indent(level), self.arg(*arg, Ty::TObj)?);
        }
        Ok(())
    }

    /// An argument passed where a value of type `expected` is required.
    fn arg(&self, arg: Arg, expected: Ty) -> Result<String, String> {
        match arg {
            Arg::Var(v) if self.nat_literals.contains_key(&v) => Err(needs_objects("a `Nat` value")),
            Arg::Var(v) => Ok(format!("x_{v}")),
            Arg::Erased if self.objects => Ok("rt::box_(0)".to_owned()),
            Arg::Erased if expected == Ty::Erased => Ok("()".to_owned()),
            Arg::Erased => Err(needs_objects(&format!("an erased value passed as `{}`", expected.lean_name()))),
        }
    }

    fn call(&self, callee: &Decl, args: &[Arg]) -> Result<String, String> {
        if args.len() != callee.params.len() {
            return Err(format!("calls `{}` with {} arguments instead of {}", callee.name, args.len(), callee.params.len()));
        }
        if !self.objects && matches!(callee.name.as_str(), "Float.ofScientific" | "Float32.ofScientific") {
            // What the user wrote is `0.5`; Lean builds it from `Nat` values at run time.
            return Err(needs_objects("a float literal"));
        }
        if let Some(read) = self.array_read(callee, args).filter(|_| self.objects) {
            return self.read(&read);
        }
        let pairs = callee.params.iter().zip(args);
        match &callee.kind {
            DeclKind::Extern(_) if self.is_bound(callee) => {
                // The function beside the module is safe only when no object is involved.
                let scalars = callee.params.iter().all(|p| !Self::is_object(p.ty) || matches!(p.ty, Ty::Erased | Ty::Void))
                    && !Self::is_object(callee.ret);
                if !self.objects && !scalars {
                    return Err(needs_objects(&format!("`{}`", callee.name)));
                }
                // As for the runtime's functions: proofs and types are not passed.
                let rendered = pairs
                    .filter(|(p, _)| !matches!(p.ty, Ty::Erased | Ty::Void))
                    .map(|(p, a)| self.arg(*a, p.ty))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(format!("super::{}({})", shim_name(self.module_name, callee), rendered.join(", ")))
            }
            DeclKind::Extern(Some(symbol)) => {
                if let Some(folded) = self.fold_of_nat(symbol, args) {
                    return Ok(folded);
                }
                let path = inlean_runtime::resolve(symbol).ok_or_else(|| {
                    format!("calls `{}` (`{symbol}` in Lean's runtime), which is not available yet", callee.name)
                })?;
                if !self.objects && !path.starts_with("scalar::") {
                    return Err(needs_objects(&format!("`{}`", callee.name)));
                }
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

    /// An `arr[i]!`. The runtime panics at an index outside the array and does not read the
    /// default, so none is passed.
    fn read(&self, read: &ArrayRead) -> Result<String, String> {
        let [_, array, index] = read.parts;
        let name = if read.borrowed { "array_get_borrowed" } else { "array_get" };
        let array = self.arg(*array, Ty::TObj)?;
        if let Arg::Var(integer) = index {
            if let Some(integer) = self.indexes.get(integer) {
                return Ok(format!("rt::array::{name}_at({array}, x_{integer} as u64)"));
            }
        }
        Ok(format!("rt::array::{name}(rt::box_(0), {array}, {})", self.arg(*index, Ty::TObj)?))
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
                let _ = writeln!(self.out, "{ind}    let t_{i}: {} = {};", self.ty(p.ty)?, self.arg(*a, p.ty)?);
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
                let scrutinee = match ty {
                    _ if ty.is_int() => format!("x_{var}"),
                    _ if self.objects => format!("rt::obj_tag(x_{var})"),
                    _ => return Err(needs_objects("a `match` on a value that is not a plain enumeration")),
                };
                // As in C: without an explicit default, the last alternative is the default.
                let default = alts.iter().position(|(cidx, _)| cidx.is_none()).or(alts.len().checked_sub(1));
                let default = default.ok_or("has a `case` without alternatives")?;
                let _ = writeln!(self.out, "{ind}match {scrutinee} {{");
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

fn takes_a_proof(param: &ExportParam) -> String {
    format!(
        "takes a proof (`{} : {}`), which a Rust caller cannot supply; export a function that is total on its argument types, \
         or one that takes a structure of the block that holds the argument with its proof",
        param.name, param.pp
    )
}

/// The public Rust function for an export.
fn wrapper(module: &Module, export: &Export, module_name: &str, runtime: &str, objects: bool) -> Result<String, String> {
    let decl = module.decl(&export.sym).ok_or("is exported but Lean did not report its code")?;
    if !is_plain_identifier(&export.export) {
        return Err(format!("is exported as `{}`, which is not a usable Rust function name", export.export));
    }
    if export.params.len() != decl.params.len() {
        return Err("does not take its arguments the way its type says; write every argument before the colon".to_owned());
    }
    let mut params: Vec<String> = Vec::new();
    let mut names: Vec<String> = Vec::new();
    // Each argument becomes a Lean value before the call. The function takes over the
    // values it owns; one it only borrows is given up right after the call.
    let mut prepare = Vec::new();
    let mut release = Vec::new();
    let mut args = Vec::new();
    let mut signature = String::new();
    // The type parameters, by their Lean names. Number `i` is `T{i}` in Rust.
    let generics: Vec<&str> =
        export.params.iter().filter(|p| matches!(p.ty, LeanTy::Sort)).map(|p| p.name.as_str()).collect();
    for (i, (param, ir)) in export.params.iter().zip(&decl.params).enumerate() {
        let _ = write!(signature, " ({} : {})", param.name, param.pp);
        let surface = match &param.ty {
            LeanTy::Proof => return Err(takes_a_proof(param)),
            // A proof of a proposition that is itself a parameter, `{p : Prop} (h : p)`.
            LeanTy::Param(_) if ir.ty == Ty::Erased => return Err(takes_a_proof(param)),
            LeanTy::Sort => {
                // A type parameter is one of the Rust function too, not an argument. Lean's code
                // still has a parameter for it, unless the compiler dropped that.
                match ir.ty {
                    Ty::Void => {}
                    Ty::Erased if objects => args.push(format!("{runtime}::box_(0)")),
                    Ty::Erased => args.push("()".to_owned()),
                    other => {
                        return Err(format!(
                            "has type parameter `{}` of IR type `{}`, where a type is `{}`",
                            param.name,
                            other.lean_name(),
                            Ty::Erased.lean_name()
                        ));
                    }
                }
                continue;
            }
            ty => {
                let problem = boundary::held_problem(ty, module, Signature::Export)
                    .or_else(|| boundary::hidden_problem(ty, &generics, module));
                if let Some(problem) = problem {
                    return Err(format!("takes `{} : {}`, but {problem}", param.name, param.pp));
                }
                surface(ty, runtime, module, module_name, Signature::Export).ok_or_else(|| {
                    format!("takes `{} : {}`, {}", param.name, param.pp, boundary::cannot_cross(ty, &generics))
                })?
            }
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
        // Lean's `srcOff` is `src_off` in Rust.
        let name = boundary::snake_case(&param.name);
        let name = if is_plain_identifier(&name) && !names.contains(&name) { name } else { format!("arg{i}") };
        params.push(format!("{name}: {}", surface.param));
        prepare.push(format!("let lean_{i} = {};", surface.pass(&name, runtime)));
        if ir.borrow {
            args.push(format!("lean_{i}.as_raw()"));
            release.push(format!("::core::mem::drop(lean_{i});"));
        } else {
            args.push(format!("lean_{i}.into_raw()"));
        }
        names.push(name);
    }
    let problem = boundary::held_problem(&export.ret, module, Signature::Export)
        .or_else(|| boundary::hidden_problem(&export.ret, &generics, module));
    if let Some(problem) = problem {
        return Err(format!("returns `{}`, but {problem}", export.ret_pp));
    }
    let result = surface(&export.ret, runtime, module, module_name, Signature::Export)
        .ok_or_else(|| format!("returns `{}`, {}", export.ret_pp, boundary::cannot_cross(&export.ret, &generics)))?;
    if result.ir != decl.ret {
        return Err(format!("returns IR type `{}` where `{}` is `{}`", decl.ret.lean_name(), export.ret_pp, result.ir.lean_name()));
    }
    for (i, name) in (0..).zip(&generics) {
        // The same rule as for a type of the block that does not use its parameter.
        if !export.params.iter().map(|p| &p.ty).chain([&export.ret]).any(|ty| boundary::mentions(ty, i)) {
            return Err(format!(
                "does not use its type parameter `{name}` in any parameter or in its result, so a Rust caller could \
                 not choose it; remove the parameter"
            ));
        }
    }
    let codec = &result.codec;
    let call = format!("{module_name}::{}({})", decl.sym, args.join(", "));
    // What the function returns is a value of its result type, and the caller's. That is a
    // claim about code Lean's compiler produced, and the one unsafe step of a wrapper. A
    // function in safe Rust returns a scalar, which needs no such claim.
    let returned = match objects {
        true => format!("unsafe {{ {runtime}::Value::<{codec}>::from_raw({call}) }}"),
        false => format!("{runtime}::Value::<{codec}>::from_scalar({call})"),
    };
    let mut out = String::new();
    for line in export.doc.trim().lines() {
        let _ = writeln!(out, "#[doc = {:?}]", format!(" {line}"));
    }
    if !export.doc.trim().is_empty() {
        out.push_str("#[doc = \"\"]\n");
    }
    let lean_signature = format!(" Lean: `{}{signature} : {}`", export.decl, export.ret_pp);
    let _ = writeln!(out, "#[doc = {lean_signature:?}]");
    // `<T0: Clone, T1: Clone>`: Lean may hold a value twice, and each comes out as its own.
    let mut bounds = Vec::new();
    for (i, name) in generics.iter().enumerate() {
        if i == 0 {
            out.push_str("#[doc = \"\"]\n");
        }
        let line = format!(" `T{i}` is `{name}`: a type the caller chooses, whose values Lean carries and does not look inside.");
        let _ = writeln!(out, "#[doc = {line:?}]");
        bounds.push(format!("T{i}: ::core::clone::Clone"));
    }
    let bounds = if bounds.is_empty() { String::new() } else { format!("<{}>", bounds.join(", ")) };
    // What a proof about this function rests on beyond Lean, for whoever reads its page.
    for (i, (lean, path)) in trusted_reached(module, &export.sym).into_iter().enumerate() {
        if i == 0 {
            out.push_str("#[doc = \"\"]\n");
        }
        let _ = writeln!(out, "#[doc = {:?}]", format!(" Trusted, not checked: `{path}` runs for `{lean}`."));
    }
    let _ = writeln!(out, "#[allow(unused_parens, unused_unsafe)]");
    let _ = writeln!(out, "pub fn {}{bounds}({}) -> {} {{", export.export, params.join(", "), result.owned);
    for statement in &prepare {
        let _ = writeln!(out, "    {statement}");
    }
    let _ = writeln!(out, "    let result = {returned};");
    for statement in &release {
        let _ = writeln!(out, "    {statement}");
    }
    let _ = writeln!(out, "    <{codec} as {runtime}::Codec>::from_lean(result)");
    let _ = writeln!(out, "}}");
    Ok(out)
}

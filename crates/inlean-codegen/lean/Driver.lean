/-
The Lean side of inlean.

Run as `lean --run Driver.lean <snippet.lean>`. Elaborates the snippet as one isolated,
non-`module` Lean file, so every proof in it goes through Lean's elaborator and kernel, and
prints to stdout:

* one JSON object per Lean message (Lean's own `--json` message format), then
* one final JSON object with `"inlean": <format version>` describing the result: the exported
  functions with their Lean-level signatures, the compiler IR of every declaration they reach
  (including imported standard library code), and the declarations that break the trust policy.

The IR printed here is `Lean.IR.Decl`, the form Lean persists in `.ir` files and interprets. In
Lean 4.36 it is a one-to-one lowering of the impure LCNF that Lean's C emitter consumes, after
boxing, reference counting and reset/reuse expansion.

This file is tied to one Lean release: it uses compiler internals that change between releases.
-/
import Lean

open Lean Elab Meta

namespace Inlean

/-- Version of the output format. Bump on any change the Rust side has to know about. -/
def formatVersion : Nat := 1

def tag (t : String) (xs : Array Json) : Json :=
  Json.arr (#[Json.str t] ++ xs)

def num (n : Nat) : Json := toJson n

def tyJson : IR.IRType → Json
  | .float => "f64"
  | .float32 => "f32"
  | .uint8 => "u8"
  | .uint16 => "u16"
  | .uint32 => "u32"
  | .uint64 => "u64"
  | .usize => "usize"
  | .erased => "erased"
  | .object => "obj"
  | .tobject => "tobj"
  | .tagged => "tagged"
  | .void => "void"
  | .struct .. => "struct"
  | .union .. => "union"

def argJson : IR.Arg → Json
  | .var x => num x.idx
  | .erased => Json.null

def argsJson (ys : Array IR.Arg) : Json :=
  Json.arr (ys.map argJson)

def ctorJson (i : IR.CtorInfo) : Json :=
  Json.arr #[num i.cidx, num i.size, num i.usize, num i.ssize, Json.str i.name.toString]

def paramsJson (xs : Array IR.Param) : Json :=
  Json.arr <| xs.map fun p => Json.arr #[num p.x.idx, tyJson p.ty, Json.bool p.borrow]

/-- Functions are referred to by their mangled symbol, which is unique and a valid identifier. -/
def symOf (n : Name) : String := n.mangle

def exprJson : IR.Expr → Json
  | .ctor i ys => tag "ctor" #[ctorJson i, argsJson ys]
  | .reset n x => tag "reset" #[num n, num x.idx]
  | .reuse x i u ys => tag "reuse" #[num x.idx, ctorJson i, Json.bool u, argsJson ys]
  | .proj i x => tag "proj" #[num i, num x.idx]
  | .uproj i x => tag "uproj" #[num i, num x.idx]
  | .sproj n o x => tag "sproj" #[num n, num o, num x.idx]
  | .fap c ys => tag "fap" #[Json.str (symOf c), argsJson ys]
  | .pap c ys => tag "pap" #[Json.str (symOf c), argsJson ys]
  | .ap x ys => tag "ap" #[num x.idx, argsJson ys]
  | .box ty x => tag "box" #[tyJson ty, num x.idx]
  | .unbox x => tag "unbox" #[num x.idx]
  -- Numerals as strings: a `Nat` literal can exceed any JSON number.
  | .lit (.num v) => tag "num" #[Json.str (toString v)]
  | .lit (.str v) => tag "str" #[Json.str v]
  | .isShared x => tag "isShared" #[num x.idx]

/-- A function body as a flat array of statements ending in one terminator. -/
partial def bodyJson (b : IR.FnBody) (acc : Array Json := #[]) : Array Json :=
  match b with
  | .vdecl x ty e k => bodyJson k (acc.push (tag "let" #[num x.idx, tyJson ty, exprJson e]))
  | .jdecl j xs v k =>
    bodyJson k (acc.push (tag "jp" #[num j.idx, paramsJson xs, Json.arr (bodyJson v)]))
  | .set x i y k => bodyJson k (acc.push (tag "set" #[num x.idx, num i, argJson y]))
  | .setTag x c k => bodyJson k (acc.push (tag "setTag" #[num x.idx, num c]))
  | .uset x i y k => bodyJson k (acc.push (tag "uset" #[num x.idx, num i, num y.idx]))
  | .sset x i o y ty k =>
    bodyJson k (acc.push (tag "sset" #[num x.idx, num i, num o, num y.idx, tyJson ty]))
  | .inc x n c p k =>
    bodyJson k (acc.push (tag "inc" #[num x.idx, num n, Json.bool c, Json.bool p]))
  | .dec x n c p k =>
    bodyJson k (acc.push (tag "dec" #[num x.idx, num n, Json.bool c, Json.bool p]))
  | .del x k => bodyJson k (acc.push (tag "del" #[num x.idx]))
  | .case tid x xty alts =>
    let alts := alts.map fun
      | .ctor i b => Json.arr #[num i.cidx, Json.arr (bodyJson b)]
      | .default b => Json.arr #[Json.null, Json.arr (bodyJson b)]
    acc.push (tag "case" #[num x.idx, tyJson xty, Json.str tid.toString, Json.arr alts])
  | .ret a => acc.push (tag "ret" #[argJson a])
  | .jmp j ys => acc.push (tag "jmp" #[num j.idx, argsJson ys])
  | .unreachable => acc.push (tag "unreachable" #[])

partial def bodyRefs (b : IR.FnBody) (acc : Array Name) : Array Name :=
  match b with
  | .vdecl _ _ e k =>
    let acc := match e with
      | .fap c _ => acc.push c
      | .pap c _ => acc.push c
      | _ => acc
    bodyRefs k acc
  | .jdecl _ _ v k => bodyRefs k (bodyRefs v acc)
  | .case _ _ _ alts => alts.foldl (fun acc a => bodyRefs a.body acc) acc
  | .ret _ | .jmp _ _ | .unreachable => acc
  | other => bodyRefs other.body acc

def declJson (d : IR.Decl) : Json :=
  let base : List (String × Json) := [
    ("name", Json.str d.name.toString),
    ("sym", Json.str (symOf d.name)),
    ("params", paramsJson d.params),
    ("type", tyJson d.resultType)]
  match d with
  | .fdecl _ _ _ body _ => Json.mkObj (base ++ [("body", Json.arr (bodyJson body))])
  | .extern _ _ _ ext =>
    let sym : Json := match getExternEntryFor ext `c with
      | some (.standard _ fn) => Json.str fn
      | _ => Json.null
    Json.mkObj (base ++ [("extern", sym)])

/-- The exported declarations of the snippet, in source order. -/
def exportedDecls (env : Environment) : Array (IR.Decl × Name) :=
  (IR.getDecls env).foldl (init := #[]) (fun acc d =>
    match getExportNameFor? env d.name with
    | some e => acc.push (d, e)
    | none => acc) |>.reverse

/-- IR of everything reachable from `roots`, plus the names that have no IR. -/
def closure (env : Environment) (roots : Array Name) : Array IR.Decl × Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots.reverse
  let mut decls : Array IR.Decl := #[]
  let mut missing : Array Name := #[]
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    match IR.findEnvDecl env name with
    | none => missing := missing.push name
    | some d =>
      decls := decls.push d
      if let .fdecl _ _ _ body _ := d then
        todo := bodyRefs body todo
  return (decls, missing)

/-- A Lean type as the Rust side needs it to choose a wrapper type. -/
partial def typeJson (ty : Expr) (params : Array Expr := #[]) : MetaM Json := do
  let ty ← whnfR ty
  -- A type parameter of the type being described, by position.
  if let some i := params.idxOf? ty then
    return Json.mkObj [("kind", "param"), ("index", num i)]
  if ← isProp ty then
    return Json.mkObj [("kind", "proof")]
  match ty.getAppFn with
  | .const n _ =>
    let args ← ty.getAppArgs.mapM fun a => do
      if ← isType a then typeJson a params
      else
        -- A numeral, as the width in `BitVec 256`, is part of what the type is.
        match ← whnf a with
        | .lit (.natVal n) => pure (Json.mkObj [("kind", "nat"), ("value", Json.str (toString n))])
        | _ => pure (Json.mkObj [("kind", "term")])
    return Json.mkObj [("kind", "const"), ("name", Json.str n.toString), ("args", Json.arr args)]
  | .sort .. => return Json.mkObj [("kind", "sort")]
  | .forallE .. =>
    -- A function type: the types of its arguments and of its result, when no type among them
    -- depends on an argument. One that does is a function all the same, with nothing said.
    let rec arrow (ty : Expr) (args : Array Json) : MetaM (Option (Array Json × Json)) := do
      match ← whnfR ty with
      | .forallE _ d b _ =>
        if b.hasLooseBVars then return none
        arrow b (args.push (← typeJson d params))
      | ret => return some (args, ← typeJson ret params)
    match ← arrow ty #[] with
    | some (args, ret) => return Json.mkObj [("kind", "fun"), ("params", Json.arr args), ("ret", ret)]
    | none => return Json.mkObj [("kind", "fun")]
  | _ => return Json.mkObj [("kind", "other")]

/--
Runs `k` on the parameters of `d` and its result type, as its Lean type states them. The type
is unfolded only as far as it takes to find the parameters: with none to find, the result type
stays as it is written, so that a type defined as another is still known by its own name.
-/
def withSignature (d : IR.Decl) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  let info ← getConstInfo d.name
  if d.params.isEmpty then k #[] info.type
  else forallBoundedTelescope info.type (some d.params.size) (whnfType := true) k

/--
The signature of the declaration `n` as the model function `model` states it: for each parameter
of `n`, and for its result, the type that the function's own type gives it, in which the types
the function is used at are still its type parameters, each named by its place among them. That
tells the types that are the operation's own, such as the `Nat` that `size` returns, from the
types of the elements, which the Rust collection holds as the Rust values the crate chose.

`n` is the function applied to the parameters of `n` in order, which is what makes it an
operation of the library, so the type of a parameter of `n` is that of the parameter of the
function that it is given for. A declaration may give the function fewer values than it takes
and leave the rest to it: Lean's code for `n` has `count` parameters all the same, and the ones
left over are the function's next ones, in order.
-/
def statedJson (n model : Name) (count : Nat) : MetaM (Option Json) := do
  let some value := (← getConstInfo n).value? | return none
  let rec body (e : Expr) (arity : Nat) : Expr × Nat :=
    match e with
    | .lam _ _ b _ => body b (arity + 1)
    | e => (e, arity)
  let (applied, arity) := body value 0
  let args := applied.getAppArgs
  if count < arity then return none
  let left := count - arity
  forallBoundedTelescope (← getConstInfo model).type (some (args.size + left)) fun xs ret => do
    if xs.size != args.size + left || (← whnfR ret).isForall then return none
    let generic ← xs.filterM fun x => do return (← whnf (← inferType x)).isSort
    let mut params := Array.replicate count Json.null
    for a in args, x in xs do
      if let .bvar i := a then
        params := params.set! (arity - 1 - i) (← typeJson (← inferType x) generic)
    for k in [0:left] do
      params := params.set! (arity + k) (← typeJson (← inferType xs[args.size + k]!) generic)
    return some (Json.mkObj [("params", Json.arr params), ("ret", ← typeJson ret generic)])

def exportJson (d : IR.Decl) (exportName : Name) (model : Option Name := none) : MetaM Json := do
  -- Only for an operation of the library, so that what is reported of any other declaration is
  -- what it was before.
  let stated ← match model with
    | some m => statedJson d.name m d.params.size
    | none => pure none
  withSignature d fun xs ret => do
    -- The parameters that are types: the declaration is generic in them, and another
    -- parameter's type names one by its place among them.
    let generic ← xs.filterM fun x => do return (← whnf (← inferType x)).isSort
    let ps ← xs.mapM fun x => do
      let ld ← x.fvarId!.getDecl
      return Json.mkObj [
        -- A parameter that a macro wrote has a name with the macro's mark on it.
        ("name", Json.str ld.userName.eraseMacroScopes.toString),
        ("type", ← typeJson ld.type generic),
        ("pp", Json.str (toString (← ppExpr ld.type)))]
    let doc := (← findDocString? (← getEnv) d.name).getD ""
    let range := (← findDeclarationRanges? d.name).map (·.selectionRange)
    let (pos, endPos) := match range with
      | some r => (r.pos, r.endPos)
      | none => (⟨0, 0⟩, ⟨0, 0⟩)
    return Json.mkObj <| [
      ("line", num pos.line), ("col", num pos.column),
      ("endLine", num endPos.line), ("endCol", num endPos.column),
      ("decl", Json.str d.name.toString),
      ("sym", Json.str (symOf d.name)),
      ("export", Json.str exportName.toString),
      ("params", Json.arr ps),
      ("ret", ← typeJson ret generic),
      ("retPp", Json.str (toString (← ppExpr ret))),
      ("model", match model with | some m => Json.str m.toString | none => Json.null),
      ("doc", Json.str doc)] ++ (match stated with | some s => [("stated", s)] | none => [])

/--
The inductive types of the snippet that occur in `ty`, added to `acc`, with the types their
constructors' fields use. Only types without indices whose parameters are all types are
collected: those can be given a Rust definition.
-/
partial def collectTypes (ty : Expr) (acc : Array Name) : MetaM (Array Name) := do
  let ty ← whnfR ty
  if ← isProp ty then return acc
  -- The type of a function that a declaration takes: what its arguments and result are.
  if let .forallE _ d b _ := ty then
    if b.hasLooseBVars then return acc
    return ← collectTypes b (← collectTypes d acc)
  let mut acc := acc
  if let .const n _ := ty.getAppFn then
    let env ← getEnv
    if (env.getModuleIdxFor? n).isNone && !acc.contains n then
      if let some (.inductInfo iv) := env.find? n then
        -- Parameters must be types: those become generic parameters in Rust.
        let typeParams ← forallBoundedTelescope iv.type (some iv.numParams) fun ps _ =>
          ps.allM fun p => do return (← whnf (← inferType p)).isSort
        if typeParams && iv.numIndices == 0 then
          acc := acc.push n
          for c in iv.ctors do
            let ci ← getConstInfo c
            acc ← forallTelescope ci.type fun xs _ =>
              (xs.extract iv.numParams xs.size).foldlM (fun acc x => do collectTypes (← inferType x) acc) acc
  for a in ty.getAppArgs do
    if ← isType a then acc ← collectTypes a acc
  return acc

def layoutJson : Compiler.LCNF.CtorFieldInfo → Json
  | .erased => tag "erased" #[]
  | .void => tag "void" #[]
  | .object i _ => tag "object" #[num i]
  | .usize i => tag "usize" #[num i]
  | .scalar sz offset ty => tag "scalar" #[num sz, num offset, tyJson (IR.toIRType ty)]
  | .spilled .. => tag "spilled" #[]

/-- An inductive type of the snippet: its constructors and where each field is stored. -/
def typeDefJson (n : Name) : MetaM Json := do
  let .inductInfo iv ← getConstInfo n | throwError "not an inductive type: {n}"
  let ir := IR.toIRType (← Compiler.LCNF.nameToImpureType n)
  let trivial ← Compiler.LCNF.hasTrivialStructure? n
  let ctors ← iv.ctors.toArray.mapM fun c => do
    let layout ← Compiler.LCNF.getCtorLayout c
    let ci ← getConstInfo c
    forallTelescope ci.type fun all _ => do
      -- The constructor's type starts with the parameters of the inductive type.
      let params := all.extract 0 iv.numParams
      let xs := all.extract iv.numParams all.size
      let fields ← (xs.zip layout.fieldInfo).mapM fun (x, info) => do
        let ld ← x.fvarId!.getDecl
        return Json.mkObj [
          ("name", Json.str ld.userName.toString),
          ("type", ← typeJson ld.type params),
          ("pp", Json.str (toString (← ppExpr ld.type))),
          ("layout", layoutJson info)]
      let i := layout.ctorInfo
      return Json.mkObj [
        ("name", Json.str c.toString),
        ("ctor", Json.arr #[num i.cidx, num i.size, num i.usize, num i.ssize, Json.str i.name.toString]),
        ("arity", num xs.size),
        ("fields", Json.arr fields)]
  -- How Lean passes a value of the type, which for a structure it represents as its one
  -- field is how it passes the field. A type with parameters has no single answer.
  let passed ← if iv.numParams == 0 then
      pure <| tyJson <| IR.toIRType
        (← Compiler.LCNF.toImpureType (← Compiler.LCNF.toMonoType (mkConst n)))
    else pure Json.null
  return Json.mkObj [
    ("name", Json.str n.toString),
    ("ir", tyJson ir),
    ("passed", passed),
    ("structure", Json.bool (isStructure (← getEnv) n)),
    ("params", ← forallBoundedTelescope iv.type (some iv.numParams) fun ps _ =>
      Json.arr <$> ps.mapM fun p => do return Json.str (← p.fvarId!.getDecl).userName.toString),
    ("trivial", match trivial with | some t => num t.fieldIdx | none => Json.null),
    ("doc", Json.str ((← findDocString? (← getEnv) n).getD "")),
    ("ctors", Json.arr ctors)]

/-- The types of the snippet that the signature of `d` mentions, added to `acc`. -/
def signatureTypes (d : IR.Decl) (acc : Array Name) : MetaM (Array Name) := do
  withSignature d fun xs ret => do
    let acc ← xs.foldlM (fun acc x => do collectTypes (← inferType x) acc) acc
    collectTypes ret acc

/-- The `Std.HashMap` and `Std.HashSet` types that occur in `ty`, added to `acc`. -/
partial def collectMaps (ty : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
  let ty ← whnfR ty
  if ← isProp ty then return acc
  if let .forallE _ d b _ := ty then
    if b.hasLooseBVars then return acc
    return ← collectMaps b (← collectMaps d acc)
  let mut acc := acc
  if (ty.isAppOf ``Std.HashMap || ty.isAppOf ``Std.HashSet) && !ty.hasFVar
      && !acc.contains ty then
    acc := acc.push ty
  for a in ty.getAppArgs do
    if ← isType a then acc ← collectMaps a acc
  return acc

/-- The map and set types in the signature of `d` and in the fields of the types `names`. -/
def signatureMaps (exported : Array IR.Decl) (names : Array Name) : MetaM (Array Expr) := do
  let mut acc := #[]
  for d in exported do
    acc ← withSignature d fun xs ret => do
      let acc ← xs.foldlM (fun acc x => do collectMaps (← inferType x) acc) acc
      collectMaps ret acc
  for n in names do
    let .inductInfo iv ← getConstInfo n | continue
    for c in iv.ctors do
      acc ← forallTelescope (← getConstInfo c).type fun xs _ =>
        xs.foldlM (fun acc x => do collectMaps (← inferType x) acc) acc
  return acc

/--
Whether `n` is an opaque type of the snippet: `opaque n : Type`, or `def n : Type := P.type`
for a `P` declared as `opaque P : NonemptyType`. The second is how Lean declares a type that is
known to have a value, which a function without a body needs of the type it returns. Lean has
no way to look inside a value of either or to make one, so compiled code only passes it on,
shares it and gives it up. That is what lets the Rust side keep a value of a type of its own
in the object.
-/
def isOpaqueType (n : Name) : MetaM Bool := do
  let env ← getEnv
  let local? (n : Name) := (env.getModuleIdxFor? n).isNone
  if !local? n then return false
  match env.find? n with
  | some (.opaqueInfo v) => return (← whnf v.type) == mkSort Level.one
  | some (.defnInfo v) =>
    match v.value with
    | .app (.const ``NonemptyType.type _) (.const p _) =>
      return v.type == mkSort Level.one && local? p && (env.find? p matches some (.opaqueInfo _))
    | _ => return false
  | _ => return false

/-- The opaque types of the snippet that occur in `ty`, added to `acc`. -/
partial def collectOpaques (ty : Expr) (acc : Array Name) : MetaM (Array Name) := do
  let ty ← whnfR ty
  if ← isProp ty then return acc
  if let .forallE _ d b _ := ty then
    if b.hasLooseBVars then return acc
    return ← collectOpaques b (← collectOpaques d acc)
  let mut acc := acc
  if let .const n _ := ty then
    if !acc.contains n && (← isOpaqueType n) then
      acc := acc.push n
  for a in ty.getAppArgs do
    if ← isType a then acc ← collectOpaques a acc
  return acc

/-- The opaque types in the signature of `d` and in the fields of the types `names`. -/
def signatureOpaques (exported : Array IR.Decl) (names : Array Name) : MetaM (Array Name) := do
  let mut acc := #[]
  for d in exported do
    acc ← withSignature d fun xs ret => do
      let acc ← xs.foldlM (fun acc x => do collectOpaques (← inferType x) acc) acc
      collectOpaques ret acc
  for n in names do
    let .inductInfo iv ← getConstInfo n | continue
    for c in iv.ctors do
      acc ← forallTelescope (← getConstInfo c).type fun xs _ =>
        xs.foldlM (fun acc x => do collectOpaques (← inferType x) acc) acc
  return acc

/--
A map cannot be laid out from outside: where an entry goes depends on Lean's hash of its key.
So for every map or set type at the boundary, two functions are added to the snippet that
convert it from and to an array with Lean's own code, and the generated Rust goes through them.
-/
def mkAdapter (index : Nat) (ty : Expr) : MetaM (Json × Array Name) := do
  let args := ty.getAppArgs
  let isMap := ty.isAppOf ``Std.HashMap
  let key := args[0]!
  let element ← if isMap then mkAppM ``Prod #[key, args[1]!] else pure key
  let array ← mkAppM ``Array #[element]
  let fromArray ← withLocalDeclD `entries array fun entries => do
    let body ←
      if isMap then mkAppOptM ``Std.HashMap.ofArray #[key, args[1]!, args[2]!, args[3]!, entries]
      else mkAppOptM ``Std.HashSet.ofArray #[key, args[1]!, args[2]!, entries]
    mkLambdaFVars #[entries] body
  let toArray ← withLocalDeclD `map ty fun map => do
    let toArrayName := if isMap then ``Std.HashMap.toArray else ``Std.HashSet.toArray
    mkLambdaFVars #[map] (← mkAppM toArrayName #[map])
  let define (name : Name) (value : Expr) : MetaM Unit := do
    let value ← instantiateMVars value
    addAndCompile <| .defnDecl {
      name, levelParams := [], type := ← inferType value, value, hints := .abbrev, safety := .safe }
  let ofName := (`Inlean.Adapter).num index ++ `ofArray
  let toName := (`Inlean.Adapter).num index ++ `toArray
  define ofName fromArray
  define toName toArray
  let json := Json.mkObj [
    ("type", ← typeJson ty),
    ("kind", if isMap then "map" else "set"),
    ("element", ← typeJson element),
    ("of", Json.str (symOf ofName)),
    ("to", Json.str (symOf toName))]
  return (json, #[ofName, toName])

/-- Whether `n` is a declaration of inlean's own library, the module `Inlean`. -/
def ofLibrary (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]? == some `Inlean
  | none => false

/-- The name that `@[extern "..."]` on `n` gives, read as a Lean name. -/
def externName? (env : Environment) (n : Name) : Option Name :=
  match getExternAttrData? env n with
  | some { entries := [.standard _ symbol] } => some symbol.toName
  | _ => none

/--
The model function of inlean's library that the declaration `n` is, if it is one: `n` is marked
`@[extern "<the name of a function of the library>"]`, and its body is that function, applied
at closed types to the parameters of `n`, all of them, in order. `instantiate` writes such
declarations, one for each operation of a collection at the types it is used at.

inlean trusts one thing about an operation of a collection: that the Rust function behind it
computes the model function. A block could mark a declaration of its own the same way and give
it another body, and its proofs would then be about that body. This is the check that rules
it out, so it compares the terms themselves and unfolds nothing.
-/
def modelOf? (env : Environment) (n : Name) : Option Name := do
  let model ← externName? env n
  guard (ofLibrary env model)
  let info ← env.find? n
  guard info.levelParams.isEmpty
  let value ← info.value?
  let rec body (e : Expr) (arity : Nat) : Expr × Nat :=
    match e with
    | .lam _ _ b _ => body b (arity + 1)
    | e => (e, arity)
  let (applied, arity) := body value 0
  let .const head _ := applied.getAppFn | none
  guard (head == model)
  let args := applied.getAppArgs
  -- What the function takes: types and instances, which Lean fills in, and then values, which
  -- are written out. A declaration may take fewer values than the function does, and is then
  -- the function all the same.
  let rec binders (type : Expr) (filled written : Nat) : Nat × Nat :=
    match type with
    | .forallE _ _ rest .default => binders rest filled (written + 1)
    | .forallE _ _ rest _ => binders rest (filled + 1) written
    | _ => (filled, written)
  let (filled, written) := binders (← env.find? model).type 0 0
  guard (filled ≤ args.size && args.size ≤ filled + written)
  let passed (a : Expr) : Bool := a matches .bvar _
  -- A type or an instance the function is used at is one the declaration fixes, with
  -- nothing in it that is a parameter, or it is a parameter itself: a type that the
  -- declaration is generic in. The values given are parameters, and nothing else.
  guard ((args.extract 0 filled).all fun a => passed a || (!a.hasLooseBVars && !a.hasFVar && !a.hasMVar))
  guard ((args.extract filled args.size).all passed)
  -- Every parameter of the declaration is given to the function once, the first one first.
  guard (args.filter passed == (Array.range arity).map fun i => .bvar (arity - 1 - i))
  return model

/--
The collection types of the snippet that are held in something other than themselves, each
with its holder: what `instantiate ... as Arc` marks with a declaration of type
`Inlean.HeldIn C`. The choice changes the Rust type that stands for `C` and nothing in Lean,
so there is nothing to check about it but that it is read as it was written.
-/
def heldIn (env : Environment) : MetaM (Array Json) := do
  let names := env.constants.foldStage2 (fun acc n _ => acc.push n) (#[] : Array Name)
  let mut out := #[]
  for n in names.qsort (fun a b => a.toString < b.toString) do
    let some info := env.find? n | continue
    unless info.type.isAppOfArity `Inlean.HeldIn 1 do continue
    let some value := info.value? | continue
    unless value.isAppOf `Inlean.HeldIn.mk do continue
    let holder := match value.appArg! with
      | .const `Inlean.Holder.arc _ => "Arc"
      | _ => ""
    out := out.push <| Json.mkObj [("type", ← typeJson info.type.appArg!), ("holder", Json.str holder)]
  return out

/--
The declarations of the snippet that are `@[extern]`: Lean compiles a call to them and not
their bodies. The Rust side accepts one only if the crate names a Rust function for it, which
is then trusted to compute what the declaration says.
-/
def boundDecls (env : Environment) : Array IR.Decl :=
  let names := env.constants.foldStage2
    (fun acc n _ => if isExtern env n then acc.push n else acc) (#[] : Array Name)
  (names.qsort fun a b => a.toString < b.toString).filterMap (IR.findEnvDecl env ·)

/-- The inductive type that `n` is a constructor of. -/
def ctorOf? (env : Environment) (n : Name) : Option Name :=
  match env.find? n with
  | some (.ctorInfo v) => some v.induct
  | _ => none

/--
The inductive type of the snippet that `n` is declared under, as `T.ctorIdx` and `T.field` are
under `T`, when `n` is a declaration of the snippet that is not bound to foreign code.
-/
def derivedFrom? (env : Environment) (n : Name) : Option Name :=
  if (env.getModuleIdxFor? n).isSome || isExtern env n then none else go n
where
  ours (t : Name) : Bool :=
    (env.getModuleIdxFor? t).isNone && (env.find? t matches some (.inductInfo _))
  go : Name → Option Name
    | .anonymous => none
    | .str t _ | .num t _ => if ours t then some t else go t

open Compiler.LCNF in
/--
What a piece of compiled code does with values of inductive types: the types it builds a value
of or takes one apart of are added to the set, and the constants it refers to to the array.

This reads the compiler's code as it is before types are erased, where a field access and a
match still name the type they are of. The final IR does not: there a field access is untyped,
and for a structure that Lean represents as its one field it is not there at all.
-/
partial def scanCode (env : Environment) (c : Code .pure) (acc : NameSet × Array Name) :
    NameSet × Array Name :=
  match c with
  | .let decl k =>
    let acc := match decl.value with
      | .proj typeName .. => (acc.1.insert typeName, acc.2)
      | .const declName _ args =>
        if declName == ``getObjTagNat then
          -- Reads from the object which constructor made it. `T.ctorIdx` compiles to this.
          let types := args.filterMap fun
            | .type e _ => e.getAppFn.constName?
            | _ => none
          (types.foldl (·.insert ·) acc.1, acc.2)
        else match ctorOf? env declName with
          | some typeName => (acc.1.insert typeName, acc.2)
          | none => (acc.1, acc.2.push declName)
      | _ => acc
    scanCode env k acc
  | .fun decl k _ => scanCode env k (scanCode env decl.value acc)
  | .jp decl k => scanCode env k (scanCode env decl.value acc)
  | .cases cs =>
    cs.alts.foldl (fun acc alt => scanCode env alt.getCode acc) (acc.1.insert cs.typeName, acc.2)
  | _ => acc

/--
For each root, the types of the snippet that code reachable from it looks inside, each with one
declaration that does so.

A Rust value may stand for a type only if no compiled code builds a value of the type or takes
one apart, since the object then holds something Lean's code knows nothing about. The bodies of
`@[extern]` declarations are not compiled, so they are the one place that may use the type's
definition. What is reachable is followed through the code as it is after the compiler's first
phase, before anything is inlined in the later ones, so that nothing compiled is missed.
-/
def inspected (env : Environment) (roots : Array Name) : Array Json := Id.run do
  let state := Compiler.LCNF.baseExt.getState env
  let mut out := #[]
  for root in roots do
    let mut seen : NameSet := {}
    let mut found : NameSet := {}
    let mut todo := #[root]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let (types, refs) := match state.find? n with
        | some d => match d.value with
          | .code c => scanCode env c ({}, #[])
          | .extern .. => ({}, #[])
        -- No code to read. What Lean derives from a type, such as a projection, is inlined
        -- where it is used and is read there. One that is not is taken to read the type.
        | none => match derivedFrom? env n with
          | some t => (({} : NameSet).insert t, #[])
          | none => ({}, #[])
      for t in types.toList do
        -- A type of the snippet, or one of the library's, which a Rust value stands for too.
        if ((env.getModuleIdxFor? t).isNone || ofLibrary env t) && !found.contains t then
          found := found.insert t
          out := out.push <| Json.mkObj [
            ("type", Json.str t.toString), ("by", Json.str root.toString), ("in", Json.str n.toString)]
      todo := todo ++ refs.reverse
  return out

/-- Axioms a build may depend on. Everything else, `sorryAx` included, fails it. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/--
Why Lean compiled no code for the declaration `info`, in a word, where the reason is one that has
a name: it is a type, a proof, or a function whose values are types or propositions, none of
which exist at run time, or it is `noncomputable`.
-/
def withoutCode (env : Environment) (info : ConstantInfo) : MetaM String := do
  if info matches .inductInfo _ then return "inductive"
  if ← isProp info.type then return "proof"
  if ← isTypeFormerType info.type then
    let proposition ← forallTelescopeReducing info.type fun _ result => pure result.isProp
    return if proposition then "proposition" else "type"
  if isNoncomputable env info.name then return "noncomputable"
  return ""

/--
Declarations of the snippet that are not accepted. Those that break the trust policy:

* `sorry`, an axiom outside `allowedAxioms` (so also `native_decide`, which trusts the compiler),
* `unsafe`, `@[implemented_by]`, `@[extern]` and `@[init]`, where what runs is not what the
  proofs are about, or is not Lean at all.

And those marked `@[export]` that Lean compiled no code for, such as a function that returns a
type. The exports are read from the compiled code, so one of these would otherwise be left out
without a word.

Only declarations with a source range are reported; the auxiliary ones they generate are covered
through them.
-/
def violations : CoreM (Array Json) := do
  let env ← getEnv
  let names := env.constants.foldStage2 (fun acc n _ => acc.push n) (#[] : Array Name)
  let mut out : Array Json := #[]
  for n in names do
    let some ranges ← findDeclarationRanges? n | continue
    let some info := env.find? n | continue
    let pos := ranges.selectionRange.pos
    let endPos := ranges.selectionRange.endPos
    let report (kind detail : String) : Json := Json.mkObj [
      ("decl", Json.str n.toString), ("kind", Json.str kind), ("detail", Json.str detail),
      ("line", num pos.line), ("col", num pos.column),
      ("endLine", num endPos.line), ("endCol", num endPos.column)]
    let axioms ← collectAxioms n
    if axioms.contains ``sorryAx then
      out := out.push (report "sorry" "")
    for a in axioms do
      if a != ``sorryAx && !allowedAxioms.contains a then
        out := out.push (report "axiom" a.toString)
    if info.isUnsafe then
      out := out.push (report "unsafe" "")
    if let some impl := Compiler.getImplementedBy? env n then
      -- `partial def f` is implemented by its own `f._unsafe_rec`; that is still `f` as written.
      unless impl == n ++ `_unsafe_rec do
        out := out.push (report "implemented_by" impl.toString)
    if isExtern env n && (modelOf? env n).isNone then
      -- Says so when the declaration names a function of the library and is not that function.
      let claimed := (externName? env n).filter (ofLibrary env)
      out := out.push (report "extern" (claimed.map (·.toString) |>.getD ""))
    if hasInitAttr env n then
      out := out.push (report "init" "")
    -- One that is `@[implemented_by]` has no code of its own either, and is reported above.
    if (getExportNameFor? env n).isSome && (IR.findEnvDecl env n).isNone
        && (Compiler.getImplementedBy? env n).isNone then
      out := out.push (report "export" (← (withoutCode env info).run'))
  return out

def finish (fields : List (String × Json)) : IO Unit := do
  let base : List (String × Json) := [("inlean", num formatVersion), ("lean", Json.str Lean.versionString)]
  IO.println (Json.mkObj (base ++ fields)).compress

end Inlean

open Inlean in
unsafe def main (args : List String) : IO UInt32 := do
  let [path] := args
    | IO.eprintln "usage: lean --run Driver.lean <snippet.lean>"; return 2
  let input ← IO.FS.readFile path
  enableInitializersExecution
  let env? ← runFrontend input {} path `Inlean.Snippet (jsonOutput := true)
  let some env := env?
    | finish [("ok", Json.bool false)]; return 0
  let exported := exportedDecls env
  let bound := boundDecls env
  -- The declarations whose signatures the Rust side has to convert values for.
  let signed := exported.map (·.1) ++ bound
  let coreCtx : Core.Context := { fileName := path, fileMap := FileMap.ofString input }
  let coreState : Core.State := { env }
  let ((exports, bounds, held, types, adapters, opaques, bad, env), _) ← (do
      let exports ← (exported.mapM fun (d, e) => exportJson d e).run'
      let held ← (heldIn env).run'
      let bounds ← (bound.mapM fun d => exportJson d d.name (modelOf? env d.name)).run'
      let (types, adapters, opaques) ← (do
        let names ← signed.foldlM (fun acc d => signatureTypes d acc) #[]
        let maps ← signatureMaps signed names
        let opaques ← signatureOpaques signed names
        let adapters ← maps.mapIdxM fun i ty => mkAdapter i ty
        return (← names.mapM typeDefJson, adapters, opaques) : MetaM _).run'
      -- Before the adapters' declarations exist: the policy is about what the user wrote.
      let bad ← violations
      pure (exports, bounds, held, types, adapters, opaques, bad, ← getEnv) : CoreM _).toIO coreCtx coreState
  let roots := exported.map (·.1.name) ++ adapters.flatMap (·.2)
  let (decls, missing) := closure env roots
  finish [
    ("ok", Json.bool true),
    ("exports", Json.arr exports),
    ("bound", Json.arr bounds),
    ("held", Json.arr held),
    ("inspected", Json.arr (inspected env roots)),
    ("types", Json.arr types),
    ("adapters", Json.arr (adapters.map (·.1))),
    ("opaques", Json.arr (opaques.map fun n => Json.str n.toString)),
    ("decls", Json.arr (decls.map declJson)),
    ("missing", Json.arr (missing.map fun n => Json.str n.toString)),
    ("violations", Json.arr bad)]
  return 0

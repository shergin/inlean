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
  | .forallE .. => return Json.mkObj [("kind", "fun")]
  | _ => return Json.mkObj [("kind", "other")]

def exportJson (d : IR.Decl) (exportName : Name) : MetaM Json := do
  let info ← getConstInfo d.name
  forallBoundedTelescope info.type (some d.params.size) (whnfType := true) fun xs ret => do
    let ps ← xs.mapM fun x => do
      let ld ← x.fvarId!.getDecl
      return Json.mkObj [
        ("name", Json.str ld.userName.toString),
        ("type", ← typeJson ld.type),
        ("pp", Json.str (toString (← ppExpr ld.type)))]
    let doc := (← findDocString? (← getEnv) d.name).getD ""
    let range := (← findDeclarationRanges? d.name).map (·.selectionRange)
    let (pos, endPos) := match range with
      | some r => (r.pos, r.endPos)
      | none => (⟨0, 0⟩, ⟨0, 0⟩)
    return Json.mkObj [
      ("line", num pos.line), ("col", num pos.column),
      ("endLine", num endPos.line), ("endCol", num endPos.column),
      ("decl", Json.str d.name.toString),
      ("sym", Json.str (symOf d.name)),
      ("export", Json.str exportName.toString),
      ("params", Json.arr ps),
      ("ret", ← typeJson ret),
      ("retPp", Json.str (toString (← ppExpr ret))),
      ("doc", Json.str doc)]

/--
The inductive types of the snippet that occur in `ty`, added to `acc`, with the types their
constructors' fields use. Only types without indices whose parameters are all types are
collected: those can be given a Rust definition.
-/
partial def collectTypes (ty : Expr) (acc : Array Name) : MetaM (Array Name) := do
  let ty ← whnfR ty
  if ← isProp ty then return acc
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
  return Json.mkObj [
    ("name", Json.str n.toString),
    ("ir", tyJson ir),
    ("structure", Json.bool (isStructure (← getEnv) n)),
    ("params", ← forallBoundedTelescope iv.type (some iv.numParams) fun ps _ =>
      Json.arr <$> ps.mapM fun p => do return Json.str (← p.fvarId!.getDecl).userName.toString),
    ("trivial", match trivial with | some t => num t.fieldIdx | none => Json.null),
    ("doc", Json.str ((← findDocString? (← getEnv) n).getD "")),
    ("ctors", Json.arr ctors)]

/-- The types of the snippet that the signature of `d` mentions, added to `acc`. -/
def signatureTypes (d : IR.Decl) (acc : Array Name) : MetaM (Array Name) := do
  let info ← getConstInfo d.name
  forallBoundedTelescope info.type (some d.params.size) (whnfType := true) fun xs ret => do
    let acc ← xs.foldlM (fun acc x => do collectTypes (← inferType x) acc) acc
    collectTypes ret acc

/-- The `Std.HashMap` and `Std.HashSet` types that occur in `ty`, added to `acc`. -/
partial def collectMaps (ty : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
  let ty ← whnfR ty
  if ← isProp ty then return acc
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
    let info ← getConstInfo d.name
    acc ← forallBoundedTelescope info.type (some d.params.size) (whnfType := true) fun xs ret => do
      let acc ← xs.foldlM (fun acc x => do collectMaps (← inferType x) acc) acc
      collectMaps ret acc
  for n in names do
    let .inductInfo iv ← getConstInfo n | continue
    for c in iv.ctors do
      acc ← forallTelescope (← getConstInfo c).type fun xs _ =>
        xs.foldlM (fun acc x => do collectMaps (← inferType x) acc) acc
  return acc

/--
The opaque types of the snippet that occur in `ty`, added to `acc`: the constants declared as
`opaque Name : Type`. Lean has no way to look inside a value of such a type or to make one, so
compiled code only passes it on, shares it and gives it up. That is what lets the Rust side
keep a value of a type of its own in the object.
-/
partial def collectOpaques (ty : Expr) (acc : Array Name) : MetaM (Array Name) := do
  let ty ← whnfR ty
  if ← isProp ty then return acc
  let mut acc := acc
  if let .const n _ := ty then
    let env ← getEnv
    if (env.getModuleIdxFor? n).isNone && !acc.contains n then
      if let some (.opaqueInfo v) := env.find? n then
        if (← whnf v.type) == mkSort Level.one then
          acc := acc.push n
  for a in ty.getAppArgs do
    if ← isType a then acc ← collectOpaques a acc
  return acc

/-- The opaque types in the signature of `d` and in the fields of the types `names`. -/
def signatureOpaques (exported : Array IR.Decl) (names : Array Name) : MetaM (Array Name) := do
  let mut acc := #[]
  for d in exported do
    let info ← getConstInfo d.name
    acc ← forallBoundedTelescope info.type (some d.params.size) (whnfType := true) fun xs ret => do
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

/-- Axioms a build may depend on. Everything else, `sorryAx` included, fails it. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/--
Declarations of the snippet that break the trust policy:

* `sorry`, an axiom outside `allowedAxioms` (so also `native_decide`, which trusts the compiler),
* `unsafe`, `@[implemented_by]`, `@[extern]` and `@[init]`, where what runs is not what the
  proofs are about, or is not Lean at all.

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
    if isExtern env n then
      out := out.push (report "extern" "")
    if hasInitAttr env n then
      out := out.push (report "init" "")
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
  let coreCtx : Core.Context := { fileName := path, fileMap := FileMap.ofString input }
  let coreState : Core.State := { env }
  let ((exports, types, adapters, opaques, bad, env), _) ← (do
      let exports ← (exported.mapM fun (d, e) => exportJson d e).run'
      let (types, adapters, opaques) ← (do
        let names ← exported.foldlM (fun acc (d, _) => signatureTypes d acc) #[]
        let maps ← signatureMaps (exported.map (·.1)) names
        let opaques ← signatureOpaques (exported.map (·.1)) names
        let adapters ← maps.mapIdxM fun i ty => mkAdapter i ty
        return (← names.mapM typeDefJson, adapters, opaques) : MetaM _).run'
      -- Before the adapters' declarations exist: the policy is about what the user wrote.
      let bad ← violations
      pure (exports, types, adapters, opaques, bad, ← getEnv) : CoreM _).toIO coreCtx coreState
  let roots := exported.map (·.1.name) ++ adapters.flatMap (·.2)
  let (decls, missing) := closure env roots
  finish [
    ("ok", Json.bool true),
    ("exports", Json.arr exports),
    ("types", Json.arr types),
    ("adapters", Json.arr (adapters.map (·.1))),
    ("opaques", Json.arr (opaques.map fun n => Json.str n.toString)),
    ("decls", Json.arr (decls.map declJson)),
    ("missing", Json.arr (missing.map fun n => Json.str n.toString)),
    ("violations", Json.arr bad)]
  return 0

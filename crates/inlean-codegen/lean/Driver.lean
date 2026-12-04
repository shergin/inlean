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
partial def typeJson (ty : Expr) : MetaM Json := do
  let ty ← whnfR ty
  if ← isProp ty then
    return Json.mkObj [("kind", "proof")]
  match ty.getAppFn with
  | .const n _ =>
    let args ← ty.getAppArgs.mapM fun a => do
      if ← isType a then typeJson a else pure (Json.mkObj [("kind", "term")])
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
  let (decls, missing) := closure env (exported.map (·.1.name))
  let coreCtx : Core.Context := { fileName := path, fileMap := FileMap.ofString input }
  let coreState : Core.State := { env }
  let ((exports, bad), _) ← (do
      let exports ← (exported.mapM fun (d, e) => exportJson d e).run'
      let bad ← violations
      pure (exports, bad) : CoreM _).toIO coreCtx coreState
  finish [
    ("ok", Json.bool true),
    ("exports", Json.arr exports),
    ("decls", Json.arr (decls.map declJson)),
    ("missing", Json.arr (missing.map fun n => Json.str n.toString)),
    ("violations", Json.arr bad)]
  return 0

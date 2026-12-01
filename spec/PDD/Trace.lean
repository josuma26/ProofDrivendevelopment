import Lean
/-!
# PDD.Trace — linking Lean specs to design-doc requirements

* `@[req "doc#R1"]` on a `def … : Prop` marks it as the formal statement of requirement `R1`
  extracted from `design/doc.md` (see `design/doc.reqs.md`).
* `@[req]` on a predicate `def P : α → … → Prop` marks a formal *definition/assumption*
  (e.g. "the list is sorted"); it needs approval but no proof.
* A requirement is *proven* when some theorem's type is exactly that `Prop` constant and the
  theorem (transitively) uses no `sorryAx`.
* `#pdd_report "path.json"` prints a coverage table and writes it as JSON for `tools/pdd`.
-/
namespace PDD
open Lean Elab Command Meta

/-- Persistent table: spec declaration ↦ requirement id. -/
initialize reqExt : SimplePersistentEnvExtension (Name × String) (Array (Name × String)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
  }

syntax (name := req) "req " str : attr

initialize registerBuiltinAttribute {
  name := `req
  descr := "Marks a Prop definition as the formal statement of a design requirement, e.g. @[req \"factorial#R2\"]"
  add := fun decl stx _ => do
    let some id := stx[1].isStrLit? | throwError "usage: @[req \"doc#Rn\"]"
    let info ← getConstInfo decl
    let ok ← MetaM.run' <| forallTelescope info.type fun _ body => pure body.isProp
    unless ok do
      throwError "@[req] expects a definition of type Prop (obligation) or `… → Prop` (predicate)"
    modifyEnv (reqExt.addEntry · (decl, id))
}

/-- All `(specDecl, reqId)` pairs visible in the environment. -/
def allReqs (env : Environment) : Array (Name × String) :=
  reqExt.getState env

structure ReqStatus where
  req : String
  spec : Name
  /-- docstring: plain-English back-translation, shown to the user for approval -/
  doc : String
  /-- pretty-printed Lean statement (fully elaborated), the thing being approved -/
  statement : String
  /-- "obligation" (a Prop to prove) or "predicate" (definition/assumption, nothing to prove) -/
  kind : String
  /-- the spec-level definitions the statement depends on (transitively, modules under `Spec`),
  pretty-printed; part of the approval hash so that changing e.g. a step relation invalidates
  approvals of invariants about it -/
  deps : String
  proofs : Array Name
  proven : Bool
  deriving ToJson

def usesSorry (n : Name) : CommandElabM Bool := do
  let axs ← liftCoreM (collectAxioms n)
  return axs.contains ``sorryAx

/-- Definitions from `Spec.*` modules that `n` uses, transitively (excluding `n`), sorted by name.
Extracted code (`Gen.*`) and the framework (`PDD.*`) are not included: code changes are checked by
proofs, and the framework is reviewed separately. -/
def specDeps (env : Environment) (n : Name) : Array Name := Id.run do
  let inSpec (c : Name) : Bool :=
    match env.getModuleIdxFor? c with
    | some idx => (env.header.moduleNames[idx.toNat]!).getRoot == `Spec
    | none => false
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := #[n]
  let mut out : Array Name := #[]
  while h : 0 < todo.size do
    let c := todo[todo.size - 1]
    todo := todo.pop
    let some ci := env.find? c | continue
    for d in (ci.value?.map (·.getUsedConstants)).getD #[] do
      if !seen.contains d && inSpec d && d != n then
        seen := seen.insert d
        out := out.push d
        todo := todo.push d
  return out.qsort (·.toString < ·.toString)

def computeReport : CommandElabM (Array ReqStatus) := do
  let env ← getEnv
  let reqs := allReqs env
  let specs : Std.HashSet Name := reqs.foldl (fun s (n, _) => s.insert n) {}
  -- index theorems by the spec constant they prove
  let mut byspec : Std.HashMap Name (Array Name) := {}
  for (n, ci) in env.constants.toList do
    if let .thmInfo t := ci then
      if let .const s _ := t.type then
        if specs.contains s then
          byspec := byspec.insert s ((byspec.getD s #[]).push n)
  let mut out := #[]
  for (s, r) in reqs do
    let ps := byspec.getD s #[]
    let mut ok := false
    for p in ps do
      if !(← usesSorry p) then ok := true
    let doc := (← findDocString? env s).getD ""
    let stmt ← match env.find? s with
      | some (.defnInfo d) => liftTermElabM do
          return toString (← withOptions (pp.fieldNotation.set · false) (ppExpr d.value))
      | _ => pure ""
    let isPred := match env.find? s with
      | some ci => ci.type.isForall
      | none => false
    let mut deps : Array String := #[]
    for d in specDeps env s do
      if let some (.defnInfo dd) := env.find? d then
        let v ← liftTermElabM do
          return toString (← withOptions (pp.fieldNotation.set · false) (ppExpr dd.value))
        deps := deps.push s!"{d} := {v}"
    out := out.push { req := r, spec := s, doc, statement := stmt,
                      kind := if isPred then "predicate" else "obligation", proofs := ps, proven := ok,
                      deps := "\n".intercalate deps.toList }
  return out.qsort (·.req < ·.req)

elab "#pdd_report" path:(str)? : command => do
  let rs ← computeReport
  let lines := rs.map fun r =>
    s!"{if r.kind == "predicate" then "≡" else if r.proven then "✔" else if r.proofs.isEmpty then "✖" else "⚠"} {r.req}  {r.spec}  [{", ".intercalate (r.proofs.toList.map toString)}]"
  logInfo m!"PDD requirement coverage:\n{"\n".intercalate lines.toList}"
  if let some p := path then
    IO.FS.writeFile p.getString (toJson rs).pretty

end PDD

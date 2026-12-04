import PDD.LTS
import PDD.Live
import PDD.Trace
/-!
# PDD.LTSExec — `#pdd_explore`: falsify protocol requirements by state-space search

`#pdd_explore Spec.X.Rn` unfolds the requirement (and its doc's `@[req]` definitions) to
`LTS.Invariant (E.toLTS) P` or `LTS.DeadlockFree (E.toLTS) final` for a concrete
`E : ExecLTS S A`, runs breadth-first search, and logs either a counterexample trace
("Found a counter-example!") or "Unable to find a counter-example (exhaustive | bounded …)".
`tools/pdd falsify` uses it for every obligation whose statement mentions `PDD.LTS.`.
Needs `BEq S`, `Hashable S`, `Repr S`, `Repr A`, and decidable `P` / `final`.
-/
namespace PDD
open Lean Elab Command Meta

/-- Registry: relational system constructor ↦ executable sample constructor (same parameters).
`@[pdd_explore_model Spec.X.system] def sample … : ExecLTS S A` declares a finite sample of an
infinite system for exploration; the doc must also state (and prove) a `SubsystemOf` requirement. -/
initialize sampleExt : SimplePersistentEnvExtension (Name × Name) (Array (Name × Name)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun xss => xss.foldl (· ++ ·) #[] }

/-- Registry of finite value lists `@[pdd_values] def xs : List T`: binders `∀ x : T` of an
explored requirement range over `xs` (small scope for non-numeric parameters). -/
initialize valuesExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun xss => xss.foldl (· ++ ·) #[] }

syntax (name := pdd_values) "pdd_values" : attr
initialize registerBuiltinAttribute {
  «name» := `pdd_values
  descr := "Registers a finite list of representative values `List T` used by #pdd_explore for binders of type T"
  add := fun decl _ _ => modifyEnv (valuesExt.addEntry · decl)
}

syntax (name := pdd_explore_model) "pdd_explore_model " ident : attr
initialize registerBuiltinAttribute {
  «name» := `pdd_explore_model
  descr := "Registers a finite executable sample `ExecLTS` for a relational system: @[pdd_explore_model Spec.X.system]"
  add := fun decl stx _ => do
    let sys ← realizeGlobalConstNoOverloadWithInfo stx[1]
    modifyEnv (sampleExt.addEntry · (sys, decl))
}

/-- The rendered result (a `String` expression) of exploring an LTS requirement:
`Invariant`, `DeadlockFree` (state search) or `LeadsTo` (fair-lasso search). -/
private def exploreExpr (stmt : Expr) (maxStates : Nat) : MetaM Expr := do
  let stmt ← whnfR stmt
  let fn := stmt.getAppFn
  let args := stmt.getAppArgs
  let getExec (m : Expr) : MetaM Expr := do
    let m ← whnfR m
    if m.isAppOfArity ``ExecLTS.toLTS 3 then return m.appArg!
    -- a relational system with a registered finite sample (same arguments)
    if let .const c _ := m.getAppFn then
      for (sys, smp) in sampleExt.getState (← getEnv) do
        if sys == c then return mkAppN (mkConst smp) m.getAppArgs
    throwError "#pdd_explore: the system must be `E.toLTS` for an executable `E : ExecLTS S A`, or have a `@[pdd_explore_model]` sample, got{indentExpr m}"
  if fn.isConstOf ``LTS.Invariant && args.size == 4 then
    let E ← getExec args[2]!
    let bad ← mkAppOptM ``ExecLTS.violates #[args[0]!, args[3]!, none]
    let res ← mkAppOptM ``ExecLTS.explore #[none, none, none, none, E, bad, toExpr maxStates]
    mkAppM ``ExecLTS.ExploreResult.render #[res]
  else if fn.isConstOf ``LTS.DeadlockFree && args.size == 4 then
    let E ← getExec args[2]!
    let bad ← mkAppOptM ``ExecLTS.stuck #[none, none, E, args[3]!, none]
    let res ← mkAppOptM ``ExecLTS.explore #[none, none, none, none, E, bad, toExpr maxStates]
    mkAppM ``ExecLTS.ExploreResult.render #[res]
  else if fn.isConstOf ``LTS.LeadsTo && args.size == 6 then
    let E ← getExec args[2]!
    let P ← mkAppOptM ``ExecLTS.holds #[args[0]!, args[4]!, none]
    let Q ← mkAppOptM ``ExecLTS.holds #[args[0]!, args[5]!, none]
    let res ← mkAppOptM ``ExecLTS.fairLasso #[none, none, none, none, none, E, args[3]!, P, Q, toExpr maxStates]
    mkAppM ``ExecLTS.LassoResult.render #[res]
  else
    throwError "#pdd_explore: expected `LTS.Invariant`, `LTS.DeadlockFree` or `LTS.LeadsTo` over `E.toLTS`, got{indentExpr stmt}"

unsafe def evalStr (e : Expr) : TermElabM String := Meta.evalExpr String (mkConst ``String) e

unsafe def evalBool (e : Expr) : TermElabM Bool := do
  let d ← mkDecide e
  Meta.evalExpr Bool (mkConst ``Bool) d

/-- The elements of a registered value list for type `ty`, if any. -/
def valuesFor (ty : Expr) : MetaM (Option (Array Expr)) := do
  for d in valuesExt.getState (← getEnv) do
    let dty ← inferType (mkConst d)
    if dty.isAppOfArity ``List 1 then
      if ← isDefEq dty.appArg! ty then
        let mut out := #[]
        let mut e ← whnfD (mkConst d)
        while e.isAppOfArity ``List.cons 3 do
          out := out.push e.appFn!.appArg!
          e ← whnfD e.appArg!
        return some out
  return none

/-- Instances to explore: closed statements as-is; leading binders `∀ x : ℕ` range over small
values and binders of a type with a `@[pdd_values]` list over that list (the small-scope
hypothesis: most protocol bugs show up on small instances). Hypotheses after the binders are
evaluated and failing instances skipped. -/
unsafe def instances (stmt : Expr) (maxN : Nat) : TermElabM (Array (String × Expr)) := do
  let stmt ← whnfR stmt
  let mut names : Array Name := #[]
  let mut domains : Array (Option (Array Expr)) := #[]   -- none = ℕ
  let mut body := stmt
  -- a binder (not a hypothesis) is a `∀` whose body mentions the bound variable
  while body.isForall && body.bindingBody!.hasLooseBVar 0 do
    let ty := body.bindingDomain!
    if ty.hasLooseBVars then
      throwError "#pdd_explore: binder types may not depend on earlier binders, got{indentExpr ty}"
    if ← isDefEq ty (mkConst ``Nat) then domains := domains.push none
    else
      match ← valuesFor ty with
      | some vs => domains := domains.push (some vs)
      | none => throwError "#pdd_explore: no values for binders of type{indentExpr ty}\nregister some with `@[pdd_values] def … : List _`"
    names := names.push body.bindingName!
    body := body.bindingBody!
  if names.isEmpty then return #[("", stmt)]
  let nNat := (domains.filter (·.isNone)).size
  let per := if domains.size == 1 then maxN else if domains.size == 2 then 4
    else if domains.size == 3 then 2 else 1
  let _ := nNat
  let mut combos : Array (List (String × Expr)) := #[[]]
  for dom in domains do
    let choices : Array (String × Expr) := match dom with
      | none => (List.range (per + 1)).toArray.map fun k => (toString k, toExpr k)
      | some vs => vs.mapIdx fun i v => (s!"#{i}", v)
    combos := combos.flatMap fun c => choices.map (c ++ [·])
  let mut out := #[]
  for c in combos do
    let mut e := (body.instantiateRev (c.toArray.map (·.2))).headBeta
    let mut ok := true
    while e.isArrow && ok do
      if ← evalBool e.bindingDomain! then e := e.bindingBody! else ok := false
    if ok then
      let label := ", ".intercalate ((names.toList.zip c).map fun (n, (l, _)) => s!"{n} = {l}")
      out := out.push (label, e)
  return out

syntax (name := pddExplore) "#pdd_explore " ident (num)? : command
elab_rules : command
  | `(#pdd_explore $s $[$n]?) => do
    let spec ← liftCoreM <| realizeGlobalConstNoOverload s
    let maxStates := (n.map (·.getNat)).getD 100000
    let (msgs, bad) ← liftTermElabM do
      let some (.defnInfo d) := (← getEnv).find? spec | throwError "{spec} is not a definition"
      -- only the statement itself is unfolded: named predicates inside it stay folded so their
      -- `Decidable` instances are found
      let stmt := d.value
      let mut msgs := #[]
      for (label, inst) in ← unsafe instances stmt 6 do
        let str ← exploreExpr inst maxStates
        let m ← unsafe evalStr str
        let m := if label.isEmpty then m else s!"[{label}] {m}"
        if m.contains "Found a counter-example" then return (#[m], true)
        msgs := msgs.push m
      return (msgs, false)
    let msg := "\n".intercalate msgs.toList
    if bad then logError msg
    else if msgs.isEmpty then logError "#pdd_explore: no instance satisfied the hypotheses"
    else logInfo msg

end PDD

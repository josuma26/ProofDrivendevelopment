import PDD.LTS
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

/-- Build the `bad` predicate and the system for an LTS requirement. -/
private def exploreExpr (stmt : Expr) (maxStates : Nat) : MetaM Expr := do
  let stmt ← whnfR stmt
  let fn := stmt.getAppFn
  let args := stmt.getAppArgs
  let getExec (m : Expr) : MetaM Expr := do
    let m ← whnfR m
    unless m.isAppOfArity ``ExecLTS.toLTS 3 do
      throwError "#pdd_explore: the system must be `E.toLTS` for an executable `E : ExecLTS S A`, got{indentExpr m}"
    return m.appArg!
  if fn.isConstOf ``LTS.Invariant && args.size == 4 then
    let E ← getExec args[2]!
    let bad ← mkAppOptM ``ExecLTS.violates #[args[0]!, args[3]!, none]
    mkAppOptM ``ExecLTS.explore #[none, none, none, none, E, bad, toExpr maxStates]
  else if fn.isConstOf ``LTS.DeadlockFree && args.size == 4 then
    let E ← getExec args[2]!
    let bad ← mkAppOptM ``ExecLTS.stuck #[none, none, E, args[3]!, none]
    mkAppOptM ``ExecLTS.explore #[none, none, none, none, E, bad, toExpr maxStates]
  else
    throwError "#pdd_explore: expected `LTS.Invariant (E.toLTS) P` or `LTS.DeadlockFree (E.toLTS) final`, got{indentExpr stmt}"

unsafe def evalStr (e : Expr) : TermElabM String := Meta.evalExpr String (mkConst ``String) e

unsafe def evalBool (e : Expr) : TermElabM Bool := do
  let d ← mkDecide e
  Meta.evalExpr Bool (mkConst ``Bool) d

/-- Instances to explore: closed statements as-is; `∀ n : ℕ, H₁ → … → body` is instantiated
with `n = 0 … maxN`, keeping the values whose (decidable) hypotheses hold — the small-scope
hypothesis: most protocol bugs show up on small instances. -/
unsafe def instances (stmt : Expr) (maxN : Nat) : TermElabM (Array (String × Expr)) := do
  let stmt ← whnfR stmt
  match stmt with
  | .forallE _ ty body _ =>
    unless ← isDefEq ty (mkConst ``Nat) do
      throwError "#pdd_explore: can only instantiate `∀ n : ℕ`, got a binder of type{indentExpr ty}"
    let mut out := #[]
    for k in [0:maxN + 1] do
      let mut e := (body.instantiate1 (toExpr k)).headBeta
      let mut ok := true
      while e.isArrow && ok do
        let h := e.bindingDomain!
        if ← evalBool h then e := e.bindingBody! else ok := false
      if ok then out := out.push (s!"n = {k}", e)
    return out
  | _ => return #[("", stmt)]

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
        let res ← exploreExpr inst maxStates
        let str ← mkAppM ``ExecLTS.ExploreResult.render #[res]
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

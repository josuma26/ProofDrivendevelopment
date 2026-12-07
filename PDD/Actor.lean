import Lean
import PDD.LTS
/-!
# PDD.Actor — `#pdd_actor ns`: the transition system of extracted code, for any language

An *actor* is code that reacts to one message at a time: in namespace `ns`, a function
`step (s : S) (m : A)` and an initial state `init` (or `INIT`). Every translator lands such code in
Lean (pdd-ml from OCaml, pdd-ts from TypeScript, Aeneas from Rust); this command builds, from the
code itself:

* `ns.exec : PDD.ExecLTS S A` — explored by `#pdd_explore` / `tools/pdd falsify`;
* `ns.system : PDD.LTS S A := exec.toLTS` — what specs state invariants of;
* `ns.system_init`, `ns.system_step` — the system read off the code (proven), so a proof about
  `system` is a proof about `step`.

`step` may return `S` (every message accepted), `Option S` (`none`: refused; TypeScript
`S | undefined`), a `Result S` or `Result (Option S)` (Aeneas: a panic or `None` refuses the
message). `init` may be an `S` or a `Result S`, and may take settings (`init (cap : Usize) …`):
then `exec`, `system` and the two theorems take the same settings. The messages: `ns.msgs` when
defined (`S → List A` or `List A`: what the environment may send), otherwise every value of `A`
when it has finitely many (constructors whose arguments are `Bool`, `Unit` or such enumerations),
with `ns.allMsgs_complete` proven. Otherwise (a message carries data) there is no `exec`: `system`
is the code's step relation over every message; a spec composes it with its environment (who may
send what, e.g. an attacker; see examples/robot) and explores a finite sample.
-/
open Lean Elab Command Meta

namespace PDD.Actor

/-- The pairs the executable system offers are exactly the accepted messages and their results. -/
theorem mem_next {S A : Type} (msgs : List A) (f : A → Option S) (m : A) (t : S) :
    (m, t) ∈ msgs.filterMap (fun m => (f m).map fun t => (m, t)) ↔ m ∈ msgs ∧ f m = some t := by
  simp only [List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨m', h, t', hs, rfl, rfl⟩; exact ⟨h, hs⟩
  · rintro ⟨h, hs⟩; exact ⟨m, h, t, hs, rfl, rfl⟩

private def isResult (e : Expr) : Bool :=
  match e.getAppFn with
  | .const n _ => n.getString! == "Result" && e.getAppNumArgs == 1
  | _ => false

private def isOption (e : Expr) : Bool := e.isAppOfArity ``Option 1

/-- Lean terms for every value of `ty`, when it has finitely many (flat enumerations). -/
partial def enumValues (ty : Expr) (depth : Nat := 0) : MetaM (Option (List String)) := do
  if depth > 3 then return none
  let ty ← whnfR ty
  if ty.isConstOf ``Bool then return some ["true", "false"]
  if ty.isConstOf ``Unit || ty.isConstOf ``PUnit then return some ["()"]
  let .const n _ := ty | return none
  let some (.inductInfo iv) := (← getEnv).find? n | return none
  if iv.numParams != 0 || iv.numIndices != 0 || iv.isRec then return none
  let mut out : List String := []
  for c in iv.ctors do
    let some (.ctorInfo ci) := (← getEnv).find? c | return none
    let argTys ← forallTelescope ci.type fun xs _ => xs.toList.mapM fun x => inferType x
    let mut combos : List (List String) := [[]]
    for a in argTys do
      let some vs ← enumValues a (depth + 1) | return none
      combos := combos.flatMap fun pre => vs.map fun v => pre ++ [v]
    out := out ++ combos.map fun args => if args.isEmpty then s!"{c}" else s!"({c} {" ".intercalate args})"
  return some out

/-- `cases` script proving every value of an enumeration is in a list. -/
private def completeness (msgTy : Expr) : MetaM (Option String) := do
  let .const n _ ← whnfR msgTy | return none
  let some (.inductInfo iv) := (← getEnv).find? n | return none
  let mut arms : List String := []
  for c in iv.ctors do
    let some (.ctorInfo ci) := (← getEnv).find? c | return none
    let xs := (List.range ci.numFields).map fun i => s!"a{i}"
    arms := arms ++ [s!"  | {c}{String.join (xs.map (" " ++ ·))} => by {String.join (xs.map fun x => s!"cases {x} <;> ")}simp [allMsgs]"]
  return some ("\n".intercalate arms)

private def find? (ns : Name) (names : List String) : CommandElabM (Option Name) := do
  let env ← getEnv
  return names.findSome? fun s => let n := ns ++ Name.mkSimple s; if env.contains n then some n else none

/-- The command text generated for actor namespace `ns`. -/
def actorText (ns : Name) : CommandElabM String := do
  let some step ← find? ns ["step"] | throwError "{ns}.step not found (an actor defines step and init)"
  let some init ← find? ns ["init", "INIT", "initial"] | throwError "{ns}.init not found (an actor defines step and init)"
  let msgsDef ← find? ns ["msgs"]
  liftTermElabM do
    -- `init` may take settings (a capacity, a limit): then the system is a family over them
    let iInfo ← getConstInfo init
    let (params, args, iTy) ← forallTelescope iInfo.type fun ys body => do
      let mut ps : List String := []
      let mut as : List String := []
      for y in ys do
        let d ← y.fvarId!.getDecl
        ps := ps ++ [s!"({d.userName} : {← ppExpr d.type})"]
        as := as ++ [toString d.userName]
      if body.hasLooseBVars || ys.any (fun y => body.containsFVar y.fvarId!) then
        throwError "{init}: the type of the initial state may not depend on its settings"
      return (" ".intercalate ps, " ".intercalate as, body)
    let initApp := if args.isEmpty then s!"{init}" else s!"({init} {args})"
    let sysApp := if args.isEmpty then "system" else s!"(system {args})"
    let execApp := if args.isEmpty then "exec" else s!"(exec {args})"
    let pBind := if params.isEmpty then "" else params ++ " "
    let info ← getConstInfo step
    forallTelescope info.type fun xs ret => do
      unless xs.size == 2 do throwError "{step} takes a state and a message (it takes {xs.size} arguments)"
      let sTy ← inferType xs[0]!
      let aTy ← inferType xs[1]!
      let S := toString (← ppExpr sTy)
      let A := toString (← ppExpr aTy)
      -- the step as an Option, and the readable step relation
      let (stepOpt, stepRel, stepProof) ←
        if ← isDefEq ret sTy then
          pure (s!"some ({step} s m)", s!"{step} s m = t", "simp")
        else if isOption ret then
          pure (s!"{step} s m", s!"{step} s m = some t", "exact Iff.rfl")
        else if isResult ret && isOption ret.appArg! then
          -- Rust `-> Option<S>` through Aeneas: a panic or `None` refuses the message
          pure (s!"PDD.Actor.rsStepOpt ({step} s m)",
                s!"{step} s m = Aeneas.Std.Result.ok (some t)", s!"exact PDD.Actor.aeneas_step_opt ({step} s m) t")
        else if isResult ret then
          pure (s!"PDD.Actor.rsStep ({step} s m)",
                s!"{step} s m = Aeneas.Std.Result.ok t", s!"exact PDD.Actor.aeneas_step ({step} s m) t")
        else throwError "{step} returns {← ppExpr ret}: expected the state, an Option of it, or a Result of it"
      let (initList, initProp, initProof) ←
        if ← isDefEq iTy sTy then pure (s!"[{initApp}]", s!"s = {initApp}", "simp [exec]")
        else if isResult iTy then
          pure (s!"PDD.Actor.rsInit {initApp}", s!"{initApp} = Aeneas.Std.Result.ok s",
                s!"exact PDD.Actor.aeneas_init {initApp} s")
        else throwError "{init} has type {← ppExpr iTy}: expected the state or a Result of it"
      -- the messages: `msgs`, or every value of a finite message type, or (neither) any message
      let msgs? ← match msgsDef with
        | some md => do
          let mTy ← inferType (← mkConstWithLevelParams md)
          pure (some ("", if mTy.isForall then s!"{md} s" else s!"{md}"))
        | none => do
          match ← enumValues aTy with
          | none => pure none
          | some vs =>
            let some arms ← completeness aTy | throwError "cannot enumerate {A}"
            pure (some (s!"/-- Every message (generated: `{A}` has finitely many values). -/\n\
                   def allMsgs : List {A} := [{", ".intercalate vs}]\n\n\
                   theorem allMsgs_complete : ∀ m : {A}, m ∈ allMsgs\n{arms}\n\n", "allMsgs"))
      match msgs? with
      | some (pre, msgsOf) =>
        return s!"namespace {ns}\n\n{pre}\
/-- The code's transition system, executable: explored by `#pdd_explore` (generated by `#pdd_actor`). -/\n\
def exec {pBind}: PDD.ExecLTS ({S}) ({A}) where\n  init := {initList}\n  \
next := fun s => ({msgsOf}).filterMap fun m => ({stepOpt}).map fun t => (m, t)\n\n\
/-- The code's transition system: what specs about this actor state invariants of. -/\n\
def system {pBind}: PDD.LTS ({S}) ({A}) := {execApp}.toLTS\n\n\
theorem system_init {pBind}(s : {S}) : {sysApp}.init s ↔ {initProp} := by\n  show s ∈ {execApp}.init ↔ _\n  {initProof}\n\n\
theorem system_step {pBind}(s t : {S}) (m : {A}) : {sysApp}.step s m t ↔ m ∈ {msgsOf} ∧ {stepRel} := by\n  \
show (m, t) ∈ {execApp}.next s ↔ _\n  \
exact (PDD.Actor.mem_next _ (fun m => {stepOpt}) m t).trans (and_congr Iff.rfl (by {stepProof}))\n\nend {ns}\n"
      | none =>
        -- infinitely many messages and no `msgs`: the system is the code's relation (not executable;
        -- a spec explores a finite sample of it, or an environment restricts it)
        return s!"namespace {ns}\n\n\
/-- The code's transition system: any message, as `{step}` handles it (generated by `#pdd_actor`;\n\
`{A}` has infinitely many values, so it is not executable: define `msgs` for that). -/\n\
def system {pBind}: PDD.LTS ({S}) ({A}) where\n  init s := {initProp}\n  step s m t := {stepRel}\n\n\
theorem system_init {pBind}(s : {S}) : {sysApp}.init s ↔ {initProp} := Iff.rfl\n\n\
theorem system_step {pBind}(s t : {S}) (m : {A}) : {sysApp}.step s m t ↔ {stepRel} := Iff.rfl\n\nend {ns}\n"

/-- `#pdd_actor ns`: build `ns.exec`, `ns.system`, `ns.system_init`, `ns.system_step` from the
actor code in `ns` (see the module doc). `#pdd_actor? ns` shows the generated text instead. -/
elab "#pdd_actor " ns:ident : command => do
  let text ← actorText ns.getId
  let ictx := Parser.mkInputContext text "<pdd_actor>"
  let mut ps : Parser.ModuleParserState := {}
  repeat
    let pmctx : Parser.ParserModuleContext :=
      { env := ← getEnv, options := ← getOptions, currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls }
    let (cmd, ps', log) := Parser.parseCommand ictx pmctx ps {}
    ps := ps'
    if log.hasErrors then
      for m in log.toList do logMessage m
      throwError "#pdd_actor: the generated text does not parse:\n{text}"
    if Parser.isTerminalCommand cmd then break
    withRef ns (elabCommand cmd)

elab "#pdd_actor? " ns:ident : command => do
  logInfo (← actorText ns.getId)

end PDD.Actor

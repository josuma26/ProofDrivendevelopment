import PDD.Falsify
import PDD.DB
import PDD.Trace
import PDD.Refine
/-!
# PDD.Exec — executable variants of specs (for falsification and vacuity checks)

Declarative specs often quantify over unbounded things ("for every path …") and have
preconditions random inputs rarely satisfy (`w.len = n·n`). We derive a *testing variant*:

* `@[pdd_oracle P] def p : … → Bool` registers an executable **oracle** for predicate `P`.
  Its correctness `∀ args, P args ↔ p args = true` must be stated as a separate `@[req]`
  obligation (kind `oracle` in reqs.md) and proven like any other spec — tests trust the oracle,
  proofs never depend on it.
* `@[pdd_gen] def g : Gen (T₁ × T₂ × …)` registers a **generator** for inputs satisfying a doc's
  assumptions. Specs in the same namespace that start with `∀ (x₁ : T₁) (x₂ : T₂) …` are tested
  by sampling the whole tuple from `g`.
* `pdd_exec_def t := Spec.X.Rn` defines `t : Prop`, the testing variant: spec-namespace and
  `PDD` definitions unfolded, predicates with oracles replaced by `oracle … = true`, and inputs
  sampled from a registered generator.
* `pdd_exec_def t := Spec.X.Rn trivial` additionally replaces every extracted Rust function
  (module `Gen.*`) by `ok default`. **If this variant still passes, the spec is vacuous.**
-/
namespace PDD
open Lean Elab Command Meta Plausible

/-- oracle registry: predicate ↦ Bool function -/
initialize oracleExt : SimplePersistentEnvExtension (Name × Name) (Array (Name × Name)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun xss => xss.foldl (· ++ ·) #[] }
/-- generator registry -/
initialize genExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun xss => xss.foldl (· ++ ·) #[] }

syntax (name := pdd_oracle) "pdd_oracle " ident : attr
initialize registerBuiltinAttribute {
  «name» := `pdd_oracle
  descr := "Registers an executable Bool oracle for a spec predicate: @[pdd_oracle Spec.X.P]"
  add := fun decl stx _ => do
    let pred ← realizeGlobalConstNoOverloadWithInfo stx[1]
    modifyEnv (oracleExt.addEntry · (pred, decl))
}

syntax (name := pdd_gen) "pdd_gen" : attr
initialize registerBuiltinAttribute {
  «name» := `pdd_gen
  descr := "Registers a generator `Gen (T₁ × …)` for inputs satisfying a doc's assumptions"
  add := fun decl _ _ => modifyEnv (genExt.addEntry · decl)
}

/-- Sample values of type `α` from a specific generator `g`. -/
def Sampled {α : Type} (_g : Gen α) : Type := α
instance {α : Type} (g : Gen α) : Arbitrary (Sampled g) := ⟨g⟩
instance {α : Type} [Repr α] (g : Gen α) : Repr (Sampled g) := inferInstanceAs (Repr α)
instance {α : Type} (g : Gen α) : Shrinkable (Sampled g) := ⟨fun _ => []⟩

private def oracles (env : Environment) : Std.HashMap Name Name :=
  (oracleExt.getState env).foldl (fun m (p, o) => m.insert p o) {}

/-- Replace `P a₁ … aₖ` (fully applied, `P` with oracle `o`) by `o a₁ … aₖ = true`. -/
private def replaceOracles (orc : Std.HashMap Name Name) (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    if let .const c _ := e.getAppFn then
      if let some o := orc[c]? then
        let ty ← inferType e
        if ty.isProp then
          let b ← mkAppM o e.getAppArgs
          return .done (← mkEq b (toExpr true))
    return .continue)

/-- Replace applications of extracted Rust functions (`Gen.*` modules) by `ok default`. Fails
when some call cannot be replaced (no `Inhabited` result type): otherwise the "trivial" variant
would silently test the real code and every spec would look vacuous. -/
private def trivialize (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let missing ← IO.mkRef (none : Option Name)
  let r ← Meta.transform e (post := fun e => do
    if let .const c _ := e.getAppFn then
      if let some idx := env.getModuleIdxFor? c then
        if (env.header.moduleNames[idx.toNat]!).getRoot == `Gen then
          let ty ← whnfR (← inferType e)
          if ty.isAppOfArity ``Aeneas.Std.Result 1 then
            let t := ty.appArg!
            if let some d ← (try some <$> mkAppOptM ``Inhabited.default #[t, none] catch _ => pure none) then
              return .done (← mkAppOptM ``Aeneas.Std.Result.ok #[t, d])
            else missing.set (some c)
    return .continue)
  if let some c ← missing.get then
    throwError "vacuity check unavailable: cannot replace `{c}` by a trivial result (no `Inhabited` instance for its result type)"
  return r

/-- Tuple projections `s.1, s.2.1, …, s.2…2` for a value of type `T₁ × … × Tₖ`. -/
private partial def projections (s : Expr) (k : Nat) : MetaM (Array Expr) := do
  if k ≤ 1 then return #[s]
  let ty ← whnf (← inferType s)
  let fst ← mkAppOptM ``Prod.fst #[ty.appFn!.appArg!, ty.appArg!, s]
  let snd ← mkAppOptM ``Prod.snd #[ty.appFn!.appArg!, ty.appArg!, s]
  return #[fst] ++ (← projections snd (k - 1))

private partial def tupleArity (t : Expr) : MetaM Nat := do
  let t ← whnf t
  if t.isAppOfArity ``Prod 2 then return 1 + (← tupleArity t.appArg!) else return 1

/-- If a registered generator (in `ns`) matches the leading binders, sample them as one tuple. -/
private def useGenerator (ns : Name) (e : Expr) : MetaM Expr := do
  for g in genExt.getState (← getEnv) do
    unless ns.isPrefixOf g do continue
    let gty ← inferType (mkConst g)   -- Gen (T₁ × …)
    let tup := gty.appArg!
    let k ← tupleArity tup
    let ok ← forallBoundedTelescope e k fun xs body => do
      if xs.size != k then return none
      let s ← mkFreshExprMVar tup
      let ps ← projections s k
      let mut ok := true
      for x in xs, p in ps do
        unless ← isDefEq (← inferType x) (← inferType p) do ok := false
      if !ok then return none
      return some (← mkLambdaFVars xs body)
    if let some lam := ok then
      let sty := mkApp2 (mkConst ``Sampled) tup (mkConst g)
      return ← withLocalDeclD `input sty fun s => do
        let ps ← projections (← mkAppOptM ``id #[tup, s]) k
        mkForallFVars #[s] (lam.beta ps)
  return e

/-- `∀ x, A → R` ↦ `A → ∀ x, R` when `A` doesn't mention `x` (logically equivalent). Puts each
bound variable directly before its own guard, so bounded-quantifier `Decidable` instances
(`∀ t, t < n → …`, `∀ x, o = some x → …`) apply. -/
partial def pushForalls (e : Expr) : MetaM Expr := do
  match e with
  | .forallE n t b bi =>
    if !(← isProp e) then return e
    withLocalDecl n bi t fun x => do
      let body ← pushForalls (b.instantiate1 x)
      if let .forallE n2 A R bi2 := body then
        if !R.hasLooseBVars && !A.containsFVar x.fvarId! && (← isProp A) then
          let inner ← pushForalls (← mkForallFVars #[x] R)
          return .forallE n2 A inner bi2
      mkForallFVars #[x] (← boundFirst x body)
  | _ => return e
where
  /-- In `A₁ → … → Aₖ → C`, move a hypothesis `x < e` / `x ≤ e` (bound on `x`) to the front. -/
  boundFirst (x : Expr) (body : Expr) : MetaM Expr := do
    let mut hyps : Array Expr := #[]
    let mut c := body
    while c.isArrow do
      hyps := hyps.push c.bindingDomain!
      c := c.bindingBody!
    let isBound (h : Expr) : Bool :=
      (h.isAppOfArity ``LT.lt 4 || h.isAppOfArity ``LE.le 4) && h.appFn!.appArg! == x
        && !h.appArg!.containsFVar x.fvarId!
    match hyps.findIdx? isBound with
    | some i =>
      if i == 0 then return body
      let hs := #[hyps[i]!] ++ hyps.eraseIdx! i
      return hs.foldr (fun h acc => mkForall `h .default h acc) c
    | none => return body

/-- `(∀ x, P x) ∧ Q` ↦ `∀ x, P x ∧ Q` and `P ∧ ∀ y, Q y` ↦ `∀ y, P ∧ Q y` (equivalent when the
binder's type is inhabited, which is checked), so a conjunction of quantified requirements becomes
one quantified, decidable property that Plausible can sample. -/
partial def hoistAnd (e : Expr) : MetaM Expr := do
  if e.isAppOfArity ``And 2 then
    let l ← hoistAnd e.appFn!.appArg!
    let r ← hoistAnd e.appArg!
    let inhabited (t : Expr) : MetaM Bool := do
      try let _ ← synthInstance (mkApp (mkConst ``Nonempty [← getLevel t]) t); return true
      catch _ => return false
    if let .forallE n t b bi := l then
      if !(← isProp t) && (← inhabited t) then
        return ← withLocalDecl n bi t fun x => do
          mkForallFVars #[x] (← hoistAnd (mkAnd (b.instantiate1 x) r))
    if let .forallE n t b bi := r then
      if !(← isProp t) && (← inhabited t) then
        return ← withLocalDecl n bi t fun x => do
          mkForallFVars #[x] (← hoistAnd (mkAnd l (b.instantiate1 x)))
    return mkAnd l r
  if let .forallE n t b bi := e then
    if (← isProp e) then
      return ← withLocalDecl n bi t fun x => do mkForallFVars #[x] (← hoistAnd (b.instantiate1 x))
  return e

private def normalize (e : Expr) : MetaM Expr := do
  let e ← hoistAnd e
  Meta.transform e (post := fun e => do
    if e.isForall then return .done (← pushForalls e) else return .continue)

/-- Under the data binders (the inputs Plausible samples), replace every decidable hypothesis
and the conclusion `P` by `decide P = true`. Plausible otherwise tries its own `∀`/`→` instances
first (sampling `∀ v : Vec …`, `∀ i : Fin r`) and gives up instead of falling back to
`Decidable`. -/
partial def decidify (e : Expr) (afterHyp : Bool := false) : MetaM Expr := do
  match e with
  | .forallE n t b bi =>
    if (← isProp t) && !b.hasLooseBVars then
      return .forallE n (← wrap t) (← decidify b true) bi
    else if !(← isProp t) then
      -- leading binders are the sampled inputs; after a hypothesis, a `∀` is part of the
      -- property (`∀ v, f x = ok v → …`, `∀ i : Fin r, …`): decide it as a whole if possible
      if afterHyp then
        let w ← wrap e
        if w != e then return w
      -- a bounded quantifier `∀ x, x ∈ l → P x` (l not mentioning x) ranges over a list, not
      -- over random samples: decide it as a whole (`List.decidableBAll`)
      -- (normalisation may have moved other hypotheses in front: the membership is moved back
      -- to the front, which is equivalent since the hypotheses are independent propositions)
      let memWrap? ← withLocalDecl n bi t fun x => do
        let mut body := b.instantiate1 x
        let mut hs : Array Expr := #[]
        while body.isForall && !body.bindingBody!.hasLooseBVars do
          if !(← isProp body.bindingDomain!) then break
          hs := hs.push body.bindingDomain!
          body := body.bindingBody!
        let isMem (h : Expr) : Bool := h.isAppOf ``Membership.mem && h.getAppNumArgs ≥ 5 &&
          h.appArg! == x && !h.appFn!.appArg!.containsFVar x.fvarId!
        match hs.findIdx? isMem with
        | some i =>
          let inner := (hs.eraseIdx! i).foldr (fun h acc => mkForall `h .default h acc) body
          let e' ← mkForallFVars #[x] (mkForall `hm .default hs[i]! inner)
          let w ← wrap e'
          return if w != e' then some w else none
        | none => return none
      if let some w := memWrap? then return w
      withLocalDecl n bi t fun x => do mkForallFVars #[x] (← decidify (b.instantiate1 x) afterHyp)
    else wrap e
  | _ => wrap e
where
  wrap (p : Expr) : MetaM Expr := do
    try
      let inst ← synthInstance (mkApp (mkConst ``Decidable) p)
      mkEq (mkApp2 (mkConst ``decide) p inst) (mkConst ``Bool.true)
    catch _ => return p

def execVariant (spec : Name) (trivial : Bool) : MetaM Expr := do
  let env ← getEnv
  let orc := oracles env
  let ns := spec.getPrefix
  let some (.defnInfo d) := env.find? spec | throwError "{spec} is not a definition"
  let reqs : Std.HashSet Name := (allReqs env).foldl (fun s (n, _) => s.insert n) {}
  let pddDefs : Std.HashSet Name := Std.HashSet.ofList
    [``PDD.Implements, ``PDD.ImplementsTotal, ``PDD.Equivalent, ``PDD.Fails,
     ``PDD.DB.ReadIsolated, ``PDD.DB.WriteIsolated, ``PDD.DB.Preserves, ``PDD.DB.KeysUnique]
  let mut e := d.value
  -- unfold spec-namespace and PDD definitions (except oracle'd predicates) to a fixpoint
  for _ in [0:20] do
    e ← replaceOracles orc e
    let e' ← deltaExpand e fun c => (reqs.contains c || pddDefs.contains c) && !orc.contains c
    if e' == e then break
    e := e'
  e ← replaceOracles orc e
  if trivial then e ← trivialize e
  e ← useGenerator ns e
  -- inline `let`s (`let p' := …; bounds on p'`), which block `Decidable` instance search
  e ← zetaReduce e
  decidify (← normalize e)

syntax (name := pddExecDef) "pdd_exec_def " ident " := " ident (&" trivial")? : command
elab_rules : command
  | `(pdd_exec_def $t := $s $[trivial%$tr]?) => do
    let spec ← liftCoreM <| realizeGlobalConstNoOverload s
    let v ← liftTermElabM <| execVariant spec tr.isSome
    liftTermElabM <| addAndCompile <| .defnDecl {
      «name» := t.getId, levelParams := [], type := .sort 0, value := v,
      hints := .abbrev, safety := .safe }

/-! ## Batched falsification (one Lean process per doc)
`lean` prints messages only when the whole file is done, so a diverging case would hide every
other result. `pdd_case "progress.jsonl" "tag" <command>` instead appends `START tag` before and a
JSON line with the command's messages after elaborating it, flushed immediately; the
`tools/pdd falsify` watchdog reads the file to attribute results and to spot a hung case. -/
private def appendLine (path : String) (line : String) : IO Unit := do
  let h ← IO.FS.Handle.mk path .append
  h.putStrLn line
  h.flush

syntax (name := pddCase) "pdd_case " str str command : command
elab_rules : command
  | `(pdd_case $f $tag $c) => do
    let path := f.getString
    appendLine path s!"START\t{tag.getString}"
    let before := (← get).messages
    modify fun s => { s with messages := {} }
    elabCommand c
    let msgs := (← get).messages
    let mut arr : Array Json := #[]
    for m in msgs.toList do
      let sev := match m.severity with
        | .error => "error" | .warning => "warning" | .information => "info"
      arr := arr.push (Json.mkObj [("severity", sev), ("text", ← m.data.toString)])
    appendLine path (Json.compress (Json.mkObj [("tag", tag.getString), ("messages", Json.arr arr)]))
    modify fun s => { s with messages := before ++ msgs }

end PDD

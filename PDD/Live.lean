import PDD.LTS
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Init
import Mathlib.Tactic.Common
/-!
# PDD.Live — liveness ("eventually") under fairness

Safety ("never") is an invariant over reachable states (`PDD.LTS`). Liveness ("eventually",
"every request is answered", "starvation-free") talks about **infinite executions**, and is almost
never true without an assumption about the scheduler. Fairness is stated per *class of actions*
(e.g. "philosopher 3 picks up its second fork"):

* **weak fairness** of `p`: if `p`-actions are eventually *always* enabled, a `p`-action is taken
  infinitely often ("a continuously enabled action is not ignored forever");
* **strong fairness** of `p`: if `p`-actions are enabled *infinitely often*, a `p`-action is taken
  infinitely often (needed when the action keeps being disabled by others, e.g. a contended fork).

`LeadsTo M F P Q` (`P ~> Q`): in every fair infinite execution, whenever `P` holds, `Q` holds then
or later. Proof rules (all proven sound here): `leadsTo_of_imp`, `leadsTo_trans`, `leadsTo_or`,
`wf1`, `sf1` (TLA-style), `leadsTo_wf` (well-founded / "lattice" induction).

Executions are infinite, so a liveness requirement should be paired with `DeadlockFree` (otherwise
a system that gets stuck has no executions through the stuck state and satisfies it vacuously).
Action classes are `A → Bool` so the same fairness drives proofs and exploration
(`ExecLTS.fairLasso`, used by `#pdd_explore` to falsify `LeadsTo` requirements).
-/
namespace PDD

/-- Fairness assumptions: lists of action classes that are scheduled weakly / strongly fairly. -/
structure Fairness (A : Type) where
  weak : List (A → Bool) := []
  strong : List (A → Bool) := []

namespace LTS
variable {S A : Type} (M : LTS S A)

/-- An infinite execution: states and actions from an initial state, each consecutive pair a
step. -/
structure Execution where
  st : ℕ → S
  act : ℕ → A
  init : M.init (st 0)
  step : ∀ n, M.step (st n) (act n) (st (n + 1))

/-- Some action of class `p` can be taken in `s`. -/
def EnabledBy (p : A → Bool) (s : S) : Prop := ∃ a t, p a = true ∧ M.step s a t

variable {M}

/-- Weak fairness of `p` along `e`. -/
def Execution.WeakFair (e : M.Execution) (p : A → Bool) : Prop :=
  (∃ k : ℕ, ∀ m ≥ k, M.EnabledBy p (e.st m)) → ∀ k : ℕ, ∃ m ≥ k, p (e.act m) = true

/-- Strong fairness of `p` along `e`. -/
def Execution.StrongFair (e : M.Execution) (p : A → Bool) : Prop :=
  (∀ k : ℕ, ∃ m ≥ k, M.EnabledBy p (e.st m)) → ∀ k : ℕ, ∃ m ≥ k, p (e.act m) = true

/-- `e` respects all fairness assumptions in `F`. -/
def Execution.Fair (e : M.Execution) (F : Fairness A) : Prop :=
  (∀ p ∈ F.weak, e.WeakFair p) ∧ (∀ p ∈ F.strong, e.StrongFair p)

variable (M)

/-- `P` leads to `Q` under fairness `F`: in every fair execution, whenever `P` holds, `Q` holds at
that point or later. -/
def LeadsTo (F : Fairness A) (P Q : S → Prop) : Prop :=
  ∀ e : M.Execution, e.Fair F → ∀ n : ℕ, P (e.st n) → ∃ m ≥ n, Q (e.st m)

variable {M}

theorem Execution.reachable (e : M.Execution) : ∀ n : ℕ, M.Reachable (e.st n)
  | 0 => .init e.init
  | n + 1 => .step (e.reachable n) (e.step n)

/-! ## Proof rules -/

theorem leadsTo_of_imp {F : Fairness A} {P Q : S → Prop} (h : ∀ s, M.Reachable s → P s → Q s) :
    M.LeadsTo F P Q :=
  fun e _ n hp => ⟨n, by omega, h _ (e.reachable n) hp⟩

theorem leadsTo_trans {F : Fairness A} {P Q R : S → Prop} (h1 : M.LeadsTo F P Q)
    (h2 : M.LeadsTo F Q R) : M.LeadsTo F P R := by
  intro e he n hp
  obtain ⟨m, hm, hq⟩ := h1 e he n hp
  obtain ⟨k, hk, hr⟩ := h2 e he m hq
  exact ⟨k, by omega, hr⟩

theorem leadsTo_or {F : Fairness A} {P₁ P₂ Q : S → Prop} (h1 : M.LeadsTo F P₁ Q)
    (h2 : M.LeadsTo F P₂ Q) : M.LeadsTo F (fun s => P₁ s ∨ P₂ s) Q := by
  intro e he n hp
  rcases hp with hp | hp
  · exact h1 e he n hp
  · exact h2 e he n hp

theorem leadsTo_mono {F : Fairness A} {P P' Q Q' : S → Prop} (h : M.LeadsTo F P Q)
    (hP : ∀ s, P' s → P s) (hQ : ∀ s, Q s → Q' s) : M.LeadsTo F P' Q' := by
  intro e he n hp
  obtain ⟨m, hm, hq⟩ := h e he n (hP _ hp)
  exact ⟨m, hm, hQ _ hq⟩

/-- If `Q` never holds from `n` on, and `P` holds at `n` and is preserved by every step while `Q`
fails, then `P` holds forever from `n`. -/
theorem persists {e : M.Execution} {P Q : S → Prop} {n : ℕ} (hp : P (e.st n))
    (hnq : ∀ m ≥ n, ¬ Q (e.st m))
    (hstep : ∀ s a t, M.Reachable s → P s → ¬ Q s → M.step s a t → P t ∨ Q t) :
    ∀ m ≥ n, P (e.st m) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact hp
  | succ m hm ih =>
    rcases hstep _ _ _ (e.reachable m) ih (hnq m hm) (e.step m) with h | h
    · exact h
    · exact absurd h (hnq (m + 1) (by omega))

/-- **WF1**: if `P` is preserved by every step (unless `Q` happens), a `p`-step from `P` establishes
`Q`, and `p` is enabled whenever `P` holds (and `Q` does not), then weak fairness of `p` gives
`P ~> Q`. -/
theorem wf1 {F : Fairness A} {P Q : S → Prop} {p : A → Bool} (hpF : p ∈ F.weak)
    (hstep : ∀ s a t, M.Reachable s → P s → ¬ Q s → M.step s a t → P t ∨ Q t)
    (hprog : ∀ s a t, M.Reachable s → P s → ¬ Q s → p a = true → M.step s a t → Q t)
    (hen : ∀ s, M.Reachable s → P s → ¬ Q s → M.EnabledBy p s) :
    M.LeadsTo F P Q := by
  intro e he n hp
  by_contra hno
  push_neg at hno
  have hnq : ∀ m ≥ n, ¬ Q (e.st m) := fun m hm => hno m hm
  have hP := persists hp hnq hstep
  obtain ⟨m, hm, hpm⟩ := he.1 p hpF ⟨n, fun m hm => hen _ (e.reachable m) (hP m hm) (hnq m hm)⟩ n
  exact hnq (m + 1) (by omega) (hprog _ _ _ (e.reachable m) (hP m hm) (hnq m hm) hpm (e.step m))

/-- **SF1**: like WF1, but `p` need only become enabled *eventually* whenever `P` holds
(`P ∧ ¬Q ~> EnabledBy p ∨ Q`); strong fairness of `p` then gives `P ~> Q`. -/
theorem sf1 {F : Fairness A} {P Q : S → Prop} {p : A → Bool} (hpF : p ∈ F.strong)
    (hstep : ∀ s a t, M.Reachable s → P s → ¬ Q s → M.step s a t → P t ∨ Q t)
    (hprog : ∀ s a t, M.Reachable s → P s → ¬ Q s → p a = true → M.step s a t → Q t)
    (hen : M.LeadsTo F (fun s => P s ∧ ¬ Q s) (fun s => M.EnabledBy p s ∨ Q s)) :
    M.LeadsTo F P Q := by
  intro e he n hp
  by_contra hno
  push_neg at hno
  have hnq : ∀ m ≥ n, ¬ Q (e.st m) := fun m hm => hno m hm
  have hP := persists hp hnq hstep
  have hinf : ∀ k : ℕ, ∃ m ≥ k, M.EnabledBy p (e.st m) := by
    intro k
    obtain ⟨m, hm, h⟩ := hen e he (max k n) ⟨hP _ (by omega), hnq _ (by omega)⟩
    rcases h with h | h
    · exact ⟨m, by omega, h⟩
    · exact absurd h (hnq m (by omega))
  obtain ⟨m, hm, hpm⟩ := he.2 p hpF hinf n
  exact hnq (m + 1) (by omega) (hprog _ _ _ (e.reachable m) (hP m hm) (hnq m hm) hpm (e.step m))

/-- **Well-founded ("lattice") rule**: if from `P` with measure `k` we always reach `Q` or `P` with a
smaller measure, then `P ~> Q`. -/
theorem leadsTo_wf {F : Fairness A} {P Q : S → Prop} (μ : S → ℕ)
    (h : ∀ k, M.LeadsTo F (fun s => P s ∧ μ s = k) (fun s => Q s ∨ (P s ∧ μ s < k))) :
    M.LeadsTo F P Q := by
  intro e he n hp
  suffices ∀ k n : ℕ, P (e.st n) → μ (e.st n) = k → ∃ m ≥ n, Q (e.st m) from this _ n hp rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n hp hk
    obtain ⟨m, hm, h1⟩ := h k e he n ⟨hp, hk⟩
    rcases h1 with hq | ⟨hp', hlt⟩
    · exact ⟨m, hm, hq⟩
    · obtain ⟨m', hm', hq⟩ := ih _ hlt m hp' rfl
      exact ⟨m', by omega, hq⟩

/-- Leads-to from an existential: if every `P x ~> Q`, then `(∃ x, P x) ~> Q`. -/
theorem leadsTo_exists {ι : Type} {F : Fairness A} {P : ι → S → Prop} {Q : S → Prop}
    (h : ∀ x, M.LeadsTo F (P x) Q) : M.LeadsTo F (fun s => ∃ x, P x s) Q :=
  fun e he n ⟨x, hx⟩ => h x e he n hx

/-- **PSP** (progress–safety–progress): if `P ~> Q`, and `R` is preserved by every step unless `R'`
happens, then `P ∧ R ~> (Q ∧ R) ∨ R'`: the progress keeps the stable property along. -/
theorem psp {F : Fairness A} {P Q R R' : S → Prop} (h : M.LeadsTo F P Q)
    (hs : ∀ s a t, M.Reachable s → R s → ¬ R' s → M.step s a t → R t ∨ R' t) :
    M.LeadsTo F (fun s => P s ∧ R s) (fun s => (Q s ∧ R s) ∨ R' s) := by
  intro e he n ⟨hp, hr⟩
  obtain ⟨m, hm, hq⟩ := h e he n hp
  by_cases hx : ∃ k, n ≤ k ∧ k ≤ m ∧ R' (e.st k)
  · obtain ⟨k, hk1, _, hk⟩ := hx
    exact ⟨k, hk1, Or.inr hk⟩
  · push_neg at hx
    have hR : ∀ d, d ≤ m - n → R (e.st (n + d)) := by
      intro d
      induction d with
      | zero => intro _; simpa using hr
      | succ d ih =>
        intro hd
        rcases hs _ _ _ (e.reachable _) (ih (by omega)) (hx _ (by omega) (by omega)) (e.step _) with h | h
        · exact h
        · exact absurd h (hx _ (by omega) (by omega))
    have := hR (m - n) (Nat.le_refl _)
    rw [Nat.add_sub_cancel' hm] at this
    exact ⟨m, hm, Or.inl ⟨hq, this⟩⟩

/-- Leads-to transfers through an invariant: a `P ~> Q` whose `P` and `Q` are strengthened by
reachability. -/
theorem leadsTo_of_invariant {F : Fairness A} {I P Q : S → Prop} (hI : M.Invariant I)
    (h : M.LeadsTo F (fun s => I s ∧ P s) Q) : M.LeadsTo F P Q :=
  fun e he n hp => h e he n ⟨hI _ (e.reachable n), hp⟩

end LTS

/-! ## Exploration: fair lassos (falsifying `LeadsTo` on finite systems) -/

namespace ExecLTS
variable {S A : Type} [BEq S] [Hashable S] [Inhabited S]

/-- A decidable predicate as a Bool function (for `fairLasso`). -/
def holds (P : S → Prop) [DecidablePred P] (s : S) : Bool := decide (P s)

/-- Result of a fair-lasso search. -/
inductive LassoResult (S A : Type) where
  /-- a fair execution in which `P` holds once (at the end of `prefix`) and `Q` never holds again:
  `prefix` from `start`, then `loop` repeated forever -/
  | violation (start : S) (pre : List (A × S)) (loop : List (A × S))
  | exhausted (states : Nat)
  | bounded (states : Nat)

/-- Search for a fair execution violating `P ~> Q` in the finite reachable state graph:
a reachable `P ∧ ¬Q` state from which a fair strongly connected set of `¬Q` states is reachable
through `¬Q` states (Emerson–Lei pruning for strong fairness). -/
def fairLasso (M : ExecLTS S A) (F : Fairness A) (P Q : S → Bool) (maxStates : Nat := 100000) :
    LassoResult S A := Id.run do
  -- 1. reachable states, indexed, with parent pointers
  let some all := reachableStates M maxStates | return .bounded maxStates
  let arr := all.toArray
  let mut idx : Std.HashMap S Nat := {}
  for i in [0:arr.size] do idx := idx.insert arr[i]! i
  let succ : Array (List (A × Nat)) := arr.map fun s =>
    (M.next s).filterMap fun (a, t) => (idx.get? t).map (a, ·)
  -- parents for the prefix
  let mut parent : Array (Option (Nat × A)) := Array.replicate arr.size none
  let mut seen : Array Bool := Array.replicate arr.size false
  let mut queue : Array Nat := #[]
  for s in M.init do
    if let some i := idx.get? s then
      if !seen[i]! then seen := seen.set! i true; queue := queue.push i
  let mut qi := 0
  while qi < queue.size do
    let i := queue[qi]!; qi := qi + 1
    for (a, j) in succ[i]! do
      if !seen[j]! then
        seen := seen.set! j true; parent := parent.set! j (some (i, a)); queue := queue.push j
  let pathTo (j : Nat) : Nat × List (A × S) := Id.run do
    let mut out : List (A × S) := []
    let mut cur := j
    for _ in [0:arr.size] do
      match parent[cur]! with
      | some (i, a) => out := (a, arr[cur]!) :: out; cur := i
      | none => break
    return (cur, out)
  let enabled (p : A → Bool) (i : Nat) : Bool := (succ[i]!).any fun (a, _) => p a
  -- 2. ¬Q states reachable from a P∧¬Q state through ¬Q states
  let notQ : Array Bool := arr.map fun s => !Q s
  let mut inR : Array Bool := Array.replicate arr.size false
  let mut rq : Array Nat := #[]
  for i in [0:arr.size] do
    if P arr[i]! && notQ[i]! then inR := inR.set! i true; rq := rq.push i
  let mut ri := 0
  while ri < rq.size do
    let i := rq[ri]!; ri := ri + 1
    for (_, j) in succ[i]! do
      if notQ[j]! && !inR[j]! then inR := inR.set! j true; rq := rq.push j
  -- 3. SCCs of a node set (Kosaraju, iterative), restricted to `allowed`
  let sccs (allowed : Array Bool) : List (List Nat) := Id.run do
    let n := arr.size
    let mut visited := Array.replicate n false
    let mut order : Array Nat := #[]
    for s0 in [0:n] do
      if allowed[s0]! && !visited[s0]! then
        let mut stack : Array (Nat × Nat) := #[(s0, 0)]
        visited := visited.set! s0 true
        while !stack.isEmpty do
          let (v, k) := stack.back!
          let outs := (succ[v]!).filter fun (_, w) => allowed[w]!
          if h : k < outs.length then
            stack := stack.pop.push (v, k + 1)
            let w := (outs[k]).2
            if !visited[w]! then visited := visited.set! w true; stack := stack.push (w, 0)
          else
            order := order.push v; stack := stack.pop
    -- reverse graph
    let mut rev : Array (List Nat) := Array.replicate n []
    for v in [0:n] do
      if allowed[v]! then
        for (_, w) in succ[v]! do
          if allowed[w]! then rev := rev.set! w (v :: rev[w]!)
    let mut comp : Array (Option Nat) := Array.replicate n none
    let mut out : List (List Nat) := []
    let mut c := 0
    for v in order.reverse do
      if comp[v]!.isNone then
        let mut members : List Nat := []
        let mut st : List Nat := [v]
        comp := comp.set! v (some c)
        while !st.isEmpty do
          let x := st.head!; st := st.tail
          members := x :: members
          for y in rev[x]! do
            if comp[y]!.isNone then comp := comp.set! y (some c); st := y :: st
        out := members :: out; c := c + 1
    return out
  -- 4. Emerson–Lei: find a fair SCC
  let mut work : List (Array Bool) := [inR]
  let mut found : Option (List Nat) := none
  let mut fuel := arr.size * (F.strong.length + 1) + 1
  while !work.isEmpty && found.isNone && fuel > 0 do
    fuel := fuel - 1
    let allowed := work.head!; work := work.tail
    for C in sccs allowed do
      if found.isSome then break
      let mem : Array Bool := Id.run do
        let mut m := Array.replicate arr.size false
        for x in C do m := m.set! x true
        return m
      let internal (p : A → Bool) : Bool := C.any fun i => (succ[i]!).any fun (a, j) => mem[j]! && p a
      let nontrivial := C.any fun i => (succ[i]!).any fun (_, j) => mem[j]!
      if !nontrivial then continue
      -- weak: enabled everywhere in C but never taken inside C → C is not fair
      if F.weak.any (fun p => C.all (enabled p) && !internal p) then continue
      -- strong: enabled somewhere in C but never taken inside → drop those states, retry
      match F.strong.find? (fun p => C.any (enabled p) && !internal p) with
      | some p =>
        let sub : Array Bool := Id.run do
          let mut m := mem
          for x in C do if enabled p x then m := m.set! x false
          return m
        work := sub :: work
      | none => found := some C
  match found with
  | none => return .exhausted arr.size
  | some C =>
    let mem : Array Bool := Id.run do
      let mut m := Array.replicate arr.size false
      for x in C do m := m.set! x true
      return m
    -- BFS inside a node set
    let bfs (src : Nat) (ok : Nat → Bool) (goal : Nat → Bool) : Option (List (A × Nat)) := Id.run do
      let mut par : Std.HashMap Nat (Nat × A) := {}
      let mut q : Array Nat := #[src]
      let mut vis : Std.HashSet Nat := ({} : Std.HashSet Nat).insert src
      let mut k := 0
      let mut hit : Option Nat := if goal src then some src else none
      while k < q.size && hit.isNone do
        let v := q[k]!; k := k + 1
        for (a, w) in succ[v]! do
          if ok w && !vis.contains w then
            vis := vis.insert w; par := par.insert w (v, a); q := q.push w
            if goal w && hit.isNone then hit := some w
      match hit with
      | none => return none
      | some h =>
        let mut path : List (A × Nat) := []
        let mut cur := h
        for _ in [0:arr.size] do
          match par.get? cur with
          | some (v, a) => path := (a, cur) :: path; cur := v
          | none => break
        return some path
    -- prefix: init … s0 (P ∧ ¬Q) … entry into C (all ¬Q)
    let s0 := (List.range arr.size).find? fun i => inR[i]! && P arr[i]! && notQ[i]! &&
      (bfs i (fun j => inR[j]!) (fun j => mem[j]!)).isSome
    match s0 with
    | none => return .exhausted arr.size
    | some s0 =>
      let (root, pre0) := pathTo s0
      let toC := (bfs s0 (fun j => inR[j]!) (fun j => mem[j]!)).getD []
      let entry := (toC.getLast?.map (·.2)).getD s0
      -- loop through C taking one internal edge of every class that needs one, back to entry
      let needed := (F.weak ++ F.strong).filter fun p => C.any (enabled p)
      let mut loop : List (A × Nat) := []
      let mut cur := entry
      for p in needed do
        match C.findSome? (fun i => ((succ[i]!).find? fun (a, j) => mem[j]! && p a).map (i, ·)) with
        | some (u, (a, v)) =>
          let toU := (bfs cur (fun j => mem[j]!) (· == u)).getD []
          loop := loop ++ toU ++ [(a, v)]; cur := v
        | none => pure ()
      let back := (bfs cur (fun j => mem[j]!) (· == entry)).getD []
      loop := loop ++ back
      if loop.isEmpty then
        -- no class needed a step inside C: go round C once (one internal edge, then back; C is a
        -- nontrivial strongly connected set, so the edge exists and leads back to `entry`)
        match (succ[entry]!).find? fun (_, j) => mem[j]! with
        | some (a, j) => loop := (a, j) :: (bfs j (fun k => mem[k]!) (· == entry)).getD []
        | none => pure ()
      let conv (l : List (A × Nat)) : List (A × S) := l.map fun (a, j) => (a, arr[j]!)
      return .violation arr[root]! (pre0 ++ conv toC) (conv loop)

def LassoResult.render [Repr S] [Repr A] : LassoResult S A → String
  | .violation s0 pre loop =>
    let steps (l : List (A × S)) := "\n".intercalate (l.map fun (a, t) => s!"  --{reprStr a}-->  {reprStr t}")
    "Found a counter-example!\n" ++ s!"start: {reprStr s0}\n" ++ steps pre ++
      s!"\nthen forever ({loop.length}-step loop, fair, Q never holds):\n" ++ steps loop ++
      "\n-------------------"
  | .exhausted n => s!"Unable to find a counter-example (exhaustive: all {n} reachable states, no fair lasso)"
  | .bounded n => s!"Unable to find a counter-example (bounded: more than {n} states, not explored)"

end ExecLTS
end PDD

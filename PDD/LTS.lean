import Std.Data.HashSet
import Std.Data.HashMap
/-!
# PDD.LTS — labelled transition systems for protocol-level specs (D5, Phase 2a)

Concurrent components are modelled as a transition system: a set of initial states and a step
relation labelled by actions (one philosopher picks up a fork, a message is delivered, …).
Requirements such as "never moves while the E-stop is pressed" or "no deadlock" are
*invariants* over the reachable states. Rust components are structured as actors whose
sequential `step` function (verified by Aeneas) implements one action of the model; see
`notes/concurrency-survey.md` §4.

* `LTS S A`: relational system; `Reachable`, `Invariant`, `Enabled`, `DeadlockFree`.
* `Inductive` invariants: the standard proof rule (`invariant_of_inductive`).
* `Refines impl spec abs`: forward simulation with stuttering; spec invariants transfer to the
  implementation (`Refines.invariant`).
* `ExecLTS S A`: executable system (lists of initial states / successors) for testing and
  exhaustive checking. `explore` does breadth-first search and returns a counterexample *trace*.
  `invariant_of_closed` turns a finite, successor-closed set of states into a proof, which is
  model checking as proof for small finite instances.

Liveness (leads-to under fairness) is future work.
-/
namespace PDD

/-- A labelled transition system over states `S` and actions `A`. -/
structure LTS (S A : Type) where
  init : S → Prop
  step : S → A → S → Prop

namespace LTS
variable {S A : Type} (M : LTS S A)

/-- States reachable from an initial state by finitely many steps. -/
inductive Reachable : S → Prop
  | init {s : S} : M.init s → Reachable s
  | step {s t : S} {a : A} : Reachable s → M.step s a t → Reachable t

/-- `P` holds in every reachable state (safety). -/
def Invariant (P : S → Prop) : Prop := ∀ s, M.Reachable s → P s

/-- Some action can be taken in `s`. -/
def Enabled (s : S) : Prop := ∃ a t, M.step s a t

/-- No reachable state is stuck, except accepted final states (e.g. "all work done"). -/
def DeadlockFree (final : S → Prop) : Prop := M.Invariant (fun s => final s ∨ M.Enabled s)

/-- `I` holds initially and is preserved by every step. -/
def Inductive (I : S → Prop) : Prop :=
  (∀ s, M.init s → I s) ∧ ∀ s a t, I s → M.step s a t → I t

theorem reachable_of_inductive {I : S → Prop} (hI : M.Inductive I) :
    ∀ s, M.Reachable s → I s := by
  intro s h
  induction h with
  | init h0 => exact hI.1 _ h0
  | step _ hst ih => exact hI.2 _ _ _ ih hst

/-- Proof rule: an inductive invariant `I` that implies `P` proves `P` invariant. -/
theorem invariant_of_inductive {I P : S → Prop} (hI : M.Inductive I) (hP : ∀ s, I s → P s) :
    M.Invariant P :=
  fun s h => hP s (M.reachable_of_inductive hI s h)

theorem Invariant.mono {P Q : S → Prop} (h : M.Invariant P) (hPQ : ∀ s, P s → Q s) :
    M.Invariant Q := fun s hs => hPQ s (h s hs)

theorem Invariant.and {P Q : S → Prop} (hP : M.Invariant P) (hQ : M.Invariant Q) :
    M.Invariant (fun s => P s ∧ Q s) := fun s hs => ⟨hP s hs, hQ s hs⟩

/-- A finite execution: from `s`, the listed `(action, state)` steps are all valid. -/
def IsPath : S → List (A × S) → Prop
  | _, [] => True
  | s, (a, t) :: rest => M.step s a t ∧ IsPath t rest

/-- The last state of an execution starting at `s`. -/
def pathEnd : S → List (A × S) → S
  | s, [] => s
  | _, (_, t) :: rest => pathEnd t rest

theorem reachable_pathEnd {s : S} (hs : M.Reachable s) :
    ∀ (p : List (A × S)), M.IsPath s p → M.Reachable (pathEnd s p) := by
  intro p
  induction p generalizing s with
  | nil => intro _; exact hs
  | cons st rest ih =>
    obtain ⟨a, t⟩ := st
    rintro ⟨hstep, hrest⟩
    exact ih (Reachable.step hs hstep) hrest

/-- A trace to a state violating `P` refutes `Invariant P`. This is how falsify counterexamples
are justified. -/
theorem not_invariant_of_path {P : S → Prop} {s0 : S} (h0 : M.init s0) (p : List (A × S))
    (hp : M.IsPath s0 p) (hbad : ¬ P (pathEnd s0 p)) : ¬ M.Invariant P :=
  fun h => hbad (h _ (M.reachable_pathEnd (Reachable.init h0) p hp))

/-! ## Subsystems (finite samples of infinite systems) -/

/-- `small` is a subsystem of `big`: fewer initial states and fewer steps. Used to explore a finite
sample of a system with infinitely many inputs (e.g. an attacker who may send any message):
every behaviour of the sample is a behaviour of the real system, so a counterexample found in the
sample is a real counterexample. -/
def SubsystemOf (small big : LTS S A) : Prop :=
  (∀ s, small.init s → big.init s) ∧ ∀ s a t, small.step s a t → big.step s a t

theorem SubsystemOf.reachable {small big : LTS S A} (h : SubsystemOf small big) :
    ∀ s, small.Reachable s → big.Reachable s := by
  intro s hs
  induction hs with
  | init h0 => exact Reachable.init (h.1 _ h0)
  | step _ hst ih => exact Reachable.step ih (h.2 _ _ _ hst)

/-- Invariants of the big system hold in the sample (contrapositive: sample counterexamples are
real). -/
theorem SubsystemOf.invariant {small big : LTS S A} (h : SubsystemOf small big) {P : S → Prop}
    (hP : big.Invariant P) : small.Invariant P :=
  fun s hs => hP s (h.reachable s hs)

/-! ## Refinement -/

/-- `impl` refines `spec` through the abstraction `abs`: initial states map to initial states,
and every reachable step either maps to a spec step or leaves the abstract state unchanged
(stuttering). -/
def Refines {T B : Type} (impl : LTS S A) (spec : LTS T B) (abs : S → T) : Prop :=
  (∀ s, impl.init s → spec.init (abs s)) ∧
  ∀ s a t, impl.Reachable s → impl.step s a t →
    abs t = abs s ∨ ∃ b, spec.step (abs s) b (abs t)

theorem Refines.reachable {T B : Type} {impl : LTS S A} {spec : LTS T B} {abs : S → T}
    (h : Refines impl spec abs) : ∀ s, impl.Reachable s → spec.Reachable (abs s) := by
  intro s hs
  induction hs with
  | init h0 => exact Reachable.init (h.1 _ h0)
  | step hr hst ih =>
    rcases h.2 _ _ _ hr hst with he | ⟨b, hb⟩
    · rw [he]; exact ih
    · exact Reachable.step ih hb

/-- Safety transfers down a refinement: a spec invariant holds of the implementation. -/
theorem Refines.invariant {T B : Type} {impl : LTS S A} {spec : LTS T B} {abs : S → T}
    (h : Refines impl spec abs) {P : T → Prop} (hP : spec.Invariant P) :
    impl.Invariant (fun s => P (abs s)) :=
  fun s hs => hP _ (h.reachable s hs)

end LTS

/-! ## Executable transition systems -/

/-- A transition system given by its initial states and a successor function. -/
structure ExecLTS (S A : Type) where
  init : List S
  next : S → List (A × S)

namespace ExecLTS
variable {S A : Type}

/-- The relational system an executable one denotes. -/
def toLTS (M : ExecLTS S A) : LTS S A where
  init s := s ∈ M.init
  step s a t := (a, t) ∈ M.next s

/-- If a list of states contains the initial states and is closed under successors, it
contains every reachable state. -/
theorem reachable_mem_of_closed (M : ExecLTS S A) (L : List S)
    (hinit : ∀ s ∈ M.init, s ∈ L) (hclosed : ∀ s ∈ L, ∀ p ∈ M.next s, p.2 ∈ L) :
    ∀ s, M.toLTS.Reachable s → s ∈ L := by
  intro s h
  induction h with
  | init h0 => exact hinit _ h0
  | step _ hst ih => exact hclosed _ ih _ hst

/-- **Model checking as proof**: if `P` holds on a successor-closed list containing the initial
states, `P` is an invariant. The hypotheses are decidable for concrete finite systems. -/
theorem invariant_of_closed (M : ExecLTS S A) (L : List S) {P : S → Prop}
    (hinit : ∀ s ∈ M.init, s ∈ L) (hclosed : ∀ s ∈ L, ∀ p ∈ M.next s, p.2 ∈ L)
    (hP : ∀ s ∈ L, P s) : M.toLTS.Invariant P :=
  fun s h => hP s (reachable_mem_of_closed M L hinit hclosed s h)

/-- Deadlock freedom by exhaustion: on a successor-closed list containing the initial states,
every state is final or has a successor. -/
theorem deadlockFree_of_closed (M : ExecLTS S A) (L : List S) {final : S → Prop}
    (hinit : ∀ s ∈ M.init, s ∈ L) (hclosed : ∀ s ∈ L, ∀ p ∈ M.next s, p.2 ∈ L)
    (hdf : ∀ s ∈ L, final s ∨ M.next s ≠ []) : M.toLTS.DeadlockFree final := by
  unfold LTS.DeadlockFree
  refine invariant_of_closed M L hinit hclosed ?_
  intro s hs
  rcases hdf s hs with h | h
  · exact Or.inl h
  · right
    match hn : M.next s, h with
    | p :: _, _ => exact ⟨p.1, p.2, by simp [toLTS, hn]⟩

theorem enabled_of_next_ne_nil (M : ExecLTS S A) (s : S) (h : M.next s ≠ []) :
    M.toLTS.Enabled s := by
  match hn : M.next s, h with
  | p :: _, _ => exact ⟨p.1, p.2, by simp [toLTS, hn]⟩

/-! ### Breadth-first exploration (testing; `tools/pdd falsify`) -/

/-- Outcome of a bounded exploration. -/
inductive ExploreResult (S A : Type) where
  /-- a reachable state violating the property, with the trace leading to it -/
  | violation (start : S) (trace : List (A × S))
  /-- every reachable state was visited (count) and none violates: the property is
  invariant (exhaustive; can be turned into a proof via `invariant_of_closed`) -/
  | exhausted (states : Nat)
  /-- stopped after visiting this many states without finding a violation -/
  | bounded (states : Nat)

variable [BEq S] [Hashable S]

/-- `true` on states violating `P` (the `bad` argument of `explore` for `Invariant P`). -/
def violates (P : S → Prop) [DecidablePred P] (s : S) : Bool := !decide (P s)

/-- `true` on stuck states: not final and without successors (for `DeadlockFree final`). -/
def stuck (M : ExecLTS S A) (final : S → Prop) [DecidablePred final] (s : S) : Bool :=
  !decide (final s) && (M.next s).isEmpty

/-- BFS from the initial states, keeping one trace per visited state; stops at the first state
with `bad s = true`, after `maxStates` states, or when no new states remain. -/
def explore (M : ExecLTS S A) (bad : S → Bool) (maxStates : Nat := 100000) :
    ExploreResult S A := Id.run do
  let mut seen : Std.HashSet S := {}
  -- queue entries: (start, reversed trace, current state)
  let mut queue : Array (S × List (A × S) × S) := #[]
  for s in M.init do
    if !seen.contains s then
      seen := seen.insert s
      queue := queue.push (s, [], s)
  let mut i := 0
  let mut fuel := maxStates
  while i < queue.size do
    let some (s0, rtrace, s) := queue[i]? | break
    i := i + 1
    if bad s then return .violation s0 rtrace.reverse
    if fuel == 0 then return .bounded seen.size
    fuel := fuel - 1
    for (a, t) in M.next s do
      if !seen.contains t then
        seen := seen.insert t
        queue := queue.push (s0, (a, t) :: rtrace, t)
  return .exhausted seen.size

/-- All reachable states (BFS order), if there are at most `maxStates`. -/
def reachableStates (M : ExecLTS S A) (maxStates : Nat := 100000) : Option (List S) := Id.run do
  let mut seen : Std.HashSet S := {}
  let mut out : Array S := #[]
  for s in M.init do
    if !seen.contains s then
      seen := seen.insert s
      out := out.push s
  let mut i := 0
  while i < out.size do
    if out.size > maxStates then return none
    let some s := out[i]? | break
    i := i + 1
    for (_, t) in M.next s do
      if !seen.contains t then
        seen := seen.insert t
        out := out.push t
  return some out.toList

/-- Human-readable report of an exploration (used by `#pdd_explore` / falsify). -/
def ExploreResult.render [Repr S] [Repr A] : ExploreResult S A → String
  | .violation s0 tr =>
    let steps := tr.map fun (a, t) => s!"  --{reprStr a}-->  {reprStr t}"
    "Found a counter-example!\n" ++ s!"start: {reprStr s0}\n" ++ "\n".intercalate steps ++
      s!"\n({tr.length} steps)\n-------------------"
  | .exhausted n => s!"Unable to find a counter-example (exhaustive: all {n} reachable states checked)"
  | .bounded n => s!"Unable to find a counter-example (bounded: {n} states explored)"

end ExecLTS
end PDD

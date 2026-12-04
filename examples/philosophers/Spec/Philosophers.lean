import PDD
import PDD.LTS
import PDD.LTSExec
import PDD.Live
import Mathlib.Data.Finset.Insert
/-!
# Spec: philosophers   (from design/philosophers.md, requirements in design/philosophers.reqs.md)

Protocol-level spec (D5 Phase 2a): the design is a transition system, no Rust code yet.
A state is the list of the `n` philosophers' phases. Who holds which fork is *derived* from the
phases (`Holds`), so "a fork is never held twice" is a real invariant, not true by construction.
The executable system `table n : ExecLTS` (used by `tools/pdd falsify` via `#pdd_explore`) is
tied to the readable step relation `Step` by requirement E1.
Statements only; proofs live in `proofs/Proofs/Philosophers.lean`.
-/
open PDD

namespace Spec.Philosophers

inductive Phase where
  | thinking | hungry | eating
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- Actions: philosopher `i` picks up its first fork / picks up its second fork and starts
eating / puts both forks down. -/
inductive Act where
  | pick (i : ℕ) | take (i : ℕ) | release (i : ℕ)
  deriving DecidableEq, Repr

/-- The lower-numbered of philosopher `i`'s two forks `i` and `(i+1) mod n`. -/
def firstFork (n i : ℕ) : ℕ := min i ((i + 1) % n)
/-- The higher-numbered of philosopher `i`'s two forks. -/
def secondFork (n i : ℕ) : ℕ := max i ((i + 1) % n)

/-! ## Definitions -/

/-- R1 (assumption): there are at least two philosophers. Every requirement below assumes it. -/
@[req "philosophers#R1"]
def EnoughPhilosophers (n : ℕ) : Prop := 2 ≤ n

instance (n : ℕ) : Decidable (EnoughPhilosophers n) := inferInstanceAs (Decidable (2 ≤ n))

/-- R2 (definition): philosopher `i` uses forks `i` and `(i+1) mod n`; `firstFork` is the
lower-numbered and `secondFork` the higher-numbered of the two, and (for at least two
philosophers) they are different forks. -/
@[req "philosophers#R2"]
def R2 : Prop :=
  ∀ n i, EnoughPhilosophers n → i < n →
    ({firstFork n i, secondFork n i} : Finset ℕ) = {i, (i + 1) % n} ∧
    firstFork n i < secondFork n i

/-- R3 (definition): in state `s`, philosopher `i` holds fork `f` iff it is hungry and `f` is its
first fork, or it is eating and `f` is either of its forks. -/
@[req "philosophers#R3"]
def Holds (n : ℕ) (s : List Phase) (i f : ℕ) : Prop :=
  (s[i]? = some .hungry ∧ f = firstFork n i) ∨
  (s[i]? = some .eating ∧ (f = firstFork n i ∨ f = secondFork n i))

/-- R5 (definition): fork `f` is free when none of the `n` philosophers holds it. -/
@[req "philosophers#R5"]
def Free (n : ℕ) (s : List Phase) (f : ℕ) : Prop := ∀ j < n, ¬ Holds n s j f

/-- R4 (definition): initially all `n` philosophers are thinking. -/
@[req "philosophers#R4"]
def Init (n : ℕ) (s : List Phase) : Prop := s = List.replicate n .thinking

/-- R6 (definition): the moves. Philosopher `i` (`i < n`) may
* `pick i`: if thinking and its first (lower-numbered) fork is free, become hungry;
* `take i`: if hungry and its second (higher-numbered) fork is free, start eating;
* `release i`: if eating, put both forks down and think.
Nobody else changes phase. -/
@[req "philosophers#R6"]
def Step (n : ℕ) (s : List Phase) (a : Act) (t : List Phase) : Prop :=
  match a with
  | .pick i => i < n ∧ s[i]? = some .thinking ∧ Free n s (firstFork n i) ∧ t = s.set i .hungry
  | .take i => i < n ∧ s[i]? = some .hungry ∧ Free n s (secondFork n i) ∧ t = s.set i .eating
  | .release i => i < n ∧ s[i]? = some .eating ∧ t = s.set i .thinking

/-! ## Executable model -/

instance (n : ℕ) (s : List Phase) (i f : ℕ) : Decidable (Holds n s i f) :=
  inferInstanceAs (Decidable (_ ∨ _))
instance (n : ℕ) (s : List Phase) (f : ℕ) : Decidable (Free n s f) :=
  inferInstanceAs (Decidable (∀ j < n, _))

/-- Successors of `s`: every move any philosopher can make. -/
def next (n : ℕ) (s : List Phase) : List (Act × List Phase) :=
  (List.range n).flatMap fun i =>
    match (s[i]? : Option Phase) with
    | some Phase.thinking =>
      if decide (Free n s (firstFork n i)) then [(Act.pick i, s.set i Phase.hungry)] else []
    | some Phase.hungry =>
      if decide (Free n s (secondFork n i)) then [(Act.take i, s.set i Phase.eating)] else []
    | some Phase.eating => [(Act.release i, s.set i Phase.thinking)]
    | none => []

/-- The table of `n` philosophers as an executable transition system. -/
def table (n : ℕ) : ExecLTS (List Phase) Act where
  init := [List.replicate n .thinking]
  next := next n

/-- E1 (model): the executable table has exactly the initial state of R4 and exactly the moves
of R6. -/
@[req "philosophers#E1"]
def E1 : Prop :=
  ∀ n, (∀ s, (table n).toLTS.init s ↔ Init n s) ∧
    ∀ s a t, (table n).toLTS.step s a t ↔ Step n s a t

/-! ## Requirements -/

/-- R7: for any table of at least two philosophers, in every reachable state a fork (numbered
`0 … n−1`) is never held by two different philosophers. -/
@[req "philosophers#R7"]
def R7 : Prop :=
  ∀ n, EnoughPhilosophers n → (table n).toLTS.Invariant fun s =>
    ∀ i < n, ∀ j < n, ∀ f < n, Holds n s i f → Holds n s j f → i = j

/-- R8: for any table of at least two philosophers, the system never gets stuck: in every
reachable state some philosopher can make a move. -/
@[req "philosophers#R8"]
def R8 : Prop :=
  ∀ n, EnoughPhilosophers n → (table n).toLTS.DeadlockFree fun _ => False

/-! ## Liveness (PDD.Live) -/

/-- R11 (assumption): the scheduler's fairness. Putting forks down (`release i`) is weakly fair
for every philosopher (an eating philosopher is not ignored forever; this is R9), and picking up
the second fork (`take i`) is strongly fair (a hungry philosopher whose second fork keeps becoming
free eventually gets it). Picking up the first fork is not assumed fair: thinkers may think
forever. -/
def fairness (n : ℕ) : Fairness Act where
  weak := (List.range n).map fun i a => decide (a = .release i)
  strong := (List.range n).map fun i a => decide (a = .take i)

/-- R11 (assumption, as a checkable statement): the fairness above, spelled out per philosopher. -/
@[req "philosophers#R11"]
def R11 : Prop :=
  ∀ n i, i < n → (fun a => decide (a = Act.release i)) ∈ (fairness n).weak ∧
    (fun a => decide (a = Act.take i)) ∈ (fairness n).strong

/-- R10 (starvation freedom): for any table of at least two philosophers, under the fairness of
R11, every hungry philosopher eventually eats. -/
@[req "philosophers#R10"]
def R10 : Prop :=
  ∀ n i, EnoughPhilosophers n → i < n →
    (table n).toLTS.LeadsTo (fairness n) (fun s => s[i]? = some .hungry) (fun s => s[i]? = some .eating)

/-- R12 (R9 made checkable): under the fairness of R11, an eating philosopher eventually puts its
forks down and thinks. -/
@[req "philosophers#R12"]
def R12 : Prop :=
  ∀ n i, EnoughPhilosophers n → i < n →
    (table n).toLTS.LeadsTo (fairness n) (fun s => s[i]? = some .eating) (fun s => s[i]? = some .thinking)

end Spec.Philosophers

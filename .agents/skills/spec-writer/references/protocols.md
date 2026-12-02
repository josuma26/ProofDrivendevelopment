# Protocol-level requirements (PDD.LTS)

Use this when a design describes interacting components, phases/states, or "never / always /
eventually" behaviour over time: concurrency, protocols, controllers (robot E-stop), state diagrams.

## Model
- State type `S` (often a `List` of per-component phases); actions `A` (an inductive of moves).
- A **readable relational step** `@[req] def Step (…) (s : S) (a : A) (t : S) : Prop` and
  `@[req] def Init`. These are what the user approves.
- An **executable** `table … : ExecLTS S A` (initial-state list, successor function) for
  exploration, tied to `Init`/`Step` by an oracle-style requirement (`kind: oracle`, like
  philosophers E1): `∀ …, (∀ s, E.toLTS.init s ↔ Init … s) ∧ ∀ s a t, E.toLTS.step s a t ↔ Step … s a t`.
- Derive facts from the state rather than storing them twice (e.g. who holds a fork is computed
  from phases), so "never held twice" is a real invariant, not true by construction.

## Requirements
- Safety ("never", "always", "at most one"): `E.toLTS.Invariant (fun s => …)`.
- No deadlock ("never gets stuck"): `E.toLTS.DeadlockFree final`. Ask what counts as an
  accepted final state (`fun _ => False` if none).
- Parameterised systems: state for **all** sizes, `∀ n, Assumption n → …`. Falsify
  instantiates `n = 0 … 6` (small-scope hypothesis) and explores each instance exhaustively.
- Liveness ("eventually", "every request is answered"): `M.LeadsTo F P Q` (PDD.Live) — on every
  infinite execution fair w.r.t. `F`, each `P` state is followed by a `Q` state. Always ask which
  **fairness** the scheduler guarantees; write it as `F : Fairness A` (`weak`/`strong` lists of
  `A → Bool` action classes) and as its own `assumption` requirement (a membership `Prop`), so
  the reviewer approves the fairness separately. Without fairness most liveness claims are
  false. Weak = "continuously enabled ⇒ eventually taken"; strong = "enabled infinitely often ⇒
  taken" (needed when a competitor can repeatedly disable the action, e.g. a shared fork).
- Executions are infinite, so pair liveness with `DeadlockFree` (else it is vacuous on stuck runs).
- Falsify: `#pdd_explore` searches for a **fair lasso** (a reachable cycle avoiding `Q`, fair
  for `F`). Validate with mutants that drop or weaken one fairness class: each must give a lasso.

## Testability
- Every quantifier inside an invariant must be bounded (`∀ f < n`, not `∀ f : ℕ`), and named
  predicates need `Decidable` instances (`inferInstanceAs`), so `#pdd_explore` can evaluate them.
- `S` needs `DecidableEq`, `Hashable`, `Repr` (and `Inhabited` for `LeadsTo`); `A` needs `Repr` (`deriving`).
- Sanity-check the explorer with a **mutant** (e.g. the naive protocol). It must produce a
  counterexample trace, otherwise the property or the model is too weak.

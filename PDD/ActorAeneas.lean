import Aeneas
import PDD.Actor
/-!
# PDD.ActorAeneas — `#pdd_actor` for Rust code extracted by Aeneas

Aeneas's `Result` is an interaction tree (not an inductive), read through `Result.match`. These
lemmas let `#pdd_actor` state the transition system of a Rust actor in terms of the code
(`step s m = ok (some t)`, `init = ok s`): a panic, divergence or `None` refuses the message.
-/
open Aeneas Aeneas.Std

namespace PDD.Actor

/-- Exploring a Rust actor's states (`#pdd_explore`) hashes them: machine integers hash their value. -/
instance {ty : UScalarTy} : Hashable (UScalar ty) := ⟨fun x => hash x.val⟩
instance {ty : IScalarTy} : Hashable (IScalar ty) := ⟨fun x => hash x.val⟩

/-- A Rust `-> Option<S>` step as an `Option`: a panic, divergence or `None` refuses the message. -/
def rsStepOpt {S : Type} (r : Result (Option S)) : Option S :=
  match r.match with | .ok (some t) => some t | _ => none
/-- A Rust `-> S` step as an `Option`: a panic or divergence refuses the message. -/
def rsStep {S : Type} (r : Result S) : Option S :=
  match r.match with | .ok t => some t | _ => none
/-- A Rust `fn init() -> S`: its state, unless it panics. -/
def rsInit {S : Type} (r : Result S) : List S :=
  match r.match with | .ok s => [s] | _ => []

theorem aeneas_step_opt {S : Type} (r : Result (Option S)) (t : S) : rsStepOpt r = some t ↔ r = .ok (some t) := by
  unfold rsStepOpt
  cases r with
  | ret a => cases a <;> simp [Result.ok.injEq]
  | vis i k => simp [ok_not_vis]
  | div => simp

theorem aeneas_step {S : Type} (r : Result S) (t : S) : rsStep r = some t ↔ r = .ok t := by
  unfold rsStep
  cases r with
  | ret a => simp [Result.ok.injEq]
  | vis i k => simp [ok_not_vis]
  | div => simp

theorem aeneas_init {S : Type} (r : Result S) (s : S) : s ∈ rsInit r ↔ r = .ok s := by
  unfold rsInit
  cases r with
  | ret a => simp [Result.ok.injEq, eq_comm]
  | vis i k => simp [ok_not_vis]
  | div => simp

end PDD.Actor

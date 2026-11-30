import Aeneas
/-!
# PDD.Refine — relating extracted Rust code to abstract mathematical models

Two-layer specs (D4): requirements are stated against a pure mathematical model
(e.g. `Nat.factorial`, Mathlib `Matrix`), and `Implements` says the Rust function
refines that model through abstraction maps.

This file is backend-agnostic in spirit: only `Result` / `⦃ ⦄` come from Aeneas, so a
future backend (D5) only needs to provide the same notions.
-/
namespace PDD
open Aeneas Aeneas.Std

/-- The Rust function `impl` implements the mathematical function `model` on all inputs whose
abstraction satisfies `pre`: it terminates without panicking and its result abstracts to
`model (absIn x)`. -/
def Implements {C D A B : Type} (absIn : C → A) (absOut : D → B) (pre : A → Prop)
    (impl : C → Result D) (model : A → B) : Prop :=
  ∀ x, pre (absIn x) → impl x ⦃ r => absOut r = model (absIn x) ⦄

/-- `r` is a panic / failure (any error). -/
def Fails {α : Type} (r : Result α) : Prop := ∃ e, r = .fail e

/-- The Rust function panics exactly on inputs satisfying `bad`, and implements `model` otherwise. -/
def ImplementsTotal {C D A B : Type} (absIn : C → A) (absOut : D → B) (bad : A → Prop)
    (impl : C → Result D) (model : A → B) : Prop :=
  Implements absIn absOut (fun a => ¬ bad a) impl model ∧
  ∀ x, bad (absIn x) → Fails (impl x)

/-- Two Rust functions are observationally equivalent (same result, same panics). -/
def Equivalent {C D : Type} (f g : C → Result D) : Prop := ∀ x, f x = g x

theorem Implements.mono {C D A B : Type} {absIn : C → A} {absOut : D → B} {p q : A → Prop}
    {impl : C → Result D} {model : A → B}
    (h : Implements absIn absOut p impl model) (hq : ∀ a, q a → p a) :
    Implements absIn absOut q impl model :=
  fun x hx => h x (hq _ hx)

end PDD

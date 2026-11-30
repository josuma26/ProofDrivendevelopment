import PDD
import Gen.Factorial
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic
/-!
# Spec: factorial   (from design/factorial.md, requirements in design/factorial.reqs.md)

Abstract model: Mathlib `Nat.factorial`. Rust `u64` abstracts to `ℕ` via `.val`.
This file contains *statements only*; proofs live in `proofs/Proofs/Factorial.lean`.
-/
open Aeneas Aeneas.Std

namespace Spec.Factorial

/-- R1 (definition): our model `Nat.factorial` is the product `1 × 2 × … × n`, and `0! = 1`.
Validates that the chosen Mathlib model matches the English definition. -/
@[req "factorial#R1"]
def R1 : Prop :=
  Nat.factorial 0 = 1 ∧ ∀ n : ℕ, Nat.factorial n = ∏ i ∈ Finset.range n, (i + 1)

/-- R2: if `n!` fits in a u64, `factorial` returns exactly `n!` (no panic). -/
@[req "factorial#R2"]
def R2 : Prop :=
  PDD.Implements (·.val) (·.val) (fun n => n.factorial ≤ U64.max)
    factorial.factorial Nat.factorial

/-- R3: the iterative implementation satisfies the same contract as R2. -/
@[req "factorial#R3"]
def R3 : Prop :=
  PDD.Implements (·.val) (·.val) (fun n => n.factorial ≤ U64.max)
    factorial.factorial_iter Nat.factorial

end Spec.Factorial

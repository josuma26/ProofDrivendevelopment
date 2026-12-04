import Spec.Factorial
import Mathlib.Data.Nat.Factorial.BigOperators
open Aeneas Aeneas.Std Result

/-! Hand-written M0 spec & proofs for `rust/factorial`.
Abstract model: Mathlib's `Nat.factorial`. -/

namespace factorial

/-- Recursive version: if `n!` fits in a `u64`, the Rust function returns exactly `n!`. -/
theorem factorial_spec (n : U64) (h : n.val.factorial ≤ U64.max) :
    factorial n ⦃ r => r.val = n.val.factorial ⦄ := by
  unfold factorial
  split
  · simp_all
  · have hpos : 0 < n.val := by scalar_tac
    have hfac : (n.val - 1).factorial ≤ n.val.factorial :=
      Nat.factorial_le (Nat.sub_le _ _)
    step as ⟨ i, hi ⟩
    step as ⟨ i1, hi1 ⟩
    step as ⟨ r, hr ⟩
    · rw [hi1, hi, Nat.mul_factorial_pred hpos.ne']; exact h
    · rw [hr, hi1, hi, Nat.mul_factorial_pred hpos.ne']
termination_by n.val
decreasing_by scalar_decr_tac

/-- Loop spec: with invariant `acc = (i-1)!` and `1 ≤ i ≤ n+1`, the loop returns `n!`. -/
theorem factorial_iter_loop_spec (n acc i : U64) (h : n.val.factorial ≤ U64.max)
    (hi1 : 1 ≤ i.val) (hin : i.val ≤ n.val + 1) (hacc : acc.val = (i.val - 1).factorial) :
    factorial_iter_loop n acc i ⦃ r => r.val = n.val.factorial ⦄ := by
  unfold factorial_iter_loop
  apply loop.spec_decr_nat
    (measure := fun (p : U64 × U64) => n.val + 1 - p.2.val)
    (inv := fun (p : U64 × U64) =>
      1 ≤ p.2.val ∧ p.2.val ≤ n.val + 1 ∧ p.1.val = (p.2.val - 1).factorial)
  · rintro ⟨acc, i⟩ ⟨hi1, hin, hacc⟩
    simp only at hi1 hin hacc
    simp only [factorial_iter_loop.body]
    split
    · rename_i hle
      have hfi : i.val.factorial ≤ n.val.factorial := Nat.factorial_le (by scalar_tac)
      have hmul : acc.val * i.val = i.val.factorial := by
        rw [hacc, Nat.mul_comm, Nat.mul_factorial_pred (by omega)]
      -- `n! ≤ U64.max` forces `n < U64.max`, so `i + 1` cannot overflow
      have hnlt : n.val < U64.max := by
        by_contra hc
        have h3 : 3 ≤ n.val := by scalar_tac
        have := Nat.lt_factorial_self h3
        omega
      step as ⟨ acc1, hacc1 ⟩
      step as ⟨ i2, hi2 ⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [hacc1, hmul, hi2]; simp
    · rename_i hgt
      simp only [WP.spec_ok]
      have : i.val = n.val + 1 := by scalar_tac
      rw [hacc, this]; simp
  · exact ⟨hi1, hin, hacc⟩

/-- Iterative version, same contract. -/
theorem factorial_iter_spec (n : U64) (h : n.val.factorial ≤ U64.max) :
    factorial_iter n ⦃ r => r.val = n.val.factorial ⦄ := by
  unfold factorial_iter
  exact factorial_iter_loop_spec n 1#u64 1#u64 h (by simp) (by simp) (by simp)

end factorial

/-! ## Discharging the spec obligations -/

theorem Spec.Factorial.R1_proof : Spec.Factorial.R1 :=
  ⟨rfl, fun n => (Finset.prod_range_add_one_eq_factorial n).symm⟩

theorem Spec.Factorial.R2_proof : Spec.Factorial.R2 :=
  fun n h => factorial.factorial_spec n h

theorem Spec.Factorial.R3_proof : Spec.Factorial.R3 :=
  fun n h => factorial.factorial_iter_spec n h

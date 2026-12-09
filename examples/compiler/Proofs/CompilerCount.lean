import Proofs.Compiler
/-!
# Proofs: compiler — the compiler's integers (sizes, counts) and C3
-/
open PDD ml.josc Syntax Spec.Compiler

namespace Proofs.CompilerCount

theorem toInt_add (a b : ML.int) (h : -(2 ^ 62) ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt < 2 ^ 62) :
    (a + b).toInt = a.toInt + b.toInt := by
  show (a.bv + b.bv).toInt = _
  rw [BitVec.toInt_add, Int.bmod_def]; simp only [ML.int.toInt] at h ⊢; split <;> omega

theorem toInt_sub (a b : ML.int) (h : -(2 ^ 62) ≤ a.toInt - b.toInt ∧ a.toInt - b.toInt < 2 ^ 62) :
    (a - b).toInt = a.toInt - b.toInt := by
  show (a.bv - b.bv).toInt = _
  rw [BitVec.toInt_sub, Int.bmod_def]; simp only [ML.int.toInt] at h ⊢; split <;> omega

theorem toInt_mul (a b : ML.int) (h : -(2 ^ 62) ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt < 2 ^ 62) :
    (a * b).toInt = a.toInt * b.toInt := by
  show (a.bv * b.bv).toInt = _
  rw [BitVec.toInt_mul, Int.bmod_def]; simp only [ML.int.toInt] at h ⊢; split <;> omega

theorem toInt_lit (n : Nat) (h : n < 2 ^ 62) : (OfNat.ofNat n : ML.int).toInt = n := ML.int.toInt_ofNat_of_lt n h

theorem one_toInt : ML.int.toInt 1 = 1 := by decide
theorem zero_toInt : ML.int.toInt 0 = 0 := by decide

/-- The largest count: 2^27. -/
notation "M" => (134217728 : Int)

theorem max_toInt : Codegen.max_constructs.toInt = M := by
  unfold Codegen.max_constructs; exact toInt_lit _ (by norm_num)

theorem cap_toInt (n : ML.int) : (Codegen.cap n).toInt = min n.toInt M := by
  unfold Codegen.cap
  have hM := max_toInt
  by_cases h : n ≥ Codegen.max_constructs
  · rw [if_pos h]; rw [ge_iff_le, ML.int.le_def, hM] at h; rw [hM]; omega
  · rw [if_neg h]; rw [ge_iff_le, ML.int.le_def, hM] at h; omega

theorem add_fits (a b : ML.int) (x y : Int) (ha : a.toInt = x) (hb : b.toInt = y)
    (h : -(2 ^ 62) ≤ x + y ∧ x + y < 2 ^ 62) : (a + b).toInt = x + y := by
  rw [toInt_add a b (by rw [ha, hb]; exact h), ha, hb]

theorem pos (e : expr) : 1 ≤ constructs e := by cases e <;> simp [constructs] <;> omega

mutual
/-- The compiler's count is the number of constructs, stopping at 2^27. -/
theorem constructs_eq (e : expr) : (Codegen.constructs e).toInt = min (constructs e : Int) M := by
  match e with
  | .Nat _ | .Bool _ | .Unit | .Var _ => simp [Codegen.constructs, constructs, one_toInt]
  | .Binop _ a b | .Let _ _ a b | .App a b =>
    have iha := constructs_eq a; have ihb := constructs_eq b
    simp only [Codegen.constructs, constructs, cap_toInt]
    have := pos a; have := pos b
    rw [add_fits _ _ _ _ (add_fits _ _ _ _ one_toInt iha (by omega)) ihb (by omega)]; push_cast; omega
  | .Not a | .Fun _ _ a =>
    have ih := constructs_eq a
    simp only [Codegen.constructs, constructs, cap_toInt]
    have := pos a
    rw [add_fits _ _ _ _ one_toInt ih (by omega)]; push_cast; omega
  | .If c a b =>
    have ihc := constructs_eq c; have iha := constructs_eq a; have ihb := constructs_eq b
    simp only [Codegen.constructs, constructs, cap_toInt]
    have := pos a; have := pos b; have := pos c
    rw [add_fits _ _ _ _ (add_fits _ _ _ _ (add_fits _ _ _ _ one_toInt ihc (by omega)) iha (by omega)) ihb
      (by omega)]; push_cast; omega
  | .Letrec defs b =>
    have ihd := constructs_defs_eq defs; have ihb := constructs_eq b
    simp only [Codegen.constructs, constructs, cap_toInt]
    have := pos b
    have : (0 : Int) ≤ constructsDefs defs := by omega
    rw [add_fits _ _ _ _ (add_fits _ _ _ _ one_toInt ihd (by omega)) ihb (by omega)]; push_cast; omega

theorem constructs_defs_eq (defs : List (String × ty × expr)) :
    (Codegen.constructs_defs defs).toInt = min (constructsDefs defs : Int) M := by
  match defs with
  | [] => simp [Codegen.constructs_defs, constructsDefs, zero_toInt]
  | (_, _, d) :: rest =>
    have ihd := constructs_eq d; have ihr := constructs_defs_eq rest
    simp only [Codegen.constructs_defs, constructsDefs, cap_toInt]
    have := pos d
    have : (0 : Int) ≤ constructsDefs rest := by omega
    rw [add_fits _ _ _ _ ihd ihr (by omega)]; push_cast; omega
end

theorem small_iff (e : expr) : ¬ (Codegen.constructs e ≥ Codegen.max_constructs) ↔ constructs e < 2 ^ 27 := by
  rw [ge_iff_le, ML.int.le_def, max_toInt, constructs_eq]; omega

theorem type_code_eq (t : ty) : Codegen.type_code t = ML.int.ofInt (typeCode t) := by
  cases t
  all_goals first | decide | (simp only [Codegen.type_code, typeCode]; decide)

theorem _root_.Spec.Compiler.C3_proof : Spec.Compiler.C3 := by
  intro e code tc h
  unfold Codegen.compile at h
  cases ht : Typecheck.type_of [] e with
  | Error _ => simp [ht] at h
  | Ok t =>
    simp only [ht] at h
    split_ifs at h
    refine ⟨t, Proofs.Compiler.sound [] e t ht, ?_⟩
    cases t <;> simp only at h <;> (try cases h) <;>
      (split at h <;> simp only [ML.result.Ok.injEq, Prod.mk.injEq, reduceCtorEq] at h) <;>
      exact ⟨rfl, by rw [← h.2, type_code_eq]⟩

end Proofs.CompilerCount

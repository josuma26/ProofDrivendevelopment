import Spec.Prelude
/-! Proofs for `Spec.Prelude` (dates). P3/P4 (calendar round trips) are open: `omega` is
incomplete on Hinnant's nested divisions; they are falsify-tested and cross-checked against
JavaScript `Date` on 41,743 days (notes/verification-gaps.md G13). -/

namespace Proofs.Prelude
open PDD ts.prelude Spec.Prelude

theorem _root_.Spec.Prelude.P1_proof : Spec.Prelude.P1 := by
  intro a b hb
  unfold floorDiv
  have h1 : ¬ b ≤ 0 := by omega
  have e := Int.tmod_add_tdiv_mul a b
  have l1 := Int.tmod_lt_of_pos a hb
  have l2 := Int.lt_tmod_of_pos a hb
  simp only [h1, decide_false, Bool.false_eq_true, ite_false]
  split
  · next h => simp at h; constructor <;> nlinarith
  · next h => simp at h; constructor <;> nlinarith

theorem _root_.Spec.Prelude.P2_proof : Spec.Prelude.P2 := by
  intro a b hb
  have := P1_proof a b hb
  unfold floorMod
  constructor <;> nlinarith

theorem _root_.Spec.Prelude.P5_proof : Spec.Prelude.P5 := fun t => P2_proof (t.day + 4) 7 (by norm_num)

theorem _root_.Spec.Prelude.P6_proof : Spec.Prelude.P6 := by
  intro t a b; simp [addDays]; ring

theorem _root_.Spec.Prelude.P7_proof : Spec.Prelude.P7 := by
  intro x y off h
  have hx := P1_proof (x.ms + off * 60000) 86400000 (by norm_num)
  have hy := P1_proof (y.ms + off * 60000) 86400000 (by norm_num)
  simp only [localDate]
  by_contra hc
  push_neg at hc
  nlinarith

end Proofs.Prelude

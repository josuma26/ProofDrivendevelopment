import Spec.Regexdemo
/-! Proofs for `Spec.Regexdemo`: through the verified matcher (`PDD.Regex.accepts_iff`). -/
namespace Proofs.Regexdemo
open PDD PDD.Regex ts.regexdemo Spec.Regexdemo

theorem _root_.Spec.Regexdemo.R1_proof : Spec.Regexdemo.R1 := by
  intro s h c hc
  unfold isPlainAmount at h
  have hm := (test_anchored _ (PDD.Str.trim s)).mp h
  obtain ⟨k, hk, hkc⟩ := chars_of_matches hm c hc
  simp only [classes, List.cons_append, List.nil_append, List.append_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp only [Cls.has, inRanges, List.any_cons, List.any_nil,
    Bool.or_false, Bool.and_eq_true, decide_eq_true_eq, Bool.false_and, Bool.or_false, Bool.false_eq_true,
    if_false] at hkc
  all_goals first
    | exact Or.inl ⟨hkc.1, hkc.2⟩
    | exact Or.inr (Char.le_antisymm hkc.2 hkc.1)

theorem _root_.Spec.Regexdemo.R2_proof : Spec.Regexdemo.R2 := by
  intro s h
  unfold isHexColor at h
  have hm := (test_anchored _ s).mp h
  obtain ⟨u, v, hu, hv, hs⟩ := seq_inv hm
  obtain ⟨c0, rfl, hc0⟩ := cls_inv hu
  have h0 : c0 = '#' := by
    simp only [Cls.has, inRanges, List.any_cons, List.any_nil, Bool.or_false, Bool.false_and,
      Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hc0
    exact Char.le_antisymm hc0.2 hc0.1
  subst h0
  refine ⟨v, hs, length_of_matches hv (by rfl), fun c hc => ?_⟩
  obtain ⟨k, hk, hkc⟩ := chars_of_matches hv c hc
  simp only [classes, List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil,
    or_false, or_self] at hk
  subst hk
  simp only [Cls.has, inRanges, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Bool.false_eq_true, ite_false, Bool.false_and] at hkc
  rcases hkc with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

end Proofs.Regexdemo

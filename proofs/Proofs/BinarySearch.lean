import Spec.BinarySearch
open Aeneas Aeneas.Std Result

/-! Proofs for `Spec.BinarySearch` (approved: R2, R4). -/

namespace binary_search
open Spec.BinarySearch

/-- Loop invariant: `[lo, hi)` is a valid window and the target is not outside it. -/
def Inv (a : Slice U32) (target : U32) (lo hi : Usize) : Prop :=
  lo.val ≤ hi.val ∧ hi.val ≤ a.length ∧
  ∀ j (hj : j < a.length), (j < lo.val ∨ hi.val ≤ j) → a.val[j] ≠ target

/-- One loop spec for both outcomes: `some i` holds the target, `none` means absent. -/
theorem binary_search_loop_spec (a : Slice U32) (target : U32) (lo hi : Usize)
    (hs : Sorted a) (hinv : Inv a target lo hi) :
    binary_search_loop a target lo hi ⦃ r =>
      match r with
      | some i => a.val[i.val]? = some target
      | none => target ∉ a.val ⦄ := by
  unfold binary_search_loop
  apply loop.spec_decr_nat
    (measure := fun (p : Usize × Usize) => p.2.val - p.1.val)
    (inv := fun (p : Usize × Usize) => Inv a target p.1 p.2)
  · rintro ⟨lo, hi⟩ ⟨hlohi, hhi, hout⟩
    simp only at hlohi hhi hout
    simp only [binary_search_loop.body]
    split
    · rename_i hlt
      step as ⟨ d, hd ⟩
      step as ⟨ h2, hh2 ⟩
      step as ⟨ mid, hmid ⟩
      step as ⟨ v, hv ⟩
      split
      · rename_i heq
        simp only [WP.spec_ok]
        have hm : mid.val < a.length := by scalar_tac
        rw [List.getElem?_eq_getElem hm]; simp [← heq, hv]
      · split
        · rename_i hne hvlt
          step as ⟨ lo1, hlo1 ⟩
          refine ⟨⟨by scalar_tac, hhi, ?_⟩, by scalar_tac⟩
          intro j hj hjo
          rcases hjo with hjo | hjo
          · -- j ≤ mid: a[j] ≤ a[mid] = v < target
            by_cases hjl : j < lo.val
            · exact hout j hj (Or.inl hjl)
            have hm : mid.val < a.length := by scalar_tac
            have hle : (a.val[j]).val ≤ (a.val[mid.val]).val := by
              rcases Nat.lt_or_eq_of_le (show j ≤ mid.val by scalar_tac) with h | h
              · exact List.Pairwise.rel_getElem_of_lt hj hm hs h
              · simp [h]
            intro hj'; rw [← hv, hj'] at hle; scalar_tac
          · exact hout j hj (Or.inr hjo)
        · rename_i hne hvge
          simp only [WP.spec_ok]
          refine ⟨⟨by scalar_tac, by scalar_tac, ?_⟩, by scalar_tac⟩
          intro j hj hjo
          rcases hjo with hjo | hjo
          · exact hout j hj (Or.inl hjo)
          · -- j ≥ mid: target < v = a[mid] ≤ a[j]
            have hm : mid.val < a.length := by scalar_tac
            have hle : (a.val[mid.val]).val ≤ (a.val[j]).val := by
              rcases Nat.lt_or_eq_of_le hjo with h | h
              · exact List.Pairwise.rel_getElem_of_lt hm hj hs h
              · simp [h]
            have hvt : v ≠ target := hne
            intro hj'; rw [← hv, hj'] at hle
            have : target.val ≠ v.val := fun h => hvt (by scalar_tac)
            scalar_tac
    · rename_i hge
      simp only [WP.spec_ok]
      intro hmem
      obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp hmem
      exact hout j hj (by scalar_tac) hjt
  · exact hinv

theorem binary_search_spec (a : Slice U32) (target : U32) (hs : Sorted a) :
    binary_search a target ⦃ r =>
      match r with
      | some i => a.val[i.val]? = some target
      | none => target ∉ a.val ⦄ := by
  unfold binary_search
  apply binary_search_loop_spec a target _ _ hs
  refine ⟨by simp, by simp, ?_⟩
  intro j hj hjo; simp [Slice.length] at hjo hj; omega

end binary_search

open binary_search in
theorem Spec.BinarySearch.R2_proof : Spec.BinarySearch.R2 := by
  intro a target hs hmem
  apply WP.spec_mono (binary_search_spec a target hs)
  rintro (_ | i) h
  · exact absurd hmem h
  · exact ⟨i, rfl, h⟩

open binary_search in
theorem Spec.BinarySearch.R4_proof : Spec.BinarySearch.R4 := by
  intro a target hs hnot
  apply WP.spec_mono (binary_search_spec a target hs)
  rintro (_ | i) h
  · rfl
  · exact absurd (List.mem_of_getElem? h) hnot

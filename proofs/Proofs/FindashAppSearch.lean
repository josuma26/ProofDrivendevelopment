import Spec.FindashApp
import Mathlib.Data.String.Basic
/-! Proofs for `Spec.FindashApp.SR1`, `SR2`, `Y1`: search filters and report years (src/core/search.ts). -/
namespace Proofs.FindashAppSearch
open PDD ts.findash_app Spec.FindashApp

theorem _root_.Spec.FindashApp.SR1_proof : Spec.FindashApp.SR1 := by
  intro t; rfl

theorem _root_.Spec.FindashApp.SR2_proof : Spec.FindashApp.SR2 := by
  intro q t g hg
  unfold matchesTag; simp [hg]

def addYear (s : JsSet String) (d : String) : JsSet String := s.add (PDD.Str.slice d 0 (some 4))

theorem years_forIn (dates : List String) : ∀ acc : JsSet String,
    (forIn (m := Id) dates acc fun d r => pure (ForInStep.yield (JsSet.add r (PDD.Str.slice d 0 (some 4))))) =
      dates.foldl addYear acc := by
  induction dates with
  | nil => intro acc; rfl
  | cons d ds ih => intro acc; rw [List.forIn_cons]; exact ih _

theorem add_mem (s : JsSet String) (x y : String) : y ∈ (s.add x).elems ↔ y ∈ s.elems ∨ y = x := by
  unfold JsSet.add JsSet.has
  split
  · rename_i h
    simp at h
    constructor
    · intro hy; exact Or.inl hy
    · rintro (hy | rfl); exact hy; exact h
  · simp

theorem add_nodup (s : JsSet String) (x : String) (h : s.elems.Nodup) : (s.add x).elems.Nodup := by
  unfold JsSet.add JsSet.has
  split
  · exact h
  · rename_i hx
    simp at hx
    refine List.nodup_append.mpr ⟨h, List.nodup_singleton _, ?_⟩
    intro a ha b hb hab; simp at hb; subst hb; subst hab; exact hx ha

theorem fold_years (dates : List String) : ∀ s : JsSet String, s.elems.Nodup →
    (dates.foldl addYear s).elems.Nodup ∧
    ∀ y, y ∈ (dates.foldl addYear s).elems ↔ y ∈ s.elems ∨ ∃ d ∈ dates, PDD.Str.slice d 0 (some 4) = y := by
  induction dates with
  | nil => intro s h; simp [h]
  | cons d ds ih =>
    intro s h
    obtain ⟨h1, h2⟩ := ih (addYear s d) (add_nodup _ _ h)
    refine ⟨h1, fun y => ?_⟩
    simp only [List.foldl_cons]
    rw [h2, addYear, add_mem]
    constructor
    · rintro ((hy | rfl) | ⟨d', hd', rfl⟩)
      · exact Or.inl hy
      · exact Or.inr ⟨d, by simp, rfl⟩
      · exact Or.inr ⟨d', by simp [hd'], rfl⟩
    · rintro (hy | ⟨d', hd', rfl⟩)
      · exact Or.inl (Or.inl hy)
      · rcases List.mem_cons.mp hd' with rfl | hd'
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨d', hd', rfl⟩

def yle (a b : String) : Bool := decide ((if decide (a > b) = true then (-1 : Int) else if decide (a < b) = true then 1 else 0) ≤ 0)

theorem yle_iff (a b : String) : yle a b = true ↔ b ≤ a := by
  unfold yle
  by_cases h1 : b < a
  · simp [h1, le_of_lt h1]
  · by_cases h2 : a < b
    · simp [h1, h2, not_le.mpr h2]
    · simp [h1, h2]; exact le_of_eq (le_antisymm (not_lt.mp h2) (not_lt.mp h1))

theorem _root_.Spec.FindashApp.Y1_proof : Spec.FindashApp.Y1 := by
  intro dates
  have he : yearsDesc dates = List.mergeSort (dates.foldl addYear JsSet.empty).elems yle := by
    unfold yearsDesc; simp only [Id.run]; rw [years_forIn]; rfl
  obtain ⟨hn, hm⟩ := fold_years dates JsSet.empty List.nodup_nil
  rw [he]
  refine ⟨?_, fun y => ?_⟩
  · have hs := List.pairwise_mergeSort (le := yle)
      (fun a b c hab hbc => (yle_iff _ _).mpr (le_trans ((yle_iff _ _).mp hbc) ((yle_iff _ _).mp hab)))
      (fun a b => by
        rcases le_total a b with h | h
        · simp [(yle_iff b a).mpr h]
        · simp [(yle_iff a b).mpr h])
      (dates.foldl addYear JsSet.empty).elems
    have hnd := (List.mergeSort_perm (dates.foldl addYear JsSet.empty).elems yle).nodup_iff.mpr hn
    exact (hs.and hnd).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne ((yle_iff _ _).mp h1) (Ne.symm h2)
  · rw [List.mem_mergeSort, hm]; simp [JsSet.empty]
end Proofs.FindashAppSearch

import Spec.FindashApp
/-! Proofs for `Spec.FindashApp`: the rules hold for finance-dashboard's own `src/core` code. -/

namespace Proofs.FindashApp
open PDD ts.findash_app Spec.FindashApp

theorem foldl_sum {α : Type} (f : Int → α → Int) (g : α → Int) (hf : ∀ s x, f s x = s + g x) (c : Int)
    (xs : List α) : xs.foldl f c = c + (xs.map g).sum := by
  induction xs generalizing c with
  | nil => simp
  | cons x xs ih => simp [List.foldl, hf, ih]; ring

/-- Dropping accounts that contribute nothing leaves a sum unchanged. -/
theorem sum_filter_open (g : Holdings → Int) (hg : ∀ a, a.closed = true → g a = 0) (xs : List Holdings) :
    ((xs.filter fun a => !a.closed).map g).sum = (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => by_cases h : a.closed <;> simp [List.filter, h, hg, ih]

theorem classTotal_eq (accts : List Holdings) (k : AssetClass) :
    classTotal accts k = (accts.map (classPart · k)).sum := by
  unfold classTotal; exact (foldl_sum _ (classPart · k) (fun _ _ => rfl) 0 accts).trans (by simp)

theorem assetsOf_eq (accts : List Holdings) :
    assetsOf accts = (accts.map fun a => if (a.closed || isLiability a.type) = true then 0 else a.cents).sum := by
  unfold assetsOf; exact (foldl_sum _ _ (fun _ _ => rfl) 0 accts).trans (by simp)

theorem liabilitiesOf_eq (accts : List Holdings) :
    liabilitiesOf accts = (accts.map fun a => if (!a.closed && isLiability a.type) = true then a.cents else 0).sum := by
  unfold liabilitiesOf; exact (foldl_sum _ _ (fun _ _ => rfl) 0 accts).trans (by simp)

/-! ## A1 -/

theorem classTotal_open (accts : List Holdings) :
    classTotal (accts.filter fun a => !a.closed) = classTotal accts := by
  funext k
  rw [classTotal_eq, classTotal_eq, sum_filter_open]
  intro a h; simp [classPart, h]

theorem _root_.Spec.FindashApp.A1_proof : Spec.FindashApp.A1 := by
  intro accts
  have ha : assetsOf (accts.filter fun a => !a.closed) = assetsOf accts := by
    rw [assetsOf_eq, assetsOf_eq, sum_filter_open]; intro a h; simp [h]
  have hl : liabilitiesOf (accts.filter fun a => !a.closed) = liabilitiesOf accts := by
    rw [liabilitiesOf_eq, liabilitiesOf_eq, sum_filter_open]; intro a h; simp [h]
  simp only [portfolio, allocationOf, allocationOffsetOf, ha, hl, classTotal_open]

/-! ## A2 -/

theorem sum_ks_single (k₀ : AssetClass) (v : Int) :
    (assetClasses.map fun k => if (k₀ == k) = true then v else 0).sum = v := by
  cases k₀ <;> simp [assetClasses]

/-- One account's parts over all classes add up to its balance (0 when closed or a liability). -/
theorem classPart_sum (a : Holdings) :
    (assetClasses.map (classPart a)).sum = if (a.closed || isLiability a.type) = true then 0 else a.cents := by
  by_cases hl : (a.closed || isLiability a.type) = true
  · simp [assetClasses, classPart, hl]
  · rw [if_neg hl]
    by_cases hp : a.positions.any (fun _ => true) = true
    · have hparts : ∀ k, classPart a k =
          (a.positions.map fun p => if (p.assetClass == k) = true then p.cents else 0).sum +
            (if (k == AssetClass.cash) = true then a.cents - (a.positions.map (·.cents)).sum else 0) := by
        intro k
        unfold classPart remainder
        rw [if_neg hl, if_neg (by simpa using hp)]
        dsimp only
        rw [foldl_sum _ (fun p : Position => if (p.assetClass == k) = true then p.cents else 0) (fun _ _ => rfl),
          foldl_sum _ (fun p : Position => p.cents) (fun _ _ => rfl)]
        simp
      rw [show classPart a = _ from funext hparts, List.sum_map_add]
      have hpos : ∀ ps : List Position,
          (assetClasses.map fun k => (ps.map fun p => if (p.assetClass == k) = true then p.cents else 0).sum).sum =
            (ps.map (·.cents)).sum := by
        intro ps
        induction ps with
        | nil => simp [assetClasses]
        | cons p ps ih =>
          have h1 := sum_ks_single p.assetClass p.cents
          simp only [assetClasses, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at h1 ih ⊢
          linarith
      rw [hpos]
      simp [assetClasses]
    · have hnil : ∀ k, classPart a k = if (defaultClass a.type == k) = true then a.cents else 0 := by
        intro k; unfold classPart
        rw [if_neg hl, if_pos (by simpa using hp)]
      rw [show classPart a = _ from funext hnil]
      exact sum_ks_single _ _

theorem sum_classTotal (accts : List Holdings) :
    (assetClasses.map (classTotal accts)).sum = assetsOf accts := by
  rw [assetsOf_eq]
  induction accts with
  | nil => simp [assetClasses, classTotal_eq]
  | cons a rest ih =>
    have h1 : (assetClasses.map (classTotal (a :: rest))).sum =
        (assetClasses.map (classPart a)).sum + (assetClasses.map (classTotal rest)).sum := by
      simp only [classTotal_eq, List.map_cons, List.sum_cons, assetClasses, List.map_nil, List.sum_nil]; ring
    rw [h1, ih, classPart_sum]
    simp

theorem _root_.Spec.FindashApp.A2_proof : Spec.FindashApp.A2 := by
  intro accts
  simp only [portfolio, allocationOf, allocationOffsetOf]
  rw [foldl_sum _ (fun k => if classTotal accts k > 0 then 0 else classTotal accts k) (fun _ _ => by simp) 0,
    ← sum_classTotal]
  simp only [assetClasses, List.filter_cons, List.filter_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, decide_eq_true_eq]
  split_ifs <;> simp <;> ring

/-! ## A3 -/

theorem _root_.Spec.FindashApp.A3_proof : Spec.FindashApp.A3 := by
  intro ids accts i hi
  simp only [investmentItemIds, List.mem_filter, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', Bool.or_eq_true] at hi
  obtain ⟨_, a, ha, ⟨⟨hid, hc⟩, ht⟩⟩ := hi
  exact ⟨a, ha, hid, hc, ht⟩

end Proofs.FindashApp

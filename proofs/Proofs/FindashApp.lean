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

/-! ## S1–S3: the sync plan -/

theorem _root_.Spec.FindashApp.S1_proof : Spec.FindashApp.S1 := by
  intro known added modified removed t ht hk
  refine ⟨?_, fun h => h⟩
  simp only [planTxnChanges, List.mem_filter, List.mem_append, List.contains_iff_mem, decide_eq_true_eq]
  exact ⟨Or.inl ht, hk⟩

theorem _root_.Spec.FindashApp.S2_proof : Spec.FindashApp.S2 := by
  intro known added modified removed t ht hk hp
  have hc : ({ «from» := pendingOf t, «to» := t.id } : Carry) ∈ (planTxnChanges known added modified removed).carries := by
    simp only [planTxnChanges, List.mem_map, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
      beq_iff_eq, List.mem_append, List.contains_iff_mem, decide_eq_true_eq]
    exact ⟨t, ⟨ht, hp, t, ⟨Or.inl ht, hk⟩, rfl⟩, rfl⟩
  refine ⟨hc, ?_⟩
  intro hpk
  simp only [planTxnChanges, List.mem_filter, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hpk hc
  exact hpk.2 _ hc rfl

theorem _root_.Spec.FindashApp.S3_proof : Spec.FindashApp.S3 := by
  intro known added modified removed id hid hno
  simp only [planTxnChanges, List.mem_filter, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hno ⊢
  exact ⟨hid, fun c hc => hno c hc⟩

/-! ## R1–R3: rules -/

theorem fold_manual (hs : List RuleSpec) (o : Override) (h : o.byRule = false) :
    hs.foldl (fun acc r => applyRule acc r) (some o) = some o := by
  induction hs with
  | nil => rfl
  | cons r hs ih => simp only [List.foldl, applyRule, h, Bool.not_false, ite_true]; exact ih

theorem _root_.Spec.FindashApp.R1_proof : Spec.FindashApp.R1 := by
  intro rules t o h
  simp [runRules, fold_manual _ o h, h]

theorem applyRule_some (o : Override) (r : RuleSpec) :
    ∃ o', applyRule (some o) r = some o' ∧ o.excluded ≤ o'.excluded ∧ (o.byRule = true → o'.byRule = true) ∧
      (o.byRule = true → (0 < o'.excluded ↔ 0 < o.excluded ∨ 0 < r.excluded)) := by
  cases hb : o.byRule
  · exact ⟨o, by simp [applyRule, hb], le_refl _, by simp, by simp⟩
  · refine ⟨_, by simp [applyRule, hb]; rfl, ?_, fun _ => rfl, fun _ => ?_⟩
    · show o.excluded ≤ (if r.excluded > o.excluded then r.excluded else o.excluded)
      split_ifs <;> omega
    · show 0 < (if r.excluded > o.excluded then r.excluded else o.excluded) ↔ _
      split_ifs <;> omega

theorem fold_some (hs : List RuleSpec) (o : Override) :
    ∃ o', hs.foldl (fun acc r => applyRule acc r) (some o) = some o' ∧ o.excluded ≤ o'.excluded ∧
      (o.byRule = true → o'.byRule = true ∧ (0 < o'.excluded ↔ 0 < o.excluded ∨ ∃ r ∈ hs, 0 < r.excluded)) := by
  induction hs generalizing o with
  | nil => exact ⟨o, rfl, le_refl _, fun h => ⟨h, by simp⟩⟩
  | cons r hs ih =>
    obtain ⟨o1, h1, hle1, hb1, hx1⟩ := applyRule_some o r
    obtain ⟨o2, h2, hle2, hx2⟩ := ih o1
    refine ⟨o2, by simp only [List.foldl, h1]; exact h2, le_trans hle1 hle2, fun hb => ?_⟩
    obtain ⟨hb2, hx⟩ := hx2 (hb1 hb)
    refine ⟨hb2, ?_⟩
    rw [hx, hx1 hb]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

theorem _root_.Spec.FindashApp.R2_proof : Spec.FindashApp.R2 := by
  intro rules t o o' h
  obtain ⟨o2, h2, hle, _⟩ := fold_some (rules.filter fun r => ruleMatches r t) o
  simp only [runRules, h2] at h
  cases h
  exact hle

theorem _root_.Spec.FindashApp.R3_proof : Spec.FindashApp.R3 := by
  intro rules t o h
  have key : ∀ hs : List RuleSpec, hs.foldl (fun acc r => applyRule acc r) none = some o →
      (0 < o.excluded ↔ ∃ r ∈ hs, 0 < r.excluded) := by
    intro hs hf
    cases hs with
    | nil => cases hf
    | cons r hs =>
      obtain ⟨o2, h2, _, hx⟩ := fold_some hs { category := r.category, merchant := r.merchant, excluded := r.excluded, byRule := true }
      have h0 : applyRule none r = some { category := r.category, merchant := r.merchant, excluded := r.excluded, byRule := true } := rfl
      rw [List.foldl_cons, h0, h2] at hf
      cases hf
      rw [(hx rfl).2]
      simp
  rw [key _ (by simpa [runRules] using h)]
  simp [List.mem_filter, and_assoc]

end Proofs.FindashApp

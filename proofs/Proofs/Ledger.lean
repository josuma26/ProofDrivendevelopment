import Spec.Ledger
/-! Proofs for `Spec.Ledger` (code: `ts/ledger`, extracted by pdd-ts to `Gen.TS.Ledger`). -/

namespace Proofs.Ledger
open PDD ts.ledger Spec.Ledger

/-! ## Sums -/

theorem foldl_add {α : Type} (f : α → Int) (c : Int) (xs : List α) :
    xs.foldl (fun s a => s + f a) c = c + (xs.map f).sum := by
  induction xs generalizing c with
  | nil => simp
  | cons x xs ih => simp [ih]; ring

theorem isLiability_iff (t : AccountType) : isLiability t = true ↔ Liability t := by
  cases t <;> decide

/-! ## Net worth (R2, R3) -/

theorem assets_sub_liabilities (accs : List Account) :
    ((accs.filter (fun a => !isLiability a.type)).map (·.balanceCents)).sum -
      ((accs.filter (fun a => isLiability a.type)).map (·.balanceCents)).sum = (accs.map signed).sum := by
  induction accs with
  | nil => simp
  | cons x rest ih =>
    by_cases h : isLiability x.type = true
    · have hl : Liability x.type := (isLiability_iff _).mp h
      simp only [List.filter_cons, h, Bool.not_true, List.map_cons, List.sum_cons, signed, hl,
        if_true] at ih ⊢
      simp only [Bool.false_eq_true, if_false] at ih ⊢; linarith
    · have hl : ¬ Liability x.type := fun hl => h ((isLiability_iff _).mpr hl)
      have hf : isLiability x.type = false := by simpa using h
      simp only [List.filter_cons, hf, Bool.not_false, List.map_cons, List.sum_cons, signed, hl,
        if_false] at ih ⊢
      simp only [if_true, Bool.false_eq_true, if_false, List.map_cons, List.sum_cons] at ih ⊢; linarith

theorem _root_.Spec.Ledger.R2_proof : Spec.Ledger.R2 := by
  intro accounts
  unfold netWorthCents assetsCents liabilitiesCents
  rw [foldl_add, foldl_add, zero_add, zero_add]
  exact assets_sub_liabilities accounts

theorem _root_.Spec.Ledger.R3_proof : Spec.Ledger.R3 := by
  intro xs ys
  rw [R2_proof, R2_proof, R2_proof, List.map_append, List.sum_append]

/-! ## Spending (R4, R5) -/

theorem _root_.Spec.Ledger.R4_proof : Spec.Ledger.R4 := by
  intro txns category
  unfold spendingCents
  rw [foldl_add]
  simp only [zero_add]
  congr 2
  apply List.filter_congr
  intro t _
  cases t.pending <;> simp <;> cases hc : (t.category == category) <;> simp_all

theorem _root_.Spec.Ledger.R5_proof : Spec.Ledger.R5 := by
  intro txns category
  rw [R4_proof]
  apply List.sum_nonneg
  intro x hx
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
  obtain ⟨t, ⟨_, _, _, hpos⟩, rfl⟩ := hx
  exact le_of_lt hpos

/-! ## Sync (R6–R11) -/

/-- "The page mentions this id" as a proposition. -/
def Mentioned (i : String) (a m : List Txn) (r : List String) : Prop :=
  i ∈ r ∨ (∃ u ∈ m, u.id = i) ∨ (∃ u ∈ a, u.id = i)

theorem touched_iff (i : String) (a m : List Txn) (r : List String) :
    touched i a m r = true ↔ Mentioned i a m r := by
  simp [touched, Mentioned, List.any_eq_true, or_assoc]

theorem touched_false (i : String) (a m : List Txn) (r : List String) :
    touched i a m r = false ↔ ¬ Mentioned i a m r := by
  rw [← touched_iff]; simp

theorem contains_false (r : List String) (i : String) : r.contains i = false ↔ i ∉ r := by
  rw [← Bool.not_eq_true, List.contains_iff_mem]

theorem mem_applySync (cur a m : List Txn) (r : List String) (t : Txn) :
    t ∈ applySync cur a m r ↔
      (t ∈ cur ∧ ¬ Mentioned t.id a m r) ∨ (t ∈ m ∧ t.id ∉ r) ∨ (t ∈ a ∧ t.id ∉ r) := by
  simp only [applySync, List.mem_append, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
    touched_false, contains_false, or_assoc]

theorem _root_.Spec.Ledger.R6_proof : Spec.Ledger.R6 := by
  intro cur a m r t ht
  rw [mem_applySync] at ht
  rcases ht with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · exact fun hr => h (Or.inl hr)
  · exact h
  · exact h

theorem _root_.Spec.Ledger.R7_proof : Spec.Ledger.R7 := by
  intro cur a m r t ht hr
  rw [mem_applySync]
  rcases List.mem_append.mp ht with h | h
  · exact Or.inr (Or.inr ⟨h, hr⟩)
  · exact Or.inr (Or.inl ⟨h, hr⟩)

theorem not_mem_pageIds {a m : List Txn} {r : List String} {i : String} :
    i ∉ pageIds a m r ↔ i ∉ r ∧ (∀ u ∈ m, u.id ≠ i) ∧ (∀ u ∈ a, u.id ≠ i) := by
  simp only [pageIds, List.mem_append, List.mem_map, not_or, not_exists, not_and]
  tauto

theorem _root_.Spec.Ledger.R8_proof : Spec.Ledger.R8 := by
  intro cur a m r t ht hp
  obtain ⟨h1, h2, h3⟩ := not_mem_pageIds.mp hp
  rw [mem_applySync]
  left
  refine ⟨ht, ?_⟩
  rintro (h | ⟨u, hu, he⟩ | ⟨u, hu, he⟩)
  · exact h1 h
  · exact h2 u hu he
  · exact h3 u hu he

theorem _root_.Spec.Ledger.R9_proof : Spec.Ledger.R9 := by
  intro cur a m r t ht
  rw [mem_applySync] at ht
  rcases ht with ⟨hc, h⟩ | ⟨hm, _⟩ | ⟨ha, _⟩
  · right; right
    refine ⟨hc, not_mem_pageIds.mpr ⟨fun hr => h (Or.inl hr), ?_, ?_⟩⟩
    · exact fun u hu he => h (Or.inr (Or.inl ⟨u, hu, he⟩))
    · exact fun u hu he => h (Or.inr (Or.inr ⟨u, hu, he⟩))
  · right; left; exact hm
  · left; exact ha

theorem _root_.Spec.Ledger.R10_proof : Spec.Ledger.R10 := by
  intro cur a m r
  -- second application: the kept part is untouched again, the page part is all touched
  dsimp only [applySync]
  have hk : (List.filter (fun t => !touched t.id a m r) cur).filter (fun t => !touched t.id a m r) =
      List.filter (fun t => !touched t.id a m r) cur := by
    rw [List.filter_filter]; congr 1; funext t; simp
  have hm : (List.filter (fun t => !r.contains t.id) m).filter (fun t => !touched t.id a m r) = [] := by
    rw [List.filter_eq_nil_iff]
    intro t ht
    have h := (touched_iff t.id a m r).mpr (Or.inr (Or.inl ⟨t, (List.mem_filter.mp ht).1, rfl⟩))
    simp [h]
  have ha : (List.filter (fun t => !r.contains t.id) a).filter (fun t => !touched t.id a m r) = [] := by
    rw [List.filter_eq_nil_iff]
    intro t ht
    have h := (touched_iff t.id a m r).mpr (Or.inr (Or.inr ⟨t, (List.mem_filter.mp ht).1, rfl⟩))
    simp [h]
  rw [List.filter_append, List.filter_append, hk, hm, ha, List.append_nil, List.append_nil]

theorem nodup_map_filter {α : Type} {f : α → String} {xs : List α} (p : α → Bool)
    (h : (xs.map f).Nodup) : ((xs.filter p).map f).Nodup :=
  h.sublist ((List.filter_sublist).map f)

theorem _root_.Spec.Ledger.R11_proof : Spec.Ledger.R11 := by
  intro cur a m r hp hc
  unfold PageOk pageIds at hp
  have ham : (a.map (·.id) ++ m.map (·.id)).Nodup := hp.sublist (List.sublist_append_left _ _)
  have ha : (a.map (·.id)).Nodup := ham.sublist (List.sublist_append_left _ _)
  have hm : (m.map (·.id)).Nodup := ham.sublist (List.sublist_append_right _ _)
  have hdis : ∀ u ∈ a, ∀ v ∈ m, u.id ≠ v.id := by
    intro u hu v hv he
    have := List.nodup_append.mp ham
    exact this.2.2 u.id (List.mem_map.mpr ⟨u, hu, rfl⟩) v.id (List.mem_map.mpr ⟨v, hv, rfl⟩) he
  dsimp only [applySync]
  simp only [List.map_append]
  -- ids of the kept part are not mentioned by the page
  have kept : ∀ x ∈ (List.filter (fun t => !touched t.id a m r) cur).map (·.id), ¬ Mentioned x a m r := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have := (List.mem_filter.mp ht).2
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
    exact (touched_false _ _ _ _).mp this
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨nodup_map_filter _ hc, nodup_map_filter _ hm, ?_⟩,
    nodup_map_filter _ ha, ?_⟩
  · intro x hx y hy he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    exact kept x hx (Or.inr (Or.inl ⟨v, (List.mem_filter.mp hv).1, he.symm⟩))
  · intro x hx y hy he
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hx with hx | hx
    · exact kept x hx (Or.inr (Or.inr ⟨u, (List.mem_filter.mp hu).1, he.symm⟩))
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
      exact hdis u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1 he.symm

end Proofs.Ledger

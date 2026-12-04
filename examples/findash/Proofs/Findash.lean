import Spec.Findash
/-! Proofs for `Spec.Findash`: the rules of docs/system-design.md (maxly/finance-dashboard) hold for
the model `ts.findash` of the fixed code (branch pdd/design-and-fixes). -/

namespace Proofs.Findash
open PDD ts.findash Spec.Findash

/-! ## Folds, through characterising equations (independent of how the translator spells lambdas) -/

theorem foldl_sum {α : Type} (f : Int → α → Int) (g : α → Int) (hf : ∀ s x, f s x = s + g x) (c : Int)
    (xs : List α) : xs.foldl f c = c + (xs.map g).sum := by
  induction xs generalizing c with
  | nil => simp
  | cons x xs ih => simp [List.foldl, hf, ih]; ring

theorem foldl_or {α β : Type} (f : β × Bool → α → β × Bool) (g : α → Bool) (hf : ∀ x a, (f x a).2 = (x.2 || g a))
    (x : β × Bool) (xs : List α) : (xs.foldl f x).2 = (x.2 || xs.any g) := by
  induction xs generalizing x with
  | nil => simp
  | cons a xs ih => simp [List.foldl, ih, hf, Bool.or_assoc]

theorem foldl_pair {α : Type} (f : Int × Int → α → Int × Int) (g h : α → Int)
    (hf : ∀ x a, f x a = (x.1 + g a, x.2 + h a)) (x : Int × Int) (xs : List α) :
    xs.foldl f x = (x.1 + (xs.map g).sum, x.2 + (xs.map h).sum) := by
  induction xs generalizing x with
  | nil => simp
  | cons a xs ih => rw [List.foldl, ih, hf]; simp; constructor <;> ring

/-! ## Q1, Q1b: closed accounts don't count; disconnecting closes the connection's accounts -/

/-- What one account adds to net worth. -/
def part (bs : List Balance) (a : Account) : Int :=
  if a.closed then 0 else match latestCents bs a.id with
    | none => 0 | some v => if isLiability a.type then -v else v

theorem netWorth_eq (accts : List Account) (bs : List Balance) :
    netWorth accts bs = (accts.map (part bs)).sum := by
  unfold netWorth
  simp only []
  refine (foldl_sum _ (part bs) ?_ 0 accts).trans (by simp)
  intro s a; rfl

theorem _root_.Spec.Findash.Q1_proof : Spec.Findash.Q1 := by
  intro accts bs a hnd ha hc
  rw [netWorth_eq, netWorth_eq]
  -- removing accounts that add 0 does not change the sum; the only account with a's id is a
  have key : ∀ (xs : List Account), (xs.map (·.id)).Nodup → (∀ x ∈ xs, x.id = a.id → x = a) →
      (xs.map (part bs)).sum = ((xs.filter (fun x => x.id ≠ a.id)).map (part bs)).sum := by
    intro xs _ hx
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have ih' := ih (by simp_all) (fun y hy => hx y (by simp [hy]))
      by_cases hid : x.id = a.id
      · have : x = a := hx x (by simp) hid
        subst this
        simp [List.filter_cons, hid, part, hc, ih']
      · simp [List.filter_cons, hid, ih']
  apply key accts hnd
  intro x hx hid
  exact List.inj_on_of_nodup_map hnd hx ha hid

theorem _root_.Spec.Findash.Q1b_proof : Spec.Findash.Q1b := by
  intro accts i a ha hi
  simp only [closeItem, List.mem_map] at ha
  obtain ⟨x, _, rfl⟩ := ha
  split <;> simp_all

/-! ## Q2: transactions of the connection's accounts are stored -/

theorem applySync_txns (st : Store) l a m r c : (applySync st l a m r c).txns =
    List.filter (fun t => !r.contains t.id)
      (List.filter (fun t => !((List.filter (fun t => (st.accounts ++ l).contains t.accountId) (a ++ m)).any
        (fun n => n.id == t.id))) st.txns ++
      List.filter (fun t => (st.accounts ++ l).contains t.accountId) (a ++ m)) := by
  unfold applySync; rfl

theorem _root_.Spec.Findash.Q2_proof : Spec.Findash.Q2 := by
  intro st linked added modified removed cur t ht hacc hrem _
  rw [applySync_txns]
  simp only [List.mem_filter, List.mem_append, List.contains_iff_mem, Bool.not_eq_true', Bool.not_eq_eq_eq_not,
    Bool.not_true]
  refine ⟨Or.inr ⟨Or.inl ht, by simp [hacc]⟩, ?_⟩
  simpa using hrem

/-! ## Q3: a rule changes only what it sets -/

theorem _root_.Spec.Findash.Q3_proof : Spec.Findash.Q3 := by
  intro rules
  unfold applyRules
  simp only []
  rw [foldl_or _ (·.excluded) (by intro x r; obtain ⟨c, e⟩ := x; rfl)]
  simp

/-! ## Q4: the share counted never exceeds the charge — for any edits whatsoever -/

theorem shown_ge (t : Txn) (edits : List Edit) (h : t.cents < 0) : t.cents ≤ shownCents t edits := by
  unfold shownCents
  simp only []
  split
  · exact le_rfl
  · split
    · split
      · next h2 => simp at h2; omega
      · exact le_rfl
    · exact le_rfl

theorem _root_.Spec.Findash.Q4_proof : Spec.Findash.Q4 := by
  intro id acc note c c' a b s _ _ _ _ st' t _ ht
  exact shown_ge t _ ht

/-! ## Q7: allocation slices + offset = assets -/

def ks : List AClass := [.cash, .stocks, .crypto, .bonds, .other, .property]

theorem sum_ks_single (k₀ : AClass) (v : Int) : (ks.map fun k => if (k₀ == k) = true then v else 0).sum = v := by
  cases k₀ <;> simp [ks]

/-- One account's parts over all classes add up to its balance (0 for a liability). -/
theorem classPart_sum (a : Cur) :
    (ks.map (classPart a)).sum = if isLiability a.type then 0 else a.cents := by
  by_cases hl : isLiability a.type
  · simp [ks, classPart, hl]
  · simp only [hl]
    by_cases hp : a.positions.any (fun _ => true) = true
    · have hparts : ∀ k, classPart a k =
          (a.positions.map fun p => if (p.cls == k) = true then p.cents else 0).sum +
            (if (k == AClass.cash) = true then a.cents - (a.positions.map (·.cents)).sum else 0) := by
        intro k
        unfold classPart
        rw [ite_cond_eq_false _ _ (by simpa using hl), ite_cond_eq_false _ _ (by simpa using hp)]
        dsimp only
        rw [foldl_pair _ (·.cents) (fun p => if (p.cls == k) = true then p.cents else 0) (by intro x p; obtain ⟨h, i⟩ := x; rfl)]
        simp
      rw [show classPart a = _ from funext hparts, List.sum_map_add]
      -- Σ_k Σ_p [cls = k]·cents = Σ_p cents
      have hpos : ∀ ps : List Pos, (ks.map fun k => (ps.map fun p => if (p.cls == k) = true then p.cents else 0).sum).sum =
          (ps.map (·.cents)).sum := by
        intro ps
        induction ps with
        | nil => simp [ks]
        | cons p ps ih =>
          have h1 := sum_ks_single p.cls p.cents
          simp only [ks, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at h1 ih ⊢
          linarith
      rw [hpos]
      simp [ks]
    · have hnil : ∀ k, classPart a k = if (defaultClass a.type == k) = true then a.cents else 0 := by
        intro k; unfold classPart
        rw [ite_cond_eq_false _ _ (by simpa using hl), ite_cond_eq_true _ _ (by simpa using hp)]
      rw [show classPart a = _ from funext hnil]
      exact sum_ks_single _ _

theorem classTotal_eq (accts : List Cur) (k : AClass) : classTotal accts k = (accts.map (classPart · k)).sum := by
  unfold classTotal; exact (foldl_sum _ (classPart · k) (fun _ _ => rfl) 0 accts).trans (by simp)

theorem assets_eq (accts : List Cur) : assets accts = (accts.map fun a => if isLiability a.type then 0 else a.cents).sum := by
  unfold assets
  refine (foldl_sum _ (fun a => if isLiability a.type then 0 else a.cents) ?_ 0 accts).trans ?_
  · intro _ _; rfl
  · simp

theorem sum_classTotal (accts : List Cur) :
    (ks.map (classTotal accts)).sum = (accts.map fun a => if isLiability a.type then 0 else a.cents).sum := by
  induction accts with
  | nil => simp [ks, classTotal_eq]
  | cons a rest ih =>
    have h1 : (ks.map (classTotal (a :: rest))).sum = (ks.map (classPart a)).sum + (ks.map (classTotal rest)).sum := by
      simp only [classTotal_eq, List.map_cons, List.sum_cons, ks, List.map_nil, List.sum_nil]; ring
    rw [h1, ih, classPart_sum]
    simp

theorem _root_.Spec.Findash.Q7_proof : Spec.Findash.Q7 := by
  intro accts
  have hsplit : allocationTotal accts + allocationOffset accts = (ks.map (classTotal accts)).sum := by
    unfold allocationTotal allocationOffset
    simp only []
    rw [(foldl_sum _ (fun k => if classTotal accts k > 0 then classTotal accts k else 0) (fun _ _ => by simp) 0 _),
      (foldl_sum _ (fun k => if classTotal accts k > 0 then 0 else classTotal accts k) (fun _ _ => by simp) 0 _)]
    simp only [ks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add]
    split_ifs <;> ring
  rw [hsplit, assets_eq, sum_classTotal]

/-! ## Q9: only connections owning an open investment account are refreshed -/

theorem _root_.Spec.Findash.Q9_proof : Spec.Findash.Q9 := by
  intro items accts i hi
  simp only [investmentItems, List.mem_filter, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', Bool.or_eq_true] at hi
  obtain ⟨_, a, ha, ⟨⟨hid, _⟩, ht⟩⟩ := hi
  exact ⟨a, ha, hid, ht⟩

/-! ## Q10: edits survive a pending charge posting in a later sync (and in the same one) -/

theorem _root_.Spec.Findash.Q10_proof : Spec.Findash.Q10 := by
  intro p posted note c hp hacc hpend hne hpp hpending
  simp [applySync, hacc, hpend, hp, hne, Ne.symm hne, hpending]

theorem _root_.Spec.Findash.Q10ok_proof : Spec.Findash.Q10ok := by
  intro p posted note c hp hacc hpend hne hpp
  simp [applySync, hacc, hpend, hp, hne, Ne.symm hne]

end Proofs.Findash

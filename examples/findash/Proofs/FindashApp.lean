import Spec.FindashApp
import PDD.SQLLemmas
import Mathlib.Data.String.Basic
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

/-! ## S4: the sync's writes, through the checked queries (PDD.SQL) -/

section Writes
open PDD.SQL PDD.Eff sql.findash_app

def Pres (s : DB) (u x : String) : Prop :=
  ∃ r ∈ rowsOf s "transactions", getCol table_transactions r "id" = .text x ∧ getCol table_transactions r "user_id" = .text u
def HasTxns (s : DB) : Prop := "transactions" ∈ s.map Prod.fst

theorem hsT : schemaOf schema "transactions" = table_transactions := rfl

theorem cascade_txn_rows (fuel : Nat) (db : DB) (gone : List Row) (h : HasTxns db) :
    rowsOf (cascade schema (fuel + 1) db "transactions" gone) "transactions" =
      (rowsOf db "transactions").filter (fun r => !gone.contains r) := by
  apply rowsOf_cascade_self schema fuel db _ gone h
  -- transactions' cascading children (edits, tags) have no children of their own
  intro c hc fk hfk h1 h2
  cases fuel with
  | zero => simp [touched]
  | succ n =>
    simp only [schema, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [touched, schema, table_accounts, table_snapshots, table_balances, table_holdings,
        table_transactions, table_plaid_items, table_txn_overrides, table_txn_rules, table_txn_tags, table_budgets,
        table_recurring_ignored, table_advisor_reviews, table_pay_profile, table_parked_edits]

theorem getCol_id_ne_nil {r : Row} {x : String} (h : getCol table_transactions r "id" = .text x) : r ≠ [] := by
  rintro rfl; simp [getCol] at h

theorem getCol_id_len {r : Row} {x : String} (h : getCol table_transactions r "id" = .text x) :
    (table_transactions.cols.map (·.name)).idxOf "id" < r.length := by
  by_contra hc
  simp only [getCol, colIdx, not_lt] at hc h
  rw [List.getD_eq_default _ _ hc] at h
  cases h

theorem deleteTxn_step {s s' : DB} {u y : String} (h : deleteTxn_t s u y = .ok s') (hT : HasTxns s) :
    HasTxns s' ∧ ∀ x, x ≠ y → Pres s u x → Pres s' u x := by
  simp only [deleteTxn_t, deleteTxn, deleteTxn_q] at h
  have h' := exec_delete_eq h
  subst h'
  refine ⟨by unfold HasTxns; rw [cascade_names]; exact hT, ?_⟩
  rintro x hxy ⟨r, hr, hid, huid⟩
  refine ⟨r, ?_, hid, huid⟩
  rw [show schema.length + 1 = 14 + 1 from rfl, cascade_txn_rows _ _ _ hT]
  refine List.mem_filter.mpr ⟨hr, ?_⟩
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  intro hc
  have hg := List.contains_iff_mem.mp hc
  have hw := (List.mem_filter.mp hg).2
  have hl := lookup_bind_append table_transactions "transactions" "id" r [] (by simp [table_transactions])
    (getCol_id_len hid)
  rw [List.append_nil] at hl
  -- WHERE user_id = :user AND id = :id: the id conjunct fails for x ≠ y
  have hw' := PDD.SQL.Tenancy.holds_conjunct _ _ _ (.bin .eq (.col "transactions" "id") (.param "id")) hw
    (by simp [PDD.SQL.Tenancy.conjuncts])
  simp only [holds, eval, hsT, hl, hid] at hw'
  simp [cmpOp, Value.cmp, Value.truth, Value.ofBool, compare_eq_iff_eq] at hw'
  exact hxy hw'

theorem upsertTxn_step {s s' : DB} {u id acc date desc : String} {amt : Int} {cat mer : Option String} {pend : Int}
    (h : upsertTxn_t s u id acc date desc amt cat mer pend = .ok s') (hT : HasTxns s) :
    HasTxns s' ∧ Pres s' u id ∧ ∀ v x, Pres s v x → Pres s' v x := by
  simp only [upsertTxn_t, upsertTxn, upsertTxn_q] at h
  have hnames : ∀ rs, HasTxns (setRows s "transactions" rs) := fun rs => by
    unfold HasTxns; rw [setRows_names]; exact hT
  rcases exec_upsert_cases h with ⟨_, rfl⟩ | ⟨old, hold, rfl⟩
  · refine ⟨hnames _, ?_, ?_⟩
    · refine ⟨_, by rw [rowsOf_setRows_mem _ _ _ hT]; exact List.mem_append_right _ (List.mem_singleton_self _), ?_, ?_⟩
      · simp [proposedRow, hsT, table_transactions, getCol, colIdx, eval]
      · simp [proposedRow, hsT, table_transactions, getCol, colIdx, eval]
    · rintro v x ⟨r, hr, hid⟩
      exact ⟨r, by rw [rowsOf_setRows_mem _ _ _ hT]; exact List.mem_append_left _ hr, hid⟩
  · obtain ⟨hold_in, cols, hcols, hkey⟩ := mem_clashes hold
    have hok : getCol table_transactions old "user_id" = .text u ∧ getCol table_transactions old "id" = .text id := by
      simp only [hsT, table_transactions, List.mem_cons, List.not_mem_nil, or_false] at hcols
      subst hcols
      simp only [keyOf, hsT, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hkey
      rw [hkey.1, hkey.2]
      constructor <;> simp [proposedRow, hsT, table_transactions, getCol, colIdx, eval]
    have hnew : ∀ (ps : Params) P sets, (sets.find? (·.1 == "id")) = none →
        getCol table_transactions (upsertRow schema ps "transactions" old P sets) "id" = getCol table_transactions old "id" := by
      intro ps P sets hs
      simp [upsertRow, hsT, table_transactions, getCol, colIdx, hs]
    have hnewU : ∀ (ps : Params) P sets, (sets.find? (·.1 == "user_id")) = none →
        getCol table_transactions (upsertRow schema ps "transactions" old P sets) "user_id" =
          getCol table_transactions old "user_id" := by
      intro ps P sets hs
      simp [upsertRow, hsT, table_transactions, getCol, colIdx, hs]
    refine ⟨hnames _, ?_, ?_⟩
    · refine ⟨_, by rw [rowsOf_setRows_mem _ _ _ hT]; exact List.mem_map_of_mem hold_in, ?_, ?_⟩
      · simp only [beq_self_eq_true, if_true]
        rw [hnew _ _ _ (by decide), hok.2]
      · simp only [beq_self_eq_true, if_true]
        rw [hnewU _ _ _ (by decide), hok.1]
    · rintro v x ⟨r, hr, hid, huid⟩
      by_cases hro : r = old
      · subst hro
        refine ⟨_, by rw [rowsOf_setRows_mem _ _ _ hT]; exact List.mem_map_of_mem hr, ?_, ?_⟩
        · simp only [beq_self_eq_true, if_true]
          rw [hnew _ _ _ (by decide), hid]
        · simp only [beq_self_eq_true, if_true]
          rw [hnewU _ _ _ (by decide), huid]
      · exact ⟨r, by rw [rowsOf_setRows_mem _ _ _ hT]; exact List.mem_map.mpr ⟨r, hr, by simp [hro]⟩, hid, huid⟩

theorem ok_upsertTxn (s : DB) (u id acc date desc : String) (amt : Int) (cat mer : Option String) (pend : Int) :
    Ok (Queries.ofDB.upsertTxn u id acc date desc amt cat mer pend) s
      (fun _ s' => upsertTxn_t s u id acc date desc amt cat mer pend = .ok s') := by
  intro a s' h
  simp only [Queries.ofDB, PDD.Eff.run, StateT.run, Bind.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, Pure.pure, Except.pure, set, MonadStateOf.set] at h
  cases h1 : upsertTxn_t s u id acc date desc amt cat mer pend with
  | error err => simp [h1, throw, throwThe, MonadExceptOf.throw, StateT.lift, Bind.bind, Except.bind] at h
  | ok s1 => simp [h1, StateT.set, Pure.pure, Except.pure] at h; rw [← h]

theorem ok_deleteTxn (s : DB) (u id : String) :
    Ok (Queries.ofDB.deleteTxn u id) s (fun _ s' => deleteTxn_t s u id = .ok s') := by
  intro a s' h
  simp only [Queries.ofDB, PDD.Eff.run, StateT.run, Bind.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, Pure.pure, Except.pure, set, MonadStateOf.set] at h
  cases h1 : deleteTxn_t s u id with
  | error err => simp [h1, throw, throwThe, MonadExceptOf.throw, StateT.lift, Bind.bind, Except.bind] at h
  | ok s1 => simp [h1, StateT.set, Pure.pure, Except.pure] at h; rw [← h]

theorem upserts_loop (u : String) (L : List TxnRef) : ∀ s, HasTxns s →
    Ok (forIn L PUnit.unit fun t (_ : PUnit) => do
          Queries.ofDB.upsertTxn u t.id t.accountId t.date t.description t.amountCents t.category t.merchant t.pending
          pure (ForInStep.yield PUnit.unit)) s
      (fun _ s' => HasTxns s' ∧ (∀ t ∈ L, Pres s' u t.id) ∧ ∀ v x, Pres s v x → Pres s' v x) := by
  induction L with
  | nil => intro s hs; rw [List.forIn_nil]; exact ok_pure ⟨hs, by simp, fun _ _ h => h⟩
  | cons t L ih =>
    intro s hs
    rw [List.forIn_cons]
    apply ok_bind
    apply ok_bind
    intro _ s1 h1
    have ⟨hT1, hP1, hK1⟩ := upsertTxn_step (ok_upsertTxn s _ _ _ _ _ _ _ _ _ _ _ h1) hs
    apply ok_pure
    refine ok_mono (ih s1 hT1) ?_
    rintro _ s2 ⟨hT2, hP2, hK2⟩
    refine ⟨hT2, ?_, fun v x hx => hK2 v x (hK1 v x hx)⟩
    intro u hu
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact hK2 _ _ hP1
    · exact hP2 u hu

theorem ok_writeUpserts (u : String) (plan : SyncPlan) (s : DB) (hs : HasTxns s) :
    Ok (writeUpserts Queries.ofDB u plan) s
      (fun _ s' => HasTxns s' ∧ (∀ t ∈ plan.upserts, Pres s' u t.id) ∧ ∀ v x, Pres s v x → Pres s' v x) := by
  unfold writeUpserts
  apply ok_bind
  exact ok_mono (upserts_loop u plan.upserts s hs) fun _ s' h => ok_pure h

theorem ok_writeDeletes (u : String) (plan : SyncPlan) (x : String) (hx : x ∉ plan.deletes) (s : DB)
    (hs : HasTxns s ∧ Pres s u x) :
    Ok (writeDeletes Queries.ofDB u plan) s (fun _ s' => HasTxns s' ∧ Pres s' u x) := by
  unfold writeDeletes
  apply ok_bind
  refine ok_mono (ok_forIn plan.deletes _ (fun _ s => HasTxns s ∧ Pres s u x) ?_ PUnit.unit s hs) fun _ s' h => ok_pure h
  intro y hy _ s0 ⟨hT, hP⟩
  apply ok_bind
  intro _ s1 h1
  have ⟨hT1, hK1⟩ := deleteTxn_step (ok_deleteTxn s0 u y _ _ h1) hT
  exact ok_pure ⟨hT1, hK1 x (by rintro rfl; exact hx hy) hP⟩

theorem _root_.Spec.FindashApp.S4_proof : Spec.FindashApp.S4 := by
  intro user known added modified removed db db' hT h t ht hk hr
  rw [run_bind] at h
  split at h
  · next u s1 h1 =>
    have ⟨hT1, hP1, _⟩ := ok_writeUpserts user _ db hT u s1 h1
    have hup := (Spec.FindashApp.S1_proof known added modified removed t ht hk).1
    exact (ok_writeDeletes user _ t.id hr s1 ⟨hT1, hP1 t hup⟩ () db' h).2
  · cases h

end Writes

/-! ## Q4: a split charge never counts for more than the charge -/

theorem _root_.Spec.FindashApp.Q4_proof : Spec.FindashApp.Q4 := by
  intro db user r hr a ha hneg
  open PDD.SQL sql.findash_app in
    unfold shownAmount_t at hr
    obtain ⟨row, hrow, hdec⟩ := List.mem_filterMap.mp hr
    obtain ⟨j, rfl⟩ := mem_runSelect_rows (q := shownAmount_q) rfl rfl rfl rfl hrow
    obtain ⟨id, amt, orig⟩ := r
    simp only at ha hneg
    subst ha
    simp only [shownAmount_q, List.map_cons, List.map_nil, shownAmount_Row.decode] at hdec
    cases hi : lookup ("t", "id") j <;> cases hx : lookup ("t", "amount_cents") j <;>
      cases hm : lookup ("o", "my_share_cents") j <;>
      simp [eval, hi, hx, hm, Value.asText, Value.asOptInt, Value.asInt, Value.truth, Value.ofBool, cmpOp, Value.cmp,
        arith, and3, Option.bind] at hdec
    all_goals try (obtain ⟨-, rfl, rfl⟩ := hdec; simp; done)
    all_goals
      iterate 3
        (try simp only [eval, hi, hx, hm, arith, Value.asOptInt, List.attach_cons, List.attach_nil, List.map_cons,
          List.map_nil, List.find?_cons, List.find?_nil, Value.truth, Value.ofBool, cmpOp, Value.cmp, and3] at hdec)
        (try split_ifs at hdec)
      all_goals
        simp only [compare_lt_iff_lt, compare_gt_iff_gt, not_lt, Option.some.injEq, shownAmount_Row.mk.injEq,
          Option.bind, reduceCtorEq, beq_iff_eq, Int.reduceNeg, Bool.bne_false, bne_iff_ne, ne_eq] at * <;>
        (try obtain ⟨_, _, _⟩ := hdec) <;> (try simp_all (config := { decide := true }) [compare_gt_iff_gt, compare_lt_iff_lt, eval, hx, hm, arith, Value.asOptInt]) <;> (try split_ifs at hdec) <;> (try simp_all) <;> omega

/-! ## M1–M3: what the app makes of Plaid's data -/


theorem _root_.Spec.FindashApp.M1_proof : Spec.FindashApp.M1 := by
  intro accts hs
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    simp only [snapshotAccounts, List.mem_map, List.mem_filter] at ha
    obtain ⟨p, ⟨hp, hb⟩, rfl⟩ := ha
    refine ⟨p, hp, hb, rfl, ?_⟩
    simp only [balanceOf]
    cases p.currentCents <;> cases p.availableCents <;> rfl
  · intro p hp hb
    exact ⟨_, List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, hb⟩, rfl⟩, rfl⟩
  · intro p _
    simp [hasBalance]

theorem _root_.Spec.FindashApp.M3_proof : Spec.FindashApp.M3 := by
  intro t
  refine ⟨by simp [toTxnRef], fun h => by simp [toTxnRef, h], fun h => by simp [toTxnRef, h]⟩

/-- The basis of a list of holdings: the sum when all have one. -/
def basisSum : List HoldingIn → Option Int
  | [] => some 0
  | h :: hs => match h.basisCents, basisSum hs with
    | some x, some y => some (x + y)
    | _, _ => none

theorem basisSum_append (F : List HoldingIn) (h : HoldingIn) :
    basisSum (F ++ [h]) = (match basisSum F, h.basisCents with | some x, some y => some (x + y) | _, _ => none) := by
  induction F with
  | nil => cases hb : h.basisCents <;> simp [basisSum, hb]
  | cons k F ih =>
    simp only [List.cons_append, basisSum, ih]
    cases k.basisCents <;> cases basisSum F <;> cases h.basisCents <;> simp <;> ring

theorem basisSum_some (F : List HoldingIn) (h : ∀ k ∈ F, k.basisCents.isSome) :
    basisSum F = some (F.map (·.basisCents.getD 0)).sum := by
  induction F with
  | nil => rfl
  | cons k F ih =>
    have hk := h k (by simp)
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hk
    simp [basisSum, hx, ih (fun k' hk' => h k' (by simp [hk']))]

theorem basisSum_none (F : List HoldingIn) (h : ∃ k ∈ F, k.basisCents = none) : basisSum F = none := by
  induction F with
  | nil => simp at h
  | cons k F ih =>
    simp only [List.mem_cons] at h
    obtain ⟨k', hk', hn⟩ := h
    rcases hk' with rfl | hk'
    · simp [basisSum, hn]
    · simp only [basisSum, ih ⟨k', hk', hn⟩]; cases k.basisCents <;> rfl

def Good (hs : List HoldingIn) (gs : List MergedPosition) : Prop :=
  (∀ g ∈ gs, g.valueCents = ((hs.filter (samePosition g ·)).map (·.valueCents)).sum ∧
      g.basisCents = basisSum (hs.filter (samePosition g ·))) ∧
  (∀ h ∈ hs, ∃ g ∈ gs, samePosition g h = true)

theorem samePosition_congr {g g' : MergedPosition} (ha : g'.accountId = g.accountId) (hs : g'.symbol = g.symbol) :
    samePosition g' = samePosition g := by
  funext h; simp [samePosition, ha, hs]

def freshOf (h : HoldingIn) : MergedPosition :=
  { accountId := h.accountId, symbol := h.symbol, members := [h.idx], valueCents := h.valueCents, basisCents := h.basisCents }

def joined (g : MergedPosition) (h : HoldingIn) : MergedPosition :=
  { accountId := g.accountId, symbol := g.symbol, members := g.members ++ [h.idx],
    valueCents := g.valueCents + h.valueCents,
    basisCents := match g.basisCents with
      | none => none
      | some gb => match h.basisCents with | none => none | some hb => some (gb + hb) }

theorem filter_snoc_true {p : HoldingIn → Bool} {hs : List HoldingIn} {h : HoldingIn} (hp : p h = true) :
    (hs ++ [h]).filter p = hs.filter p ++ [h] := by simp [List.filter_append, hp]

theorem filter_snoc_false {p : HoldingIn → Bool} {hs : List HoldingIn} {h : HoldingIn} (hp : p h = false) :
    (hs ++ [h]).filter p = hs.filter p := by simp [List.filter_append, hp]

theorem good_add (hs : List HoldingIn) (gs : List MergedPosition) (h : HoldingIn) (hg : Good hs gs) :
    Good (hs ++ [h]) (addHolding gs h) := by
  obtain ⟨hv, hc⟩ := hg
  by_cases hany : gs.any (samePosition · h) = true
  · have hadd : addHolding gs h = gs.map (fun g => if samePosition g h then joined g h else g) := by
      simp only [addHolding, hany, Bool.not_true, Bool.false_eq_true, ite_false]
      congr 1; funext g
      by_cases hs : samePosition g h = true <;> simp [hs, joined]
      all_goals (cases g.basisCents <;> cases h.basisCents <;> rfl)
    rw [hadd]
    refine ⟨?_, ?_⟩
    · intro g' hg'
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
      obtain ⟨hv1, hb1⟩ := hv g hg
      by_cases hs : samePosition g h = true
      · simp only [hs, ite_true]
        have hp : samePosition (joined g h) = samePosition g := samePosition_congr rfl rfl
        rw [hp, filter_snoc_true hs]
        refine ⟨?_, ?_⟩
        · simp [joined, hv1, List.sum_append]
        · rw [basisSum_append, ← hb1]
          simp only [joined]
          cases g.basisCents <;> cases h.basisCents <;> rfl
      · have hs' : samePosition g h = false := by simpa using hs
        simp only [hs', Bool.false_eq_true, ite_false]
        rw [filter_snoc_false hs']
        exact ⟨hv1, hb1⟩
    · intro k hk
      simp only [List.mem_append, List.mem_singleton] at hk
      rcases hk with hk | rfl
      · obtain ⟨g, hg, hgk⟩ := hc k hk
        refine ⟨_, List.mem_map_of_mem hg, ?_⟩
        split
        · rw [samePosition_congr rfl rfl]; exact hgk
        · exact hgk
      · obtain ⟨g, hg, hgh⟩ := List.any_eq_true.mp hany
        refine ⟨_, List.mem_map_of_mem hg, ?_⟩
        simp only [hgh, ite_true]; rw [samePosition_congr rfl rfl]; exact hgh
  · have hnone : ∀ g ∈ gs, samePosition g h = false := by
      intro g hg; by_contra hne; exact hany (List.any_eq_true.mpr ⟨g, hg, by simpa using hne⟩)
    have hadd : addHolding gs h = gs ++ [freshOf h] := by
      simp only [addHolding, hany, Bool.not_false, ite_true]; rfl
    rw [hadd]
    have hself : samePosition (freshOf h) h = true := by simp [samePosition, freshOf]
    have hfresh : hs.filter (samePosition (freshOf h) ·) = [] := by
      rw [List.filter_eq_nil_iff]
      intro k hk hks
      obtain ⟨g, hg, hgk⟩ := hc k hk
      have := hnone g hg
      simp only [samePosition, freshOf, Bool.and_eq_true, beq_iff_eq, Bool.and_eq_false_imp] at hks hgk this
      have h2 := this (hgk.1.trans hks.1.symm)
      rw [beq_eq_false_iff_ne] at h2
      exact h2 (hgk.2.trans hks.2.symm)
    refine ⟨?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · rw [filter_snoc_false (hnone g hg)]; exact hv g hg
      · rw [filter_snoc_true hself, hfresh]
        refine ⟨by simp [freshOf], ?_⟩
        cases hb : h.basisCents <;> simp [basisSum, freshOf, hb]
    · intro k hk
      simp only [List.mem_append, List.mem_singleton] at hk
      rcases hk with hk | rfl
      · obtain ⟨g, hg, hgk⟩ := hc k hk
        exact ⟨g, List.mem_append_left _ hg, hgk⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hself⟩

theorem good_merge (hs : List HoldingIn) : Good hs (mergeHoldings hs) := by
  induction hs using List.reverseRecOn with
  | nil => exact ⟨by simp [mergeHoldings], by simp⟩
  | append_singleton hs h ih =>
    have : mergeHoldings (hs ++ [h]) = addHolding (mergeHoldings hs) h := by
      simp [mergeHoldings, List.foldl_append]
    rw [this]; exact good_add _ _ _ ih

theorem _root_.Spec.FindashApp.M2_proof : Spec.FindashApp.M2 := by
  intro hs
  obtain ⟨hv, hc⟩ := good_merge hs
  refine ⟨fun g hg => ⟨(hv g hg).1, fun hall => ?_, fun hex => ?_⟩, hc⟩
  · rw [(hv g hg).2]; exact basisSum_some _ hall
  · rw [(hv g hg).2]; exact basisSum_none _ hex

/-! ## MS1–MS4: spending and the month -/


theorem total_eq (ts : List PeriodTxn) : total ts = (ts.map (·.amountCents)).sum := by
  unfold total
  suffices h : ∀ c, List.foldl (fun s t => s + t.amountCents) c ts = c + (ts.map (·.amountCents)).sum by simpa using h 0
  induction ts with
  | nil => simp
  | cons t ts ih => intro c; simp [List.foldl, ih]; ring

theorem _root_.Spec.FindashApp.MS4_proof : Spec.FindashApp.MS4 := by
  intro ts e
  simp [monthFigures, total_eq]

theorem keep_of_imp (p : PeriodTxn → Bool) (hp : ∀ t, p t = true → t.excluded = false) :
    (fun t => p t && !t.excluded) = p := by
  funext t
  cases h : p t
  · simp
  · simp [hp t h]

theorem _root_.Spec.FindashApp.MS2_proof : Spec.FindashApp.MS2 := by
  intro ts e
  have hI : ∀ t, isIncome t = true → t.excluded = false := by intro t h; by_contra hx; simp only [Bool.not_eq_false] at hx; simp [isIncome, hx] at h
  have hS : ∀ t, isSpending t = true → t.excluded = false := by intro t h; by_contra hx; simp only [Bool.not_eq_false] at hx; simp [isSpending, hx] at h
  have hC : ∀ t, isCashTransfer t = true → t.excluded = false := by intro t h; by_contra hx; simp only [Bool.not_eq_false] at hx; simp [isCashTransfer, hx] at h
  have hV : ∀ t, isInvesting t = true → t.excluded = false := by
    intro t h; simp only [isInvesting, Bool.and_eq_true] at h; exact hC t h.1.1
  have hO : ∀ t, isOtherTransfer t = true → t.excluded = false := by
    intro t h; simp only [isOtherTransfer, Bool.and_eq_true] at h; exact hC t h.1.1.1
  have hOI : ∀ t, isOtherIn t = true → t.excluded = false := by
    intro t h; simp only [isOtherIn, Bool.and_eq_true] at h; exact hO t h.1
  have hOO : ∀ t, isOtherOut t = true → t.excluded = false := by
    intro t h; simp only [isOtherOut, Bool.and_eq_true] at h; exact hO t h.1
  have hF : ∀ t, isSavingsFlow t = true → t.excluded = false := by intro t h; by_contra hx; simp only [Bool.not_eq_false] at hx; simp [isSavingsFlow, hx] at h
  simp only [monthFigures, byCategory, List.filter_filter, keep_of_imp _ hI, keep_of_imp _ hS, keep_of_imp _ hV,
    keep_of_imp _ hOI, keep_of_imp _ hOO, keep_of_imp _ hF]

theorem sum_filter_ite {α : Type} (l : List α) (p : α → Bool) (f : α → Int) :
    ((l.filter p).map f).sum = (l.map fun x => if p x then f x else 0).sum := by
  induction l with
  | nil => simp
  | cons x l ih => by_cases h : p x <;> simp [List.filter_cons, h, ih]

theorem sum_sub_map {α : Type} (l : List α) (f g : α → Int) :
    (l.map f).sum - (l.map g).sum = (l.map fun x => f x - g x).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [← ih]; ring

theorem neg_sum_map {α : Type} (l : List α) (f : α → Int) : -(l.map f).sum = (l.map fun x => -f x).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [← ih]; ring

theorem _root_.Spec.FindashApp.MS1_proof : Spec.FindashApp.MS1 := by
  intro ts e
  simp only [monthFigures, total_eq, sum_filter_ite, sum_sub_map, zero_sub, neg_sum_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [isSpending, netted, notSpending, List.contains_iff_mem, decide_eq_true_eq]
  by_cases hx : t.excluded = true <;> by_cases hn : t.amountCents < 0 <;>
    by_cases hp : categoryOf t = "P2P" <;>
    by_cases ho : categoryOf t ∈ ["INCOME", "TRANSFER_IN", "TRANSFER_OUT", "LOAN_PAYMENTS", "CREDIT_CARD_PAYMENT"] <;>
    simp_all <;> omega

theorem sum_map_ite_cat (cs : List CategorySpend) (k : String) (a : Int) :
    ((cs.map fun c => if c.category == k then ({ category := k, spentCents := c.spentCents - a } : CategorySpend) else c).map
      (·.spentCents)).sum = (cs.map (·.spentCents)).sum - a * ((cs.map (·.category)).count k) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    by_cases h : c.category = k
    · simp only [List.map_cons, List.sum_cons, h, beq_self_eq_true, ite_true, List.count_cons]
      rw [ih]; simp; ring
    · have h' : (c.category == k) = false := by simpa using h
      simp only [List.map_cons, List.sum_cons, h', Bool.false_eq_true, ite_false, List.count_cons]
      rw [ih]; simp [h]; ring

theorem addSpend_inv (cs : List CategorySpend) (t : PeriodTxn) (hn : (cs.map (·.category)).Nodup) :
    ((addSpend cs t).map (·.category)).Nodup ∧
      ((addSpend cs t).map (·.spentCents)).sum = (cs.map (·.spentCents)).sum - t.amountCents := by
  unfold addSpend
  by_cases hany : cs.any (fun c => c.category == spendKey t) = true
  · simp only [hany, Bool.not_true, Bool.false_eq_true, ite_false]
    have hkeys : ((cs.map fun c => if c.category == spendKey t then
        ({ category := spendKey t, spentCents := c.spentCents - t.amountCents } : CategorySpend) else c).map (·.category)) =
        cs.map (·.category) := by
      simp only [List.map_map]; apply List.map_congr_left; intro c _
      by_cases h : c.category = spendKey t <;> simp [h]
    refine ⟨by rw [hkeys]; exact hn, ?_⟩
    rw [sum_map_ite_cat]
    have hmem : spendKey t ∈ cs.map (·.category) := by
      obtain ⟨c, hc, hck⟩ := List.any_eq_true.mp hany
      exact List.mem_map.mpr ⟨c, hc, by simpa using hck⟩
    rw [List.count_eq_one_of_mem hn hmem]; ring
  · simp only [Bool.not_eq_true] at hany
    simp only [hany, Bool.not_false, ite_true]
    have hnot : spendKey t ∉ cs.map (·.category) := by
      intro hm
      obtain ⟨c, hc, hck⟩ := List.mem_map.mp hm
      have := List.any_eq_false.mp hany c hc
      simp [hck] at this
    refine ⟨?_, by simp; ring⟩
    simp only [List.map_append, List.map_cons, List.map_nil]
    exact List.nodup_append.mpr ⟨hn, List.nodup_singleton _, by simpa using hnot⟩

theorem fold_inv (L : List PeriodTxn) : ∀ cs : List CategorySpend, (cs.map (·.category)).Nodup →
    ((L.foldl (fun cs t => addSpend cs t) cs).map (·.spentCents)).sum = (cs.map (·.spentCents)).sum - (L.map (·.amountCents)).sum := by
  induction L with
  | nil => intro cs _; simp
  | cons t L ih =>
    intro cs hn
    obtain ⟨hn', hs⟩ := addSpend_inv cs t hn
    simp only [List.foldl_cons]
    rw [ih _ hn', hs]
    simp; ring

theorem _root_.Spec.FindashApp.MS3_proof : Spec.FindashApp.MS3 := by
  intro ts e
  simp only [monthFigures, byCategory, total_eq]
  rw [fold_inv _ [] List.nodup_nil]
  simp

/-! ## Q6: the month's drill-downs add up to their figures -/


theorem sumCents_eq (xs : List Int) : sumCents xs = xs.sum := by
  unfold sumCents
  suffices h : ∀ c, List.foldl (fun s x => s + x) c xs = c + xs.sum by simpa using h 0
  induction xs with
  | nil => simp
  | cons x xs ih => intro c; simp [List.foldl, ih]; ring

theorem foldl_add_map {α : Type} (f : α → Int) (xs : List α) :
    List.foldl (fun s x => s + f x) 0 xs = (xs.map f).sum := by
  suffices h : ∀ c, List.foldl (fun s x => s + f x) c xs = c + (xs.map f).sum by simpa using h 0
  induction xs with
  | nil => simp
  | cons x xs ih => intro c; simp [List.foldl, ih]; ring

theorem _root_.Spec.FindashApp.Q6_proof : Spec.FindashApp.Q6 := by
  intro ts e part
  cases part <;>
    simp [monthDrill, figureOf, drillOf, expectedDrill, monthFigures, total_eq, sumCents_eq, foldl_add_map,
      Function.comp_def] <;>
    (try rw [← neg_sum_map]) <;> ring_nf

/-! ## SP1–SP4: spending everywhere else (one definition), merchants, suggestions, alerts -/


theorem _root_.Spec.FindashApp.SP1_proof : Spec.FindashApp.SP1 := by
  intro ts p
  simp only [spentIn, monthFigures, List.filter_filter]

theorem _root_.Spec.FindashApp.SP4_proof : Spec.FindashApp.SP4 := by
  intro ts m t
  simp [largeCharges, List.mem_filter]

theorem _root_.Spec.FindashApp.SP3_proof : Spec.FindashApp.SP3 := by
  intro s
  simp only [suggestedBudget]
  by_cases hs : 0 ≤ s
  · rw [Int.tdiv_eq_ediv_of_nonneg hs]
    split_ifs <;> simp only [decide_eq_true_eq, gt_iff_lt, not_lt] at * <;> omega
  · have : Int.tdiv s 3000 = -((-s) / 3000) := by
      rw [← Int.tdiv_eq_ediv_of_nonneg (by omega), Int.neg_tdiv]; simp
    rw [this]
    split_ifs <;> simp only [decide_eq_true_eq, gt_iff_lt, not_lt] at * <;> omega

theorem sum_map_ite_merchant (ms : List MerchantSpend) (k : String) (a : Int) :
    ((ms.map fun m => if m.key == k then ({ key := k, «name» := m.name, spentCents := m.spentCents - a, count := m.count + 1 } : MerchantSpend) else m).map
      (·.spentCents)).sum = (ms.map (·.spentCents)).sum - a * ((ms.map (·.key)).count k) := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    by_cases h : m.key = k
    · simp only [List.map_cons, List.sum_cons, h, beq_self_eq_true, ite_true, List.count_cons]
      rw [ih]; simp; ring
    · have h' : (m.key == k) = false := by simpa using h
      simp only [List.map_cons, List.sum_cons, h', Bool.false_eq_true, ite_false, List.count_cons]
      rw [ih]; simp [h]; ring

theorem addMerchant_inv (ms : List MerchantSpend) (t : PeriodTxn) (hn : (ms.map (·.key)).Nodup) :
    ((addMerchant ms t).map (·.key)).Nodup ∧
      ((addMerchant ms t).map (·.spentCents)).sum = (ms.map (·.spentCents)).sum - t.amountCents := by
  unfold addMerchant
  dsimp only
  generalize PDD.Str.toLowerCase t.name = k
  by_cases hany : ms.any (fun m => m.key == k) = true
  · simp only [hany, Bool.not_true, Bool.false_eq_true, ite_false]
    have hkeys : ((ms.map fun m => if m.key == k then
        ({ key := k, «name» := m.name, spentCents := m.spentCents - t.amountCents, count := m.count + 1 } : MerchantSpend) else m).map (·.key)) =
        ms.map (·.key) := by
      simp only [List.map_map]; apply List.map_congr_left; intro m _
      by_cases h : m.key = k <;> simp [h]
    refine ⟨by rw [hkeys]; exact hn, ?_⟩
    rw [sum_map_ite_merchant]
    have hmem : k ∈ ms.map (·.key) := by
      obtain ⟨m, hm, hmk⟩ := List.any_eq_true.mp hany
      exact List.mem_map.mpr ⟨m, hm, by simpa using hmk⟩
    rw [List.count_eq_one_of_mem hn hmem]; ring
  · simp only [Bool.not_eq_true] at hany
    simp only [hany, Bool.not_false, ite_true]
    have hnot : k ∉ ms.map (·.key) := by
      intro hm
      obtain ⟨m, hm', hmk⟩ := List.mem_map.mp hm
      have := List.any_eq_false.mp hany m hm'
      simp [hmk] at this
    refine ⟨?_, by simp; ring⟩
    simp only [List.map_append, List.map_cons, List.map_nil]
    exact List.nodup_append.mpr ⟨hn, List.nodup_singleton _, by simpa using hnot⟩

theorem fold_merchant (L : List PeriodTxn) : ∀ ms : List MerchantSpend, (ms.map (·.key)).Nodup →
    ((L.foldl (fun ms t => addMerchant ms t) ms).map (·.spentCents)).sum = (ms.map (·.spentCents)).sum - (L.map (·.amountCents)).sum := by
  induction L with
  | nil => intro ms _; simp
  | cons t L ih =>
    intro ms hn
    obtain ⟨hn', hs⟩ := addMerchant_inv ms t hn
    simp only [List.foldl_cons]
    rw [ih _ hn', hs]
    simp; ring

theorem _root_.Spec.FindashApp.SP2_proof : Spec.FindashApp.SP2 := by
  intro ts
  simp only [byMerchant, monthFigures, total_eq]
  rw [fold_merchant _ [] List.nodup_nil]
  simp

/-! ## AD (accounts drill adds up to the dashboard) and H1 (one history point per day, in order) -/


theorem foldl_add_line {α : Type} (f : α → Int) (xs : List α) (c : Int) :
    List.foldl (fun s a => s + f a) c xs = c + (xs.map f).sum := by
  induction xs generalizing c with
  | nil => simp
  | cons x xs ih => simp [List.foldl, ih]; ring

theorem _root_.Spec.FindashApp.AD_proof : Spec.FindashApp.AD := by
  intro accts
  refine ⟨fun f => by simp [accountsDrill, foldl_add_line], ?_, ?_, ?_⟩
  · simp only [accountsDrill, portfolio, foldl_add_line, assetsOf_eq, liabilitiesOf_eq, zero_add]
    rw [sum_filter_ite, sum_sub_map]
    congr 1; apply List.map_congr_left; intro a _
    cases hc : a.closed <;> cases h : isLiability a.type <;> simp [inAccounts, accountLine, h, hc]
  · simp only [accountsDrill, portfolio, foldl_add_line, assetsOf_eq, zero_add]
    rw [sum_filter_ite]
    congr 1; apply List.map_congr_left; intro a _
    cases hc : a.closed <;> cases h : isLiability a.type <;> simp [inAccounts, accountLine, h, hc]
  · simp only [accountsDrill, portfolio, foldl_add_line, liabilitiesOf_eq, zero_add]
    rw [sum_filter_ite]
    congr 1; apply List.map_congr_left; intro a _
    cases hc : a.closed <;> cases h : isLiability a.type <;> simp [inAccounts, accountLine, h, hc]

def HInv (st : HistState) : Prop := st.latest.KeysNodup ∧ st.byDay.KeysNodup

theorem step_inv (st : HistState) (e : HistEvent) (h : HInv st) : HInv (historyStep st e) := by
  obtain ⟨hl, hb⟩ := h
  unfold historyStep
  simp only [JsMap.ofList_entries _ hl, JsMap.ofList_entries _ hb]
  split_ifs
  · exact ⟨hl, hb⟩
  · exact ⟨JsMap.keysNodup_delete _ _ hl, JsMap.keysNodup_set _ _ _ hb⟩
  · exact ⟨JsMap.keysNodup_set _ _ _ hl, JsMap.keysNodup_set _ _ _ hb⟩

theorem hist_fold_inv (es : List HistEvent) : ∀ st, HInv st → HInv (es.foldl (fun st e => historyStep st e) st) := by
  induction es with
  | nil => intro st h; exact h
  | cons e es ih => intro st h; exact ih _ (step_inv st e h)

theorem forIn_append_points (xs : List (String × Int)) : ∀ acc : List HistPoint,
    (forIn (m := Id) xs acc fun x __s => ForInStep.yield (__s ++ [({ day := x.1, cents := x.2 } : HistPoint)])) =
      acc ++ xs.map (fun x => ({ day := x.1, cents := x.2 } : HistPoint)) := by
  induction xs with
  | nil => intro acc; simp; rfl
  | cons x xs ih =>
    intro acc
    rw [List.forIn_cons]
    show (forIn (m := Id) xs (acc ++ [({ day := x.1, cents := x.2 } : HistPoint)]) _) = _
    rw [ih]; simp

theorem cmp_le_iff (a b : HistPoint) :
    decide ((fun a b : HistPoint => if decide (a.day < b.day) = true then (-1 : Int) else if decide (a.day > b.day) = true then 1 else 0) a b ≤ 0)
      = decide (a.day ≤ b.day) := by
  by_cases h1 : a.day < b.day
  · simp [h1, le_of_lt (α := String) h1]
  · by_cases h2 : a.day > b.day
    · simp [h1, h2, not_le.mpr h2]
    · have : a.day = b.day := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      simp [h1, h2, this]

theorem _root_.Spec.FindashApp.H1_proof : Spec.FindashApp.H1 := by
  intro rows cls
  unfold netWorthHistory
  simp only [Id.run, bind, pure]
  generalize hE : List.foldl (fun st e => historyStep st e) _ (historyEvents rows cls) = E
  have hinv : HInv E := hE ▸ hist_fold_inv _ _ ⟨JsMap.keysNodup_empty, JsMap.keysNodup_empty⟩
  rw [forIn_append_points E.byDay.entries [], List.nil_append]
  set pts := E.byDay.entries.map (fun x => ({ day := x.1, cents := x.2 } : HistPoint))
  have hle : (fun __a __b : HistPoint => decide ((fun a b : HistPoint => if decide (a.day < b.day) = true then (-1 : Int)
      else if decide (a.day > b.day) = true then 1 else 0) __a __b ≤ 0)) = fun a b => decide (a.day ≤ b.day) := by
    funext a b; exact cmp_le_iff a b
  rw [hle]
  have hsorted := List.pairwise_mergeSort (le := fun a b : HistPoint => decide (a.day ≤ b.day))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact le_trans h1 h2)
    (fun a b => by simpa using le_total a.day b.day) pts
  have hnd : ((pts.mergeSort fun a b => decide (a.day ≤ b.day)).map (·.day)).Nodup := by
    have hk : (pts.map (·.day)).Nodup := by
      have h2 := hinv.2
      unfold JsMap.KeysNodup at h2
      simpa [pts, List.map_map, Function.comp_def] using h2
    exact (List.Perm.map _ (List.mergeSort_perm _ _)).nodup_iff.mpr hk
  have hne := List.pairwise_map.mp hnd
  exact (hsorted.and hne).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne (α := String) (by simpa using h1) h2

/-! ## AS1–AS2: the Assets tab's drill-downs add up (Q6) -/


theorem lineTotal_eq (ls : List WhatLine) : lineTotal ls = (ls.map (·.cents)).sum := by
  unfold lineTotal; rw [foldl_add_map (fun l : WhatLine => l.cents)]

theorem sum_classes_single (k₀ : AssetClass) (v : Int) :
    (assetClasses.map fun k => if (k₀ == k) = true then v else 0).sum = v := by
  cases k₀ <;> simp [assetClasses]

theorem classTotals_sum (ls : List WhatLine) : ((classTotals ls).map (·.cents)).sum = lineTotal ls := by
  simp only [classTotals, classValue, lineTotal_eq, List.map_map, Function.comp_def]
  induction ls with
  | nil => simp [assetClasses]
  | cons l ls ih =>
    have h1 := sum_classes_single l.cls l.cents
    simp only [assetClasses, List.filter_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1 ih ⊢
    cases hc : l.cls <;> simp [hc] at h1 ih ⊢ <;> linarith

theorem _root_.Spec.FindashApp.AS1_proof : Spec.FindashApp.AS1 := by
  intro ls
  rw [← classTotals_sum]
  simp only [shownClasses, classOffset]
  rw [foldl_add_map (fun c : ClassTotal => c.cents)]
  generalize classTotals ls = cs
  induction cs with
  | nil => simp
  | cons c cs ih => by_cases h : c.cents > 0 <;> simp [List.filter_cons, h] at ih ⊢ <;> linarith

theorem sum_map_ite_part (ps : List WhatPart) (k : String) (a : Int) :
    ((ps.map fun p => if p.label == k then ({ label := p.label, cents := p.cents + a } : WhatPart) else p).map
      (·.cents)).sum = (ps.map (·.cents)).sum + a * ((ps.map (·.label)).count k) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    by_cases h : p.label = k
    · simp only [List.map_cons, List.sum_cons, h, beq_self_eq_true, ite_true, List.count_cons]
      rw [ih]; simp; ring
    · have h' : (p.label == k) = false := by simpa using h
      simp only [List.map_cons, List.sum_cons, h', Bool.false_eq_true, ite_false, List.count_cons]
      rw [ih]; simp [h]; ring

theorem addPart_inv (ps : List WhatPart) (l : WhatLine) (hn : (ps.map (·.label)).Nodup) :
    ((addPart ps l).map (·.label)).Nodup ∧
      ((addPart ps l).map (·.cents)).sum = (ps.map (·.cents)).sum + l.cents := by
  unfold addPart
  by_cases hany : ps.any (fun p => p.label == l.label) = true
  · simp only [hany, Bool.not_true, Bool.false_eq_true, ite_false]
    have hkeys : ((ps.map fun p => if p.label == l.label then
        ({ label := p.label, cents := p.cents + l.cents } : WhatPart) else p).map (·.label)) = ps.map (·.label) := by
      simp only [List.map_map]; apply List.map_congr_left; intro p _
      by_cases h : p.label = l.label <;> simp [h]
    refine ⟨by rw [hkeys]; exact hn, ?_⟩
    rw [sum_map_ite_part]
    have hmem : l.label ∈ ps.map (·.label) := by
      obtain ⟨p, hp, hpl⟩ := List.any_eq_true.mp hany
      exact List.mem_map.mpr ⟨p, hp, by simpa using hpl⟩
    rw [List.count_eq_one_of_mem hn hmem]; ring
  · simp only [Bool.not_eq_true] at hany
    simp only [hany, Bool.not_false, ite_true]
    have hnot : l.label ∉ ps.map (·.label) := by
      intro hm
      obtain ⟨p, hp, hpl⟩ := List.mem_map.mp hm
      have := List.any_eq_false.mp hany p hp
      simp [hpl] at this
    refine ⟨?_, by simp⟩
    simp only [List.map_append, List.map_cons, List.map_nil]
    exact List.nodup_append.mpr ⟨hn, List.nodup_singleton _, by simpa using hnot⟩

theorem fold_part (L : List WhatLine) : ∀ ps : List WhatPart, (ps.map (·.label)).Nodup →
    ((L.foldl (fun ps l => addPart ps l) ps).map (·.cents)).sum = (ps.map (·.cents)).sum + (L.map (·.cents)).sum := by
  induction L with
  | nil => intro ps _; simp
  | cons l L ih =>
    intro ps hn
    obtain ⟨hn', hs⟩ := addPart_inv ps l hn
    simp only [List.foldl_cons]
    rw [ih _ hn', hs]
    simp; ring

theorem _root_.Spec.FindashApp.AS2_proof : Spec.FindashApp.AS2 := by
  intro ls k
  simp only [classParts, classValue, lineTotal_eq]
  rw [fold_part _ [] List.nodup_nil]
  simp

/-! ## FA1: the advisor's and brief's net worth figures are the dashboard's -/


def nwStep (a : Holdings) (s : Int × Int × Int × Int) : Int × Int × Int × Int :=
  if a.closed then s else
    (s.1 + (if isLiability a.type then 0 else a.cents),
     s.2.1 + (if isLiability a.type then a.cents else 0),
     s.2.2.1 + (if (a.type == AccountType.checking || a.type == AccountType.savings) then a.cents else 0),
     s.2.2.2 + (if isInvestedType a.type then a.cents else 0))

theorem forIn_yield_id {α σ : Type} (xs : List α) (g : α → σ → σ) : ∀ s,
    (forIn (m := Id) xs s fun a s => ForInStep.yield (g a s)) = xs.foldl (fun s a => g a s) s := by
  induction xs with
  | nil => intro s; rfl
  | cons x xs ih => intro s; rw [List.forIn_cons]; exact ih _

def nwA (a : Holdings) : Int := if (a.closed || isLiability a.type) = true then 0 else a.cents
def nwD (a : Holdings) : Int := if (!a.closed && isLiability a.type) = true then a.cents else 0
def nwL (a : Holdings) : Int :=
  if (!a.closed && (a.type == AccountType.checking || a.type == AccountType.savings)) = true then a.cents else 0
def nwI (a : Holdings) : Int := if (!a.closed && isInvestedType a.type) = true then a.cents else 0

theorem nwStep_eq (a : Holdings) (s : Int × Int × Int × Int) :
    nwStep a s = (s.1 + nwA a, s.2.1 + nwD a, s.2.2.1 + nwL a, s.2.2.2 + nwI a) := by
  unfold nwStep nwA nwD nwL nwI
  cases hc : a.closed <;> simp

theorem nw_fold (xs : List Holdings) : ∀ s, xs.foldl (fun s a => nwStep a s) s =
    (s.1 + (xs.map nwA).sum, s.2.1 + (xs.map nwD).sum, s.2.2.1 + (xs.map nwL).sum, s.2.2.2 + (xs.map nwI).sum) := by
  induction xs with
  | nil => intro s; simp
  | cons a xs ih =>
    intro s
    rw [List.foldl_cons, ih, nwStep_eq]
    simp only [List.map_cons, List.sum_cons, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩

theorem netWorthFacts_eq (accts : List Holdings) :
    netWorthFacts accts =
      let r := accts.foldl (fun s a => nwStep a s) (0, 0, 0, 0)
      { assets := r.1, debts := r.2.1, netWorth := r.1 - r.2.1, liquid := r.2.2.1, invested := r.2.2.2 } := by
  unfold netWorthFacts
  simp only [Id.run, bind, pure]
  have hb : (fun (a : Holdings) (__s : Int × Int × Int × Int) =>
      if a.closed = true then ForInStep.yield (__s.1, __s.2.1, __s.2.2.1, __s.2.2.2)
      else
        if isLiability a.type = true then
          if (a.type == AccountType.checking || a.type == AccountType.savings) = true then
            if isInvestedType a.type = true then
              ForInStep.yield (__s.1, __s.2.1 + a.cents, __s.2.2.1 + a.cents, __s.2.2.2 + a.cents)
            else ForInStep.yield (__s.1, __s.2.1 + a.cents, __s.2.2.1 + a.cents, __s.2.2.2)
          else
            if isInvestedType a.type = true then
              ForInStep.yield (__s.1, __s.2.1 + a.cents, __s.2.2.1, __s.2.2.2 + a.cents)
            else ForInStep.yield (__s.1, __s.2.1 + a.cents, __s.2.2.1, __s.2.2.2)
        else
          if (a.type == AccountType.checking || a.type == AccountType.savings) = true then
            if isInvestedType a.type = true then
              ForInStep.yield (__s.1 + a.cents, __s.2.1, __s.2.2.1 + a.cents, __s.2.2.2 + a.cents)
            else ForInStep.yield (__s.1 + a.cents, __s.2.1, __s.2.2.1 + a.cents, __s.2.2.2)
          else
            if isInvestedType a.type = true then
              ForInStep.yield (__s.1 + a.cents, __s.2.1, __s.2.2.1, __s.2.2.2 + a.cents)
            else ForInStep.yield (__s.1 + a.cents, __s.2.1, __s.2.2.1, __s.2.2.2)) =
      fun a s => ForInStep.yield (nwStep a s) := by
    funext a s
    obtain ⟨s1, s2, s3, s4⟩ := s
    cases hc : a.closed <;> cases hl : isLiability a.type <;>
      cases hq : (a.type == AccountType.checking || a.type == AccountType.savings) <;>
      cases hi : isInvestedType a.type <;> simp [nwStep, hc, hl, hq, hi]
  rw [hb, forIn_yield_id]

theorem _root_.Spec.FindashApp.FA1_proof : Spec.FindashApp.FA1 := by
  intro accts
  rw [netWorthFacts_eq, nw_fold]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [portfolio, assetsOf_eq, zero_add]; rfl
  · simp only [portfolio, liabilitiesOf_eq, zero_add]; rfl
  · simp only [portfolio, assetsOf_eq, liabilitiesOf_eq, zero_add]; rfl
  · simp only [accountsDrill, foldl_add_line, zero_add]
    rw [sum_filter_ite]
    congr 1; apply List.map_congr_left; intro a _
    cases hc : a.closed <;> simp [nwI, inAccounts, accountLine, isInvestedType, hc]

end Proofs.FindashApp

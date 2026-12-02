import Spec.FindashApp
import PDD.SQLLemmas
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

def Pres (s : DB) (x : String) : Prop := ∃ r ∈ rowsOf s "transactions", getCol table_transactions r "id" = .text x
def HasTxns (s : DB) : Prop := "transactions" ∈ s.map Prod.fst

theorem hsT : schemaOf schema "transactions" = table_transactions := rfl

theorem cascade_overrides_keeps (sch : List TableSchema) (hs : sch = schema) (fuel : Nat) (db : DB) (g : List Row) :
    rowsOf (cascade sch fuel db "txn_overrides" g) "transactions" = rowsOf db "transactions" := by
  subst hs
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [cascade, schema, List.foldl, table_accounts, table_transactions, table_txn_overrides]
    simp
    exact rowsOf_setRows_other _ _ (by decide)

theorem cascade_txn_rows (fuel : Nat) (db : DB) (gone : List Row) (h : HasTxns db) :
    rowsOf (cascade schema (fuel + 1) db "transactions" gone) "transactions" =
      (rowsOf db "transactions").filter (fun r => !gone.contains r) := by
  simp only [cascade, schema, List.foldl, table_accounts, table_transactions, table_txn_overrides]
  simp
  split
  · exact rowsOf_setRows_mem _ _ _ h
  · rw [cascade_overrides_keeps]
    · exact rowsOf_setRows_mem _ _ _ h
    · rfl

theorem getCol_id_ne_nil {r : Row} {x : String} (h : getCol table_transactions r "id" = .text x) : r ≠ [] := by
  rintro rfl; simp [getCol] at h

theorem deleteTxn_step {s s' : DB} {y : String} (h : deleteTxn_t s y = .ok s') (hT : HasTxns s) :
    HasTxns s' ∧ ∀ x, x ≠ y → Pres s x → Pres s' x := by
  simp only [deleteTxn_t, deleteTxn, deleteTxn_q] at h
  have h' := exec_delete_eq h
  subst h'
  refine ⟨by unfold HasTxns; rw [cascade_names]; exact hT, ?_⟩
  rintro x hxy ⟨r, hr, hid⟩
  refine ⟨r, ?_, hid⟩
  rw [show schema.length + 1 = 3 + 1 from rfl, cascade_txn_rows _ _ _ hT]
  refine List.mem_filter.mpr ⟨hr, ?_⟩
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  intro hc
  have hg := List.contains_iff_mem.mp hc
  have hw := (List.mem_filter.mp hg).2
  have hlen : (table_transactions.cols.map (·.name)).idxOf "id" < r.length := by
    have := getCol_id_ne_nil hid
    cases r with
    | nil => contradiction
    | cons _ _ => simp [table_transactions]
  have hl := lookup_bind_append table_transactions "transactions" "id" r [] (by simp [table_transactions]) hlen
  rw [List.append_nil] at hl
  simp only [Option.map_some, Option.getD_some, holds, eval, hsT, hl, hid] at hw
  simp [cmpOp, Value.cmp, Value.truth, Value.ofBool, compare_eq_iff_eq] at hw
  exact hxy hw

theorem upsertTxn_step {s s' : DB} {id acc date desc : String} {amt : Int} {cat mer : Option String} {pend : Int}
    (h : upsertTxn_t s id acc date desc amt cat mer pend = .ok s') (hT : HasTxns s) :
    HasTxns s' ∧ Pres s' id ∧ ∀ x, Pres s x → Pres s' x := by
  simp only [upsertTxn_t, upsertTxn, upsertTxn_q] at h
  have hnames : ∀ rs, HasTxns (setRows s "transactions" rs) := fun rs => by
    unfold HasTxns; rw [setRows_names]; exact hT
  rcases exec_upsert_cases h with ⟨_, rfl⟩ | ⟨old, hold, rfl⟩
  · refine ⟨hnames _, ?_, ?_⟩
    · refine ⟨_, by rw [rowsOf_setRows_mem _ _ _ hT]; exact List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
      simp [proposedRow, hsT, table_transactions, getCol, colIdx, eval]
    · rintro x ⟨r, hr, hid⟩
      exact ⟨r, by rw [rowsOf_setRows_mem _ _ _ hT]; exact List.mem_append_left _ hr, hid⟩
  · obtain ⟨hold_in, cols, hcols, hkey⟩ := mem_clashes hold
    have hoid : getCol table_transactions old "id" = .text id := by
      simp only [hsT, table_transactions, List.mem_cons, List.not_mem_nil, or_false] at hcols
      subst hcols
      simp only [keyOf, hsT, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hkey
      rw [hkey]
      simp [proposedRow, hsT, table_transactions, getCol, colIdx, eval]
    have hnew : ∀ (ps : Params) P sets, (sets.find? (·.1 == "id")) = none →
        getCol table_transactions (upsertRow schema ps "transactions" old P sets) "id" = getCol table_transactions old "id" := by
      intro ps P sets hs
      simp [upsertRow, hsT, table_transactions, getCol, colIdx, hs]
    refine ⟨hnames _, ?_, ?_⟩
    · refine ⟨_, by rw [rowsOf_setRows_mem _ _ _ hT]; exact List.mem_map_of_mem hold_in, ?_⟩
      simp only [beq_self_eq_true, if_true]
      rw [hnew _ _ _ (by decide), hoid]
    · rintro x ⟨r, hr, hid⟩
      by_cases hro : r = old
      · subst hro
        refine ⟨_, by rw [rowsOf_setRows_mem _ _ _ hT]; exact List.mem_map_of_mem hr, ?_⟩
        simp only [beq_self_eq_true, if_true]
        rw [hnew _ _ _ (by decide), hid]
      · exact ⟨r, by rw [rowsOf_setRows_mem _ _ _ hT]; exact List.mem_map.mpr ⟨r, hr, by simp [hro]⟩, hid⟩

theorem ok_upsertTxn (s : DB) (id acc date desc : String) (amt : Int) (cat mer : Option String) (pend : Int) :
    Ok (Queries.ofDB.upsertTxn id acc date desc amt cat mer pend) s
      (fun _ s' => upsertTxn_t s id acc date desc amt cat mer pend = .ok s') := by
  intro a s' h
  simp only [Queries.ofDB, PDD.Eff.run, StateT.run, Bind.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, Pure.pure, Except.pure, set, MonadStateOf.set] at h
  cases h1 : upsertTxn_t s id acc date desc amt cat mer pend with
  | error err => simp [h1, throw, throwThe, MonadExceptOf.throw, StateT.lift, Bind.bind, Except.bind] at h
  | ok s1 => simp [h1, StateT.set, Pure.pure, Except.pure] at h; rw [← h]

theorem ok_deleteTxn (s : DB) (id : String) :
    Ok (Queries.ofDB.deleteTxn id) s (fun _ s' => deleteTxn_t s id = .ok s') := by
  intro a s' h
  simp only [Queries.ofDB, PDD.Eff.run, StateT.run, Bind.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, Pure.pure, Except.pure, set, MonadStateOf.set] at h
  cases h1 : deleteTxn_t s id with
  | error err => simp [h1, throw, throwThe, MonadExceptOf.throw, StateT.lift, Bind.bind, Except.bind] at h
  | ok s1 => simp [h1, StateT.set, Pure.pure, Except.pure] at h; rw [← h]

theorem upserts_loop (L : List TxnRef) : ∀ s, HasTxns s →
    Ok (forIn L PUnit.unit fun t (_ : PUnit) => do
          Queries.ofDB.upsertTxn t.id t.accountId t.date t.description t.amountCents t.category t.merchant t.pending
          pure (ForInStep.yield PUnit.unit)) s
      (fun _ s' => HasTxns s' ∧ (∀ t ∈ L, Pres s' t.id) ∧ ∀ x, Pres s x → Pres s' x) := by
  induction L with
  | nil => intro s hs; rw [List.forIn_nil]; exact ok_pure ⟨hs, by simp, fun _ h => h⟩
  | cons t L ih =>
    intro s hs
    rw [List.forIn_cons]
    apply ok_bind
    apply ok_bind
    intro _ s1 h1
    have ⟨hT1, hP1, hK1⟩ := upsertTxn_step (ok_upsertTxn s _ _ _ _ _ _ _ _ _ _ h1) hs
    apply ok_pure
    refine ok_mono (ih s1 hT1) ?_
    rintro _ s2 ⟨hT2, hP2, hK2⟩
    refine ⟨hT2, ?_, fun x hx => hK2 x (hK1 x hx)⟩
    intro u hu
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact hK2 _ hP1
    · exact hP2 u hu

theorem ok_writeUpserts (plan : SyncPlan) (s : DB) (hs : HasTxns s) :
    Ok (writeUpserts Queries.ofDB plan) s
      (fun _ s' => HasTxns s' ∧ (∀ t ∈ plan.upserts, Pres s' t.id) ∧ ∀ x, Pres s x → Pres s' x) := by
  unfold writeUpserts
  apply ok_bind
  exact ok_mono (upserts_loop plan.upserts s hs) fun _ s' h => ok_pure h

theorem ok_writeDeletes (plan : SyncPlan) (x : String) (hx : x ∉ plan.deletes) (s : DB) (hs : HasTxns s ∧ Pres s x) :
    Ok (writeDeletes Queries.ofDB plan) s (fun _ s' => HasTxns s' ∧ Pres s' x) := by
  unfold writeDeletes
  apply ok_bind
  refine ok_mono (ok_forIn plan.deletes _ (fun _ s => HasTxns s ∧ Pres s x) ?_ PUnit.unit s hs) fun _ s' h => ok_pure h
  intro y hy _ s0 ⟨hT, hP⟩
  apply ok_bind
  intro _ s1 h1
  have ⟨hT1, hK1⟩ := deleteTxn_step (ok_deleteTxn s0 y _ _ h1) hT
  exact ok_pure ⟨hT1, hK1 x (by rintro rfl; exact hx hy) hP⟩

theorem _root_.Spec.FindashApp.S4_proof : Spec.FindashApp.S4 := by
  intro known added modified removed db db' hT h t ht hk hr
  rw [run_bind] at h
  split at h
  · next u s1 h1 =>
    have ⟨hT1, hP1, _⟩ := ok_writeUpserts _ db hT u s1 h1
    have hup := (Spec.FindashApp.S1_proof known added modified removed t ht hk).1
    exact (ok_writeDeletes _ t.id hr s1 ⟨hT1, hP1 t hup⟩ () db' h).2
  · cases h

end Writes

/-! ## Q4: a split charge never counts for more than the charge -/

theorem _root_.Spec.FindashApp.Q4_proof : Spec.FindashApp.Q4 := by
  intro db r hr a ha hneg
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

end Proofs.FindashApp

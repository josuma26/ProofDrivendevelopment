import Spec.FindashCore
/-! Proofs for `Spec.FindashCore`: the TypeScript core (pdd-ts) over the SQL queries (pdd-sql),
end to end, with the generic lemmas of PDD.SQLLemmas and PDD.Eff. -/

namespace Proofs.FindashCore
open PDD PDD.SQL PDD.Eff ts.findash_core sql.findash_core Spec.FindashCore

theorem _root_.Spec.FindashCore.D1_proof : Spec.FindashCore.D1 := by
  intro db db' item h
  simp only [disconnect, Queries.ofDB, PDD.Eff.run, StateT.run, Bind.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, set, MonadStateOf.set] at h
  cases h1 : closeItemAccounts_t db item with
  | error e => simp [h1, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h
  | ok db1 =>
    cases h2 : deleteItem_t db1 item with
    | error e => simp [h1, h2, StateT.set, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift,
        Bind.bind, Except.bind] at h
    | ok db2 =>
      simp [h1, h2, StateT.set, Pure.pure, Except.pure] at h
      subst h
      simp only [closeItemAccounts_t, closeItemAccounts, closeItemAccounts_q] at h1
      simp only [deleteItem_t, deleteItem, deleteItem_q] at h2
      have hsch : schemaOf schema "accounts" = table_accounts := rfl
      have hupd := exec_update_eq h1
      have hdel := exec_delete_shrinks h2
      intro a ha hai
      unfold openAccounts_t at ha
      obtain ⟨r, hr, hdec⟩ := List.mem_filterMap.mp ha
      simp only [openAccounts] at hr
      obtain ⟨row, hrow, hw, rfl⟩ := mem_runSelect_single (q := openAccounts_q) rfl rfl rfl rfl rfl hr
      have hrow1 := (hdel _).subset hrow
      rw [hupd] at hrow1
      rcases rowsOf_setRows_self db "accounts" (updatedRows schema db [("item", Value.text item)] "accounts"
          [("closed", Ex.lit (Value.int 1))] (some (Ex.bin BinOp.eq (Ex.col "accounts" "item_id") (Ex.param "item"))))
        with hs | ⟨hs, _⟩ <;> rw [hs] at hrow1
      · simp only [updatedRows, List.mem_map] at hrow1
        obtain ⟨r0, _, hrow_eq⟩ := hrow1
        subst hrow_eq
        by_cases hw0 : holds [("item", Value.text item)]
            (SQL.bind (schemaOf schema "accounts") "accounts" r0)
            (Ex.bin BinOp.eq (Ex.col "accounts" "item_id") (Ex.param "item")) = true
        · -- the account was closed by the update: closed = 1, so it is not open
          simp only [hw0, Option.map_some, Option.getD_some, ite_true] at hw
          simp [openAccounts_q, hsch, table_accounts, holds, eval, lookup, SQL.bind, cmpOp, Value.cmp, Value.truth,
            Value.ofBool] at hw
        · -- untouched, and its item_id is not the disconnected item
          simp only [hw0, Option.map_some, Option.getD_some, Bool.false_eq_true, ite_false] at hw hdec
          simp only [openAccounts_q, List.map_cons, List.map_nil, openAccounts_Row.decode] at hdec
          apply hw0
          simp [Option.bind_eq_some_iff, Value.asOptText] at hdec
          obtain ⟨x1, -, x2, -, x3, hx3, ha⟩ := hdec
          subst ha
          simp only at hai
          subst hai
          generalize hv : eval [] [SQL.bind (schemaOf schema "accounts") "accounts" r0]
            (SQL.bind (schemaOf schema "accounts") "accounts" r0) (Ex.col "accounts" "item_id") = v at hx3
          cases v <;> simp [Value.asOptText] at hx3
          subst hx3
          simp only [eval] at hv
          simp [holds, eval, hv, cmpOp, Value.cmp, Value.truth, Value.ofBool]
      · simp at hrow1


/-! ## Rule overrides (D2, D3): the upsert, then the loop -/


set_option maxHeartbeats 1000000 in
theorem lookup_old (old r : Row) (n : String)
    (hn : n = "txn_id" ∨ n = "category" ∨ n = "excluded" ∨ n = "my_share" ∨ n = "source") :
    lookup ("txn_overrides", n) (upsertEnv schema "txn_overrides" old r) = getCol table_txn_overrides old n := by
  have hs : schemaOf schema "txn_overrides" = table_txn_overrides := rfl
  rcases old with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨f, rest⟩⟩⟩⟩⟩ <;>
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
  simp [lookup, upsertEnv, hs, table_txn_overrides, PDD.SQL.bind, getCol, colIdx, List.find?_append, List.find?_map, Function.comp_def, List.find?_eq_none.mpr]

set_option maxHeartbeats 1000000 in
theorem lookup_new (old r : Row) (n : String)
    (hn : n = "txn_id" ∨ n = "category" ∨ n = "excluded" ∨ n = "my_share" ∨ n = "source") :
    lookup ("excluded", n) (upsertEnv schema "txn_overrides" old r) = getCol table_txn_overrides r n := by
  have hs : schemaOf schema "txn_overrides" = table_txn_overrides := rfl
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨f, rest⟩⟩⟩⟩⟩ <;>
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
  simp [lookup, upsertEnv, hs, table_txn_overrides, PDD.SQL.bind, getCol, colIdx, List.find?_append, List.find?_map, Function.comp_def, List.find?_eq_none.mpr]


theorem d3 {db db' : DB} {txn cat : String} {e : Int} (h : ruleOverride_t db txn cat e = .ok db') :
    ∀ old ∈ rowsOf db "txn_overrides", getCol table_txn_overrides old "source" ≠ .text "rule" →
      old ∈ rowsOf db' "txn_overrides" := by
  intro old hold hsrc
  simp only [ruleOverride_t, ruleOverride, ruleOverride_q] at h
  cases hc : clashes (schemaOf schema "txn_overrides") (rowsOf db "txn_overrides")
      (proposedRow schema db [("txn", .text txn), ("category", .text cat), ("excluded", .int e)] "txn_overrides"
        ["txn_id", "category", "excluded", "source"] [Ex.param "txn", Ex.param "category", Ex.param "excluded", Ex.lit (.text "rule")]) with
  | nil =>
    rw [exec_insert_new hc h]
    rcases rowsOf_setRows_self db "txn_overrides" (rowsOf db "txn_overrides" ++ _) with h1 | ⟨_, h2⟩
    · rw [h1]; exact List.mem_append_left _ hold
    · rw [h2] at hold; cases hold
  | cons c rest =>
    obtain ⟨hy, hn⟩ := exec_insert_update hc h
    by_cases hw : ((some (Ex.bin BinOp.eq (Ex.col "txn_overrides" "source") (Ex.lit (Value.text "rule")))).map
        (holds [("txn", .text txn), ("category", .text cat), ("excluded", .int e)] (upsertEnv schema "txn_overrides" c
          (proposedRow schema db [("txn", .text txn), ("category", .text cat), ("excluded", .int e)] "txn_overrides"
            ["txn_id", "category", "excluded", "source"] [Ex.param "txn", Ex.param "category", Ex.param "excluded", Ex.lit (.text "rule")])))).getD true = true
    · rw [hy hw]
      have hne : (old == c) = false := by
        rw [beq_eq_false_iff_ne]
        rintro rfl
        apply hsrc
        simp only [Option.map_some, Option.getD_some, holds] at hw
        simp only [eval, lookup_old _ _ "source" (by simp)] at hw
        generalize getCol table_txn_overrides old "source" = v at hw ⊢
        cases v <;> simp_all [cmpOp, Value.cmp, Value.truth, Value.ofBool, compare_eq_iff_eq]
      rcases rowsOf_setRows_self db "txn_overrides" (List.map _ (rowsOf db "txn_overrides")) with h1 | ⟨_, h2⟩
      · rw [h1]; exact List.mem_map.mpr ⟨old, hold, by simp [hne]⟩
      · rw [h2] at hold; cases hold
    · rw [hn (by simpa using hw)]; exact hold

abbrev PS (txn cat : String) (e : Int) : Params := [("txn", .text txn), ("category", .text cat), ("excluded", .int e)]
abbrev prop (db : DB) (txn cat : String) (e : Int) : Row :=
  proposedRow schema db (PS txn cat e) "txn_overrides" ["txn_id", "category", "excluded", "source"]
    [Ex.param "txn", Ex.param "category", Ex.param "excluded", Ex.lit (.text "rule")]
abbrev SETS : List (String × Ex) := [("category", Ex.coalesce [Ex.excluded "category", Ex.col "txn_overrides" "category"]),
  ("excluded", Ex.caseWhen [((Ex.excluded "excluded").isNull false, Ex.lit Value.null),
    ((Ex.col "txn_overrides" "excluded").isNull false, Ex.lit Value.null),
    (Ex.bin BinOp.ge (Ex.excluded "excluded") (Ex.col "txn_overrides" "excluded"), Ex.excluded "excluded")]
    (Ex.col "txn_overrides" "excluded"))]

theorem prop_excluded (db : DB) (txn cat : String) (e : Int) :
    getCol table_txn_overrides (prop db txn cat e) "excluded" = .int e := by
  have hs : schemaOf schema "txn_overrides" = table_txn_overrides := rfl
  simp [proposedRow, hs, table_txn_overrides, getCol, colIdx, eval]

theorem upsert_txn_id (db : DB) (txn cat : String) (e : Int) (old : Row) :
    getCol table_txn_overrides (upsertRow schema (PS txn cat e) "txn_overrides" old (prop db txn cat e) SETS) "txn_id" =
      getCol table_txn_overrides old "txn_id" := by
  have hs : schemaOf schema "txn_overrides" = table_txn_overrides := rfl
  simp [upsertRow, hs, table_txn_overrides, getCol, colIdx]

theorem upsert_excluded (db : DB) (txn cat : String) (e v : Int) (old : Row)
    (hv : getCol table_txn_overrides old "excluded" = .int v) :
    getCol table_txn_overrides (upsertRow schema (PS txn cat e) "txn_overrides" old (prop db txn cat e) SETS) "excluded" =
      .int (max e v) := by
  have hs : schemaOf schema "txn_overrides" = table_txn_overrides := rfl
  simp only [upsertRow, getCol]
  rw [hs]
  simp only [table_txn_overrides, colIdx]
  simp only [List.find?_cons, List.find?_nil]
  simp [eval, lookup_old _ _ "excluded" (by simp), lookup_new _ _ "excluded" (by simp), prop_excluded, hv,
    Value.truth, Value.ofBool, cmpOp, Value.cmp]
  by_cases hlt : e < v
  · rw [if_pos (Int.compare_eq_lt.mpr hlt)]; simp; omega
  · rw [if_neg (by rw [Int.compare_eq_lt]; exact hlt)]
    simp [eval, lookup_new _ _ "excluded" (by simp), prop_excluded]; omega

theorem d2 {db db' : DB} {txn cat : String} {e : Int} (h : ruleOverride_t db txn cat e = .ok db') :
    ∀ old ∈ rowsOf db "txn_overrides", ∀ v, getCol table_txn_overrides old "excluded" = .int v →
      ∃ new ∈ rowsOf db' "txn_overrides", getCol table_txn_overrides new "txn_id" = getCol table_txn_overrides old "txn_id" ∧
        ∃ v', getCol table_txn_overrides new "excluded" = .int v' ∧ v ≤ v' := by
  intro old hold v hv
  have keep : old ∈ rowsOf db' "txn_overrides" → ∃ new ∈ rowsOf db' "txn_overrides",
      getCol table_txn_overrides new "txn_id" = getCol table_txn_overrides old "txn_id" ∧
        ∃ v', getCol table_txn_overrides new "excluded" = .int v' ∧ v ≤ v' :=
    fun hm => ⟨old, hm, rfl, v, hv, le_refl v⟩
  simp only [ruleOverride_t, ruleOverride, ruleOverride_q] at h
  cases hc : clashes (schemaOf schema "txn_overrides") (rowsOf db "txn_overrides") (prop db txn cat e) with
  | nil =>
    apply keep
    rw [exec_insert_new hc h]
    rcases rowsOf_setRows_self db "txn_overrides" (rowsOf db "txn_overrides" ++ _) with h1 | ⟨_, h2⟩
    · rw [h1]; exact List.mem_append_left _ hold
    · rw [h2] at hold; cases hold
  | cons c rest =>
    obtain ⟨hy, hn⟩ := exec_insert_update hc h
    by_cases hw : ((some (Ex.bin BinOp.eq (Ex.col "txn_overrides" "source") (Ex.lit (Value.text "rule")))).map
        (holds (PS txn cat e) (upsertEnv schema "txn_overrides" c (prop db txn cat e)))).getD true = true
    · rw [hy hw]
      rcases rowsOf_setRows_self db "txn_overrides" (List.map _ (rowsOf db "txn_overrides")) with h1 | ⟨_, h2⟩
      · rw [h1]
        by_cases hoc : old = c
        · subst hoc
          refine ⟨_, List.mem_map.mpr ⟨old, hold, by simp⟩, upsert_txn_id db txn cat e old, max e v,
            upsert_excluded db txn cat e v old hv, le_max_right e v⟩
        · exact ⟨old, List.mem_map.mpr ⟨old, hold, by simp [hoc]⟩, rfl, v, hv, le_refl v⟩
      · rw [h2] at hold; cases hold
    · apply keep
      rw [hn (by simpa using hw)]; exact hold


theorem ok_ruleOverride (s : DB) (t c : String) (e : Int) :
    Ok (Queries.ofDB.ruleOverride t c e) s (fun _ s' => ruleOverride_t s t c e = .ok s') := by
  intro a s' h
  simp only [Queries.ofDB, PDD.Eff.run, StateT.run, Bind.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, set, MonadStateOf.set] at h
  cases h1 : ruleOverride_t s t c e with
  | error err => simp [h1, throw, throwThe, MonadExceptOf.throw, StateT.lift, Bind.bind, Except.bind] at h
  | ok s1 => simp [h1, StateT.set, Pure.pure, Except.pure] at h; rw [← h]

theorem ok_applyRules (ms : List RuleMatch) (I : DB → Prop)
    (step : ∀ s s' t c e, I s → ruleOverride_t s t c e = .ok s' → I s') (s : DB) (hs : I s) :
    Ok (applyRules Queries.ofDB ms) s (fun _ s' => I s') := by
  unfold applyRules
  apply ok_bind
  refine ok_mono (ok_forIn ms _ (fun _ s => I s) ?_ PUnit.unit s hs) fun _ s' h => ok_pure h
  intro m _ _ s0 h0
  apply ok_bind
  intro _ s1 h1
  exact ok_pure (step s0 s1 _ _ _ h0 (ok_ruleOverride s0 _ _ _ _ _ h1))

theorem _root_.Spec.FindashCore.D2_proof : Spec.FindashCore.D2 := by
  intro db db' ms h old hold v hv
  let I : DB → Prop := fun s => ∃ new ∈ rowsOf s "txn_overrides",
    getCol table_txn_overrides new "txn_id" = getCol table_txn_overrides old "txn_id" ∧
    ∃ v', getCol table_txn_overrides new "excluded" = .int v' ∧ v ≤ v'
  refine (ok_applyRules ms I ?_ db ⟨old, hold, rfl, v, hv, le_refl v⟩).of_run h
  rintro s s' t c e ⟨n, hn, hid, v', hv', hle⟩ hs
  obtain ⟨n', hn', hid', v'', hv'', hle'⟩ := d2 hs n hn v' hv'
  exact ⟨n', hn', hid'.trans hid, v'', hv'', le_trans hle hle'⟩

theorem _root_.Spec.FindashCore.D3_proof : Spec.FindashCore.D3 := by
  intro db db' ms h old hold hsrc
  exact (ok_applyRules ms (fun s => old ∈ rowsOf s "txn_overrides")
    (fun _ _ _ _ _ hm hs => d3 hs old hm hsrc) db hold).of_run h

end Proofs.FindashCore

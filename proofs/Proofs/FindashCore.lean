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

end Proofs.FindashCore

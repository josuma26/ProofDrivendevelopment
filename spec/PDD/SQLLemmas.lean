import PDD.SQL
import Mathlib.Data.List.Sort
/-!
# PDD.SQLLemmas — reasoning about queries (any schema, any query, any source language)

Generic lemmas over PDD.SQL's evaluator, so properties of queries are proven once per construct
and reused by every language binding (pdd-ts today): table access (`rowsOf`/`setRows`), the
results of UPDATE and DELETE (with cascades: tables only shrink), and SELECT over one table.
-/
namespace PDD.SQL

/-! ## Tables -/

theorem rowsOf_setRows_other (db : DB) {t t' : String} (rs : List Row) (h : t' ≠ t) :
    rowsOf (setRows db t rs) t' = rowsOf db t' := by
  induction db with
  | nil => rfl
  | cons e db ih =>
    obtain ⟨n, x⟩ := e
    simp only [setRows, rowsOf]
    by_cases hn : n = t' <;> simp_all

theorem rowsOf_setRows_self (db : DB) (t : String) (rs : List Row) :
    rowsOf (setRows db t rs) t = rs ∨ (rowsOf (setRows db t rs) t = [] ∧ rowsOf db t = []) := by
  induction db with
  | nil => right; simp [setRows, rowsOf]
  | cons e db ih =>
    obtain ⟨n, x⟩ := e
    simp only [setRows, rowsOf]
    by_cases hn : n = t <;> simp_all

/-- `db'` has no row that `db` did not have, table by table (in order). -/
def Shrinks (db' db : DB) : Prop := ∀ t, (rowsOf db' t).Sublist (rowsOf db t)

theorem Shrinks.refl (db : DB) : Shrinks db db := fun _ => List.Sublist.refl _
theorem Shrinks.trans {a b c : DB} (h1 : Shrinks a b) (h2 : Shrinks b c) : Shrinks a c :=
  fun t => (h1 t).trans (h2 t)

theorem shrinks_setRows_filter (db : DB) (t : String) (p : Row → Bool) :
    Shrinks (setRows db t ((rowsOf db t).filter p)) db := by
  intro t'
  by_cases h : t' = t
  · subst h
    rcases rowsOf_setRows_self db t' ((rowsOf db t').filter p) with h1 | ⟨h1, _⟩ <;> rw [h1]
    · exact List.filter_sublist
    · exact List.nil_sublist _
  · rw [rowsOf_setRows_other db _ h]

/-- A fold whose every step only shrinks the database only shrinks it. -/
theorem shrinks_foldl {α : Type} (xs : List α) (f : DB → α → DB) (hf : ∀ db x, Shrinks (f db x) db) :
    ∀ db, Shrinks (xs.foldl f db) db := by
  induction xs with
  | nil => intro db; exact Shrinks.refl db
  | cons x xs ih => intro db; exact (ih (f db x)).trans (hf db x)

/-- Cascading deletes only remove rows, from every table. -/
theorem cascade_shrinks (sch : List TableSchema) : ∀ fuel db t gone, Shrinks (cascade sch fuel db t gone) db := by
  intro fuel
  induction fuel with
  | zero => intro db _ _; exact Shrinks.refl db
  | succ n ih =>
    intro db t gone
    simp only [cascade]
    refine (shrinks_foldl _ _ (fun db c => ?_) _).trans (shrinks_setRows_filter db t _)
    refine shrinks_foldl _ _ (fun db fk => ?_) db
    split
    · split
      · exact Shrinks.refl _
      · exact ih _ _ _
    · exact Shrinks.refl _

/-! ## UPDATE and DELETE -/

/-- A successful `m >>= k` in `Except`: `m` succeeded, and `k` on its value. -/
theorem except_ok_bind {ε α β : Type} {m : Except ε α} {k : α → Except ε β} {v : β}
    (h : (m >>= k) = .ok v) : ∃ a, m = .ok a ∧ k a = .ok v := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem exec_update_eq {sch : List TableSchema} {db db' : DB} {ps : Params} {t : String}
    {sets : List (String × Ex)} {w : Option Ex} (h : exec sch db ps (.update t sets w) = .ok db') :
    db' = setRows db t (updatedRows sch db ps t sets w) := by
  simp only [exec] at h
  obtain ⟨_, _, h2⟩ := except_ok_bind h
  try dsimp only at h2
  split at h2
  · obtain ⟨_, h3, _⟩ := except_ok_bind h2; cases h3
  · simpa [pure, Except.pure] using h2.symm

theorem exec_delete_shrinks {sch : List TableSchema} {db db' : DB} {ps : Params} {t : String}
    {w : Option Ex} (h : exec sch db ps (.delete t w) = .ok db') : Shrinks db' db := by
  simp only [exec, pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact cascade_shrinks _ _ _ _ _

/-! ## SELECT over one table (no join, grouping, DISTINCT or LIMIT; any ORDER BY) -/

theorem mem_runSelect_single {sch : List TableSchema} {db : DB} {ps : Params} {q : Select} {f : FromItem}
    (hf : q.from_ = [f]) (hg : q.groupBy = []) (ha : q.aggregated = false) (hd : q.distinct = false)
    (hl : q.limit = none) {r : Row} (hr : r ∈ runSelect sch db ps q) :
    ∃ row ∈ rowsOf db f.table,
      (q.where_.map (holds ps (bind (schemaOf sch f.table) f.alias row))).getD true = true ∧
      r = q.cols.map (eval ps [bind (schemaOf sch f.table) f.alias row] (bind (schemaOf sch f.table) f.alias row)) := by
  simp only [runSelect, hf, hg, ha, hd, hl, joinRows, List.foldl_nil, List.isEmpty_nil, Bool.not_true,
    Bool.false_eq_true, ite_false] at hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  -- ORDER BY only permutes the rows
  have hx' : x ∈ (List.map (fun g => (List.map (eval ps g (g.headD [])) q.cols,
      List.map (fun y => (eval ps g (g.headD []) y.fst, y.snd)) q.orderBy))
      (List.map (fun y => [y]) (List.filter (fun r => (Option.map (holds ps r) q.where_).getD true)
        (List.map (bind (schemaOf sch f.table) f.alias) (rowsOf db f.table))))) := by
    split at hx
    · exact hx
    · exact (List.mergeSort_perm _ _).mem_iff.mp hx
  obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hx'
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
  obtain ⟨hj1, hw⟩ := List.mem_filter.mp hj
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hj1
  exact ⟨row, hrow, hw, by simp⟩

end PDD.SQL

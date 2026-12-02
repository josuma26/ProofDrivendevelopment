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

/-! ## INSERT and upserts -/

/-- No clash on any key: the proposed row is appended. -/
theorem exec_insert_new {sch : List TableSchema} {db db' : DB} {ps : Params} {t : String}
    {cols : List String} {vals : List Ex} {c : OnConflict}
    (hc : clashes (schemaOf sch t) (rowsOf db t) (proposedRow sch db ps t cols vals) = [])
    (h : exec sch db ps (.insert t cols vals c) = .ok db') :
    db' = setRows db t (rowsOf db t ++ [proposedRow sch db ps t cols vals]) := by
  simp only [exec] at h
  obtain ⟨_, _, h2⟩ := except_ok_bind h
  rw [hc] at h2
  obtain ⟨_, _, h3⟩ := except_ok_bind h2
  simpa [pure, Except.pure] using h3.symm

/-- A clash with ON CONFLICT DO NOTHING: nothing changes. -/
theorem exec_insert_nothing {sch : List TableSchema} {db db' : DB} {ps : Params} {t : String}
    {cols : List String} {vals : List Ex} {target : List String} {old : Row} {rest : List Row}
    (hc : clashes (schemaOf sch t) (rowsOf db t) (proposedRow sch db ps t cols vals) = old :: rest)
    (h : exec sch db ps (.insert t cols vals (.nothing target)) = .ok db') : db' = db := by
  simp only [exec] at h
  obtain ⟨_, _, h2⟩ := except_ok_bind h
  rw [hc] at h2
  simpa [pure, Except.pure] using h2.symm

/-- A clash with ON CONFLICT DO UPDATE: the first clashing row is replaced by the updated one when
the WHERE holds; otherwise nothing changes. -/
theorem exec_insert_update {sch : List TableSchema} {db db' : DB} {ps : Params} {t : String}
    {cols : List String} {vals : List Ex} {target : List String} {sets : List (String × Ex)}
    {w : Option Ex} {old : Row} {rest : List Row}
    (hc : clashes (schemaOf sch t) (rowsOf db t) (proposedRow sch db ps t cols vals) = old :: rest)
    (h : exec sch db ps (.insert t cols vals (.update target sets w)) = .ok db') :
    ((w.map (holds ps (upsertEnv sch t old (proposedRow sch db ps t cols vals)))).getD true = true →
      db' = setRows db t ((rowsOf db t).map fun x =>
        if x == old then upsertRow sch ps t old (proposedRow sch db ps t cols vals) sets else x)) ∧
    ((w.map (holds ps (upsertEnv sch t old (proposedRow sch db ps t cols vals)))).getD true = false →
      db' = db) := by
  simp only [exec] at h
  obtain ⟨_, _, h2⟩ := except_ok_bind h
  rw [hc] at h2
  simp only at h2
  constructor
  · intro hw
    rw [if_pos hw] at h2
    split at h2
    · cases h2
    · obtain ⟨_, _, h3⟩ := except_ok_bind h2
      simpa [pure, Except.pure] using h3.symm
  · intro hw
    rw [if_neg (by simp [hw])] at h2
    simpa [pure, Except.pure] using h2.symm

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

/-! ## Joins (two tables) -/

/-- A row of an inner join: a pair of rows meeting the ON and WHERE conditions. -/
theorem mem_runSelect_join {sch : List TableSchema} {db : DB} {ps : Params} {q : Select} {f g : FromItem}
    (hf : q.from_ = [f, g]) (hleft : g.left = false) (hg : q.groupBy = []) (ha : q.aggregated = false)
    (hd : q.distinct = false) (hl : q.limit = none) {r : Row} (hr : r ∈ runSelect sch db ps q) :
    ∃ r1 ∈ rowsOf db f.table, ∃ r2 ∈ rowsOf db g.table,
      let j := bind (schemaOf sch f.table) f.alias r1 ++ bind (schemaOf sch g.table) g.alias r2
      (g.on.map (holds ps j)).getD true = true ∧ (q.where_.map (holds ps j)).getD true = true ∧
      r = q.cols.map (eval ps [j] j) := by
  simp only [runSelect, hf, hg, ha, hd, hl, joinRows, List.foldl_cons, List.foldl_nil, List.isEmpty_nil,
    Bool.not_true, Bool.false_eq_true, ite_false, hleft, Bool.and_false] at hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  have hx' : x ∈ (List.map (fun g => (List.map (eval ps g (g.headD [])) q.cols,
      List.map (fun y => (eval ps g (g.headD []) y.fst, y.snd)) q.orderBy))
      (List.map (fun y => [y]) (List.filter (fun r => (Option.map (holds ps r) q.where_).getD true)
        (List.flatMap (fun a => List.filterMap (fun b => if (Option.map (holds ps (a ++ b)) g.on).getD true = true
            then some (a ++ b) else none) (List.map (bind (schemaOf sch g.table) g.alias) (rowsOf db g.table)))
          (List.map (bind (schemaOf sch f.table) f.alias) (rowsOf db f.table)))))) := by
    split at hx
    · exact hx
    · exact (List.mergeSort_perm _ _).mem_iff.mp hx
  obtain ⟨gr, hgr, rfl⟩ := List.mem_map.mp hx'
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hgr
  obtain ⟨hj1, hw⟩ := List.mem_filter.mp hj
  obtain ⟨a, ha', hja⟩ := List.mem_flatMap.mp hj1
  obtain ⟨r1, hr1, rfl⟩ := List.mem_map.mp ha'
  obtain ⟨b, hb, hbj⟩ := List.mem_filterMap.mp hja
  obtain ⟨r2, hr2, rfl⟩ := List.mem_map.mp hb
  split at hbj
  · next hon =>
    cases hbj
    exact ⟨r1, hr1, r2, hr2, hon, hw, by simp⟩
  · cases hbj

/-! ## Aggregates over one table -/

/-- An aggregate query over one table (no GROUP BY) returns exactly one row, computed over all the
rows that meet WHERE. -/
theorem runSelect_aggregated {sch : List TableSchema} {db : DB} {ps : Params} {q : Select} {f : FromItem}
    (hf : q.from_ = [f]) (hg : q.groupBy = []) (ha : q.aggregated = true) (hd : q.distinct = false)
    (hl : q.limit = none) :
    let G := (List.map (bind (schemaOf sch f.table) f.alias) (rowsOf db f.table)).filter
      fun r => (q.where_.map (holds ps r)).getD true
    runSelect sch db ps q = [q.cols.map (eval ps G (G.headD []))] := by
  simp only [runSelect, hf, hg, ha, hd, hl, joinRows, List.foldl_nil, List.isEmpty_nil, Bool.not_true,
    Bool.false_eq_true, ite_false, ite_true, List.map_cons, List.map_nil]
  split <;> simp [List.mergeSort]

@[simp] theorem eval_count_star (ps : Params) (G : List JRow) (r : JRow) :
    eval ps G r (.agg .count none) = .int G.length := by
  simp [eval, aggregate]

end PDD.SQL

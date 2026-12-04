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

/-- A successful DELETE is its cascade. -/
theorem exec_delete_eq {sch : List TableSchema} {db db' : DB} {ps : Params} {t : String} {w : Option Ex}
    (h : exec sch db ps (.delete t w) = .ok db') :
    db' = cascade sch (sch.length + 1) db t
      ((rowsOf db t).filter fun r => (w.map (holds ps (bind (schemaOf sch t) t r))).getD true) := by
  simp only [exec] at h
  split at h
  · cases h
  · simpa [pure, Except.pure] using h.symm

theorem exec_delete_shrinks {sch : List TableSchema} {db db' : DB} {ps : Params} {t : String}
    {w : Option Ex} (h : exec sch db ps (.delete t w) = .ok db') : Shrinks db' db := by
  rw [exec_delete_eq h]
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

/-- An upsert without a WHERE on its DO UPDATE: either nothing clashed and the proposed row was
appended, or the first clashing row was replaced by the updated one. -/
theorem exec_upsert_cases {sch : List TableSchema} {db db' : DB} {ps : Params} {t : String}
    {cols : List String} {vals : List Ex} {target : List String} {sets : List (String × Ex)}
    (h : exec sch db ps (.insert t cols vals (.update target sets none)) = .ok db') :
    (clashes (schemaOf sch t) (rowsOf db t) (proposedRow sch db ps t cols vals) = [] ∧
      db' = setRows db t (rowsOf db t ++ [proposedRow sch db ps t cols vals])) ∨
    (∃ old ∈ clashes (schemaOf sch t) (rowsOf db t) (proposedRow sch db ps t cols vals),
      db' = setRows db t ((rowsOf db t).map fun x =>
        if x == old then upsertRow sch ps t old (proposedRow sch db ps t cols vals) sets else x)) := by
  cases hc : clashes (schemaOf sch t) (rowsOf db t) (proposedRow sch db ps t cols vals) with
  | nil => exact Or.inl ⟨rfl, exec_insert_new hc h⟩
  | cons old rest =>
    exact Or.inr ⟨old, by simp, (exec_insert_update hc h).1 (by simp)⟩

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

/-! ## Columns: reading a column through the evaluator is `getCol` (any table) -/

theorem find_zip_getD (n : String) (names : List String) (r : Row) :
    (((names.zip r).find? (fun p => p.1 == n)).map (·.2)).getD .null =
      if n ∈ names then r.getD (names.idxOf n) .null else .null := by
  induction names generalizing r with
  | nil => simp
  | cons c cs ih =>
    cases r with
    | nil => simp
    | cons v vs =>
      by_cases h : c = n
      · subst h; simp
      · have h' : (c == n) = false := by simpa using h
        simp only [List.zip_cons_cons, List.find?_cons, h', ih, List.mem_cons]
        by_cases hm : n ∈ cs
        · rw [if_pos hm, if_pos (Or.inr hm), List.idxOf_cons]; simp [h]
        · rw [if_neg hm, if_neg (by rintro (h2 | h2) <;> [exact h h2.symm; exact hm h2])]

/-- A row of table `s` under alias `a`, then anything else: column `n` of alias `a` is the row's
column `n` (when the row reaches that column). -/
theorem lookup_bind_append (s : TableSchema) (a n : String) (r : Row) (rest : JRow)
    (hn : n ∈ s.cols.map (·.name)) (hidx : (s.cols.map (·.name)).idxOf n < r.length) :
    lookup (a, n) (bind s a r ++ rest) = getCol s r n := by
  have hfound : ∃ v, ((s.cols.map (·.name)).zip r).find? (fun p => p.1 == n) = some (n, v) := by
    have := find_zip_getD n (s.cols.map (·.name)) r
    rw [if_pos hn] at this
    cases hf : ((s.cols.map (·.name)).zip r).find? (fun p => p.1 == n) with
    | none =>
      exfalso
      rw [List.find?_eq_none] at hf
      have hm : ((s.cols.map (·.name))[(s.cols.map (·.name)).idxOf n]'(List.idxOf_lt_length_of_mem hn),
          r[(s.cols.map (·.name)).idxOf n]'hidx) ∈ (s.cols.map (·.name)).zip r :=
        List.mem_iff_getElem.mpr ⟨(s.cols.map (·.name)).idxOf n,
          by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨List.idxOf_lt_length_of_mem hn, hidx⟩, by simp⟩
      exact hf _ hm (by simp [List.getElem_idxOf])
    | some p =>
      obtain ⟨c, v⟩ := p
      have := List.find?_some hf
      simp only [beq_iff_eq] at this
      subst this; exact ⟨v, rfl⟩
  obtain ⟨v, hv⟩ := hfound
  have key := find_zip_getD n (s.cols.map (·.name)) r
  rw [hv, if_pos hn] at key
  simp only [Option.map_some, Option.getD_some] at key
  unfold lookup bind getCol colIdx
  rw [List.find?_append, List.find?_map]
  have hv' : ((s.cols.map (·.name)).zip r).find? ((fun x => x.1 == (a, n)) ∘ fun x => ((a, x.1), x.2)) = some (n, v) := by
    rw [show ((fun x : (String × String) × Value => x.1 == (a, n)) ∘ fun x : String × Value => ((a, x.1), x.2)) =
      (fun p : String × Value => p.1 == n) from by funext p; simp]
    exact hv
  rw [hv']
  simp [key]

/-! ## Output rows of a plain SELECT (no GROUP BY, aggregate, DISTINCT or LIMIT), any joins -/

theorem mem_runSelect_rows {sch : List TableSchema} {db : DB} {ps : Params} {q : Select}
    (hg : q.groupBy = []) (ha : q.aggregated = false) (hd : q.distinct = false) (hl : q.limit = none)
    {r : Row} (hr : r ∈ runSelect sch db ps q) : ∃ j : JRow, r = q.cols.map (eval ps [j] j) := by
  simp only [runSelect, hg, ha, hd, hl, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false] at hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  have hx' : x ∈ (List.map (fun g => (List.map (eval ps g (g.headD [])) q.cols,
      List.map (fun y => (eval ps g (g.headD []) y.fst, y.snd)) q.orderBy))
      (List.map (fun y => [y]) (List.filter (fun r => (Option.map (holds ps r) q.where_).getD true)
        (joinRows sch db ps q.from_)))) := by
    split at hx
    · exact hx
    · exact (List.mergeSort_perm _ _).mem_iff.mp hx
  obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hx'
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg'
  exact ⟨j, by simp⟩

/-! ## Table names: writes keep every table; a present table reads back what was written -/

theorem setRows_names (db : DB) (t : String) (rs : List Row) : (setRows db t rs).map Prod.fst = db.map Prod.fst := by
  induction db with
  | nil => rfl
  | cons e db ih => obtain ⟨n, x⟩ := e; simp [setRows, ih]

theorem rowsOf_setRows_mem (db : DB) (t : String) (rs : List Row) (h : t ∈ db.map Prod.fst) :
    rowsOf (setRows db t rs) t = rs := by
  induction db with
  | nil => simp at h
  | cons e db ih =>
    obtain ⟨n, x⟩ := e
    by_cases hn : n = t
    · subst hn; simp [setRows, rowsOf]
    · simp only [List.map_cons, List.mem_cons] at h
      simp only [setRows, rowsOf, hn, if_false]
      exact ih (h.resolve_left (Ne.symm hn))

theorem names_foldl {α : Type} (f : DB → α → DB) (hf : ∀ db a, (f db a).map Prod.fst = db.map Prod.fst)
    (xs : List α) (db : DB) : (xs.foldl f db).map Prod.fst = db.map Prod.fst := by
  induction xs generalizing db with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl]; rw [ih, hf]

theorem cascade_names (sch : List TableSchema) : ∀ fuel db t gone,
    (cascade sch fuel db t gone).map Prod.fst = db.map Prod.fst := by
  intro fuel
  induction fuel with
  | zero => intro db _ _; rfl
  | succ n ih =>
    intro db t gone
    simp only [cascade]
    rw [names_foldl _ (fun db c => ?_) _ _, setRows_names]
    refine names_foldl _ (fun db fk => ?_) _ _
    split
    · split
      · rfl
      · exact ih _ _ _
    · rfl



/-- A row that clashes with `r` is a row of the table with the same key values as `r` on the
primary key or a UNIQUE column set. -/
theorem mem_clashes {s : TableSchema} {rs : List Row} {r old : Row} (h : old ∈ clashes s rs r) :
    old ∈ rs ∧ ∃ cols ∈ s.key :: s.uniques, keyOf s cols old = keyOf s cols r := by
  simp only [clashes, List.mem_flatMap, List.mem_filter] at h
  obtain ⟨cols, ⟨hc, _⟩, hin⟩ := h
  split at hin
  · cases hin
  · simp only [List.mem_filter, beq_iff_eq] at hin
    exact ⟨hin.1, cols, hc, hin.2⟩

/-! ## Which tables a cascade can change -/

/-- The tables a delete from `t` can change, following ON DELETE CASCADE foreign keys (`fuel` deep). -/
def touched (sch : List TableSchema) : Nat → String → List String
  | 0, _ => []
  | fuel + 1, t => t :: sch.flatMap fun c =>
      (c.fks.filter fun fk => fk.refTable == t && fk.cascade).flatMap fun _ => touched sch fuel c.name

theorem foldl_preserve {α β : Type} (P : β → Prop) (f : β → α → β) (xs : List α)
    (h : ∀ b x, x ∈ xs → P b → P (f b x)) : ∀ b, P b → P (xs.foldl f b) := by
  induction xs with
  | nil => intro b hb; exact hb
  | cons x xs ih =>
    intro b hb
    exact ih (fun b y hy => h b y (List.mem_cons_of_mem _ hy)) _ (h b x List.mem_cons_self hb)

/-- A cascade leaves every table it can't reach as it was. -/
theorem rowsOf_cascade_untouched (sch : List TableSchema) :
    ∀ fuel db t gone x, x ∉ touched sch fuel t → rowsOf (cascade sch fuel db t gone) x = rowsOf db x := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ n ih =>
    intro db t gone x hx
    simp only [touched, List.mem_cons, not_or, List.mem_flatMap, not_exists, not_and, List.mem_filter,
      Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨hxt, hrest⟩ := hx
    simp only [cascade]
    apply foldl_preserve (fun d => rowsOf d x = rowsOf db x)
    · intro d c hc hd
      apply foldl_preserve (fun d => rowsOf d x = rowsOf db x)
      · intro e fk hfk he
        split
        · split
          · exact he
          · rename_i hcond _
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            rw [ih _ _ _ x (hrest c hc fk ⟨hfk, hcond.1, hcond.2⟩)]
            exact he
        · exact he
      · exact hd
    · exact rowsOf_setRows_other _ _ hxt

/-- A cascade from `t` that can't come back to `t` leaves exactly the rows not deleted. -/
theorem rowsOf_cascade_self (sch : List TableSchema) (fuel : Nat) (db : DB) (t : String) (gone : List Row)
    (hmem : t ∈ db.map Prod.fst)
    (hacyclic : ∀ c ∈ sch, ∀ fk ∈ c.fks, fk.refTable = t → fk.cascade = true → t ∉ touched sch fuel c.name) :
    rowsOf (cascade sch (fuel + 1) db t gone) t = (rowsOf db t).filter (fun r => !gone.contains r) := by
  simp only [cascade]
  set d0 := setRows db t ((rowsOf db t).filter (fun r => !gone.contains r))
  have h0 : rowsOf d0 t = (rowsOf db t).filter (fun r => !gone.contains r) := rowsOf_setRows_mem _ _ _ hmem
  rw [← h0]
  apply foldl_preserve (fun d => rowsOf d t = rowsOf d0 t) _ _ _ _ rfl
  intro d c hc hd
  apply foldl_preserve (fun d => rowsOf d t = rowsOf d0 t) _ _ _ _ hd
  intro e fk hfk he
  split
  · split
    · exact he
    · rename_i hcond _
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rw [rowsOf_cascade_untouched sch fuel _ _ _ t (hacyclic c hc fk hfk hcond.1 hcond.2)]
      exact he
  · exact he

end PDD.SQL

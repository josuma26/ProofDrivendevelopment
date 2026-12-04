import PDD.SQLLemmas
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Common
/-!
# PDD.Tenancy — many users in one database, kept apart (pdd-sql)

A *tenant* schema gives every table an owner column (`uc`, e.g. `user_id`). A query is *scoped*
when a mechanical check on its syntax passes (`scopedSelect`, `scopedStmt`, `tenantSchema`): every
table it reads is filtered on `uc = :user`, every row it writes carries `:user`, and every key and
foreign key includes the owner column. The theorems here say what that buys, for every database:

* `select_isolated`: a scoped SELECT returns the same rows as on the user's own data alone
  (other users' rows could be deleted without changing the answer);
* `exec_others`: a scoped write never changes another user's rows;
* `exec_isolated`: the outcome of a scoped INSERT/upsert or DELETE for the user (an error, or the
  user's rows afterwards) is the same as on the user's own data alone, so it reveals nothing about
  other users' rows, including whether one of their ids exists.

pdd-sql runs the checks on every query of a tenant schema (`tenant` in binding.json), so a query
that forgets the owner filter is rejected before it can run.
-/
namespace PDD.SQL.Tenancy
open PDD.SQL

/-! ## Owners, restriction, syntactic checks -/

/-- The value of query parameter `n` (what `:n` evaluates to). -/
def paramOf (ps : Params) (n : String) : Value := ((ps.find? (·.1 == n)).map (·.2)).getD .null

/-- Row `r` of table `t` belongs to `u`. -/
def owned (sch : List TableSchema) (uc : String) (u : Value) (t : String) (r : Row) : Bool :=
  getCol (schemaOf sch t) r uc == u

/-- The user's own data: every table keeps only the rows `u` owns. -/
def restrict (sch : List TableSchema) (uc : String) (u : Value) (db : DB) : DB :=
  db.map fun e => (e.1, e.2.filter (owned sch uc u e.1))

/-- Everybody else's data. -/
def others (sch : List TableSchema) (uc : String) (u : Value) (db : DB) : DB :=
  db.map fun e => (e.1, e.2.filter fun r => !owned sch uc u e.1 r)

/-- The conjuncts of a condition (`a AND b AND …`). -/
def conjuncts : Ex → List Ex
  | .bin .and a b => conjuncts a ++ conjuncts b
  | e => [e]

/-- `a.uc = :user`. -/
def isScope (uc a : String) : Ex → Bool
  | .bin .eq (.col a' c) (.param n) => a' == a && c == uc && n == "user"
  | _ => false

/-- A condition that requires `a.uc = :user`. -/
def requiresOwner (uc a : String) (w : Option Ex) : Bool :=
  match w with
  | some e => (conjuncts e).any (isScope uc a)
  | none => false

/-- Table `t` has the owner column. -/
def hasOwner (sch : List TableSchema) (uc t : String) : Bool := (schemaOf sch t).cols.any (·.name == uc)

theorem hasOwner_mem {sch : List TableSchema} {uc t : String} (h : hasOwner sch uc t = true) :
    uc ∈ (schemaOf sch t).cols.map (·.name) := by
  simp only [hasOwner, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨c, hc, rfl⟩ := h; exact List.mem_map.mpr ⟨c, hc, rfl⟩

/-- A SELECT is scoped: the aliases are distinct, every table has the owner column, WHERE requires
the first table's owner, and every joined table's ON requires its owner (in ON, so a LEFT JOIN
never pads another user's row). -/
def scopedSelect (sch : List TableSchema) (uc : String) (q : Select) : Bool :=
  match q.from_ with
  | [] => false
  | f :: fs => decide ((q.from_.map (·.alias)).Nodup) && hasOwner sch uc f.table &&
      requiresOwner uc f.alias q.where_ && fs.all fun g => hasOwner sch uc g.table && requiresOwner uc g.alias g.on

/-! ## Lookups in joined rows -/

theorem lookup_bind (s : TableSchema) (a c : String) (r : Row) (hc : c ∈ s.cols.map (·.name)) :
    lookup (a, c) (bind s a r) = getCol s r c := by
  unfold lookup bind getCol colIdx
  generalize s.cols.map (·.name) = ns at hc
  induction ns generalizing r with
  | nil => simp at hc
  | cons n ns ih =>
    cases r with
    | nil => simp [List.find?]
    | cons v r =>
      by_cases h : n = c
      · subst h; simp
      · have hc' : c ∈ ns := by simp at hc; exact hc.resolve_left (Ne.symm h)
        simp only [List.zip_cons_cons, List.map_cons, List.find?_cons]
        have : ((a, n) == (a, c)) = false := by simp [h]
        rw [this]; simp only [ih r hc', List.idxOf_cons, beq_iff_eq, h, ite_false]
        simp [List.getD_cons_succ]

theorem lookup_append_left (k : String × String) (x y : JRow) (hy : k ∉ y.map (·.1)) :
    lookup k (x ++ y) = lookup k x := by
  unfold lookup
  rw [List.find?_append]
  cases hx : x.find? (·.1 == k) with
  | some e => simp
  | none =>
    have : y.find? (·.1 == k) = none := by
      rw [List.find?_eq_none]; intro e he hek
      exact hy (List.mem_map.mpr ⟨e, he, by simpa using hek⟩)
    simp [this]

theorem lookup_append_right (k : String × String) (x y : JRow) (hx : k ∉ x.map (·.1)) :
    lookup k (x ++ y) = lookup k y := by
  unfold lookup
  have : x.find? (·.1 == k) = none := by
    rw [List.find?_eq_none]; intro e he hek
    exact hx (List.mem_map.mpr ⟨e, he, by simpa using hek⟩)
  rw [List.find?_append, this]
  rfl

theorem keys_bind (s : TableSchema) (a : String) (r : Row) : ∀ k ∈ (bind s a r).map (·.1), k.1 = a := by
  intro k hk
  simp only [bind, List.map_map, List.mem_map, Function.comp_def] at hk
  obtain ⟨_, _, rfl⟩ := hk; rfl

/-! ## Conditions -/

theorem bytesCmp_eq : ∀ {a b : List UInt8}, bytesCmp a b = .eq → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [bytesCmp] at h
  | _ :: _, [], h => by simp [bytesCmp] at h
  | x :: xs, y :: ys, h => by
    simp only [bytesCmp] at h
    split at h
    · rename_i hc
      rw [UInt8.toNat_inj.mp (compare_eq_iff_eq.mp hc), bytesCmp_eq h]
    · exact absurd h (by assumption)

theorem Value.cmp_eq {a b : Value} (h : a.cmp b = .eq) : a = b := by
  cases a <;> cases b <;> simp_all [Value.cmp]
  exact bytesCmp_eq h

theorem and3_true {x y : Value} (h : (and3 x y).truth = some true) :
    x.truth = some true ∧ y.truth = some true := by
  unfold and3 at h
  cases hx : x.truth with
  | none => cases hy : y.truth with
    | none => simp_all [Value.ofBool, Value.truth]
    | some b => cases b <;> simp_all [Value.ofBool, Value.truth]
  | some a => cases a <;> cases hy : y.truth with
    | none => simp_all [Value.ofBool, Value.truth]
    | some b => cases b <;> simp_all [Value.ofBool, Value.truth]

theorem holds_conjunct (ps : Params) (r : JRow) (w c : Ex) (hw : holds ps r w = true)
    (hc : c ∈ conjuncts w) : holds ps r c = true := by
  match w, hc with
  | .bin .and a b, hc =>
    simp only [conjuncts, List.mem_append] at hc
    simp only [holds, beq_iff_eq] at hw
    rw [eval] at hw
    have := and3_true hw
    rcases hc with hc | hc
    · exact holds_conjunct ps r a c (by simp [holds, this.1]) hc
    · exact holds_conjunct ps r b c (by simp [holds, this.2]) hc
  | .col _ _, hc | .excluded _, hc | .param _, hc | .lit _, hc | .not _, hc | .isNull _ _, hc
  | .coalesce _, hc | .caseWhen _ _, hc | .inList _ _ _, hc | .agg _ _, hc =>
    simp only [conjuncts, List.mem_singleton] at hc; subst hc; exact hw
  | .bin .eq _ _, hc | .bin .ne _ _, hc | .bin .lt _ _, hc | .bin .le _ _, hc | .bin .gt _ _, hc
  | .bin .ge _ _, hc | .bin .add _ _, hc | .bin .sub _ _, hc | .bin .mul _ _, hc | .bin .or _ _, hc =>
    simp only [conjuncts, List.mem_singleton] at hc; subst hc; exact hw

theorem holds_scope (ps : Params) (r : JRow) (uc a : String) (e : Ex) (he : isScope uc a e = true)
    (h : holds ps r e = true) : lookup (a, uc) r = paramOf ps "user" := by
  match e, he with
  | .bin .eq (.col a' c) (.param n), he =>
    simp only [isScope, Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
    simp only [holds, beq_iff_eq] at h
    rw [eval, eval, eval] at h
    unfold cmpOp at h
    split at h
    · simp [Value.truth] at h
    · simp [Value.truth] at h
    · simp only [Value.ofBool, Value.truth] at h
      have hc : (lookup (a', c) r).cmp (paramOf ps "user") = .eq := by unfold paramOf; simpa using h
      exact Value.cmp_eq hc

theorem holds_requires (ps : Params) (r : JRow) (uc a : String) (w : Option Ex)
    (hw : requiresOwner uc a w = true) (h : (w.map (holds ps r)).getD true = true) :
    lookup (a, uc) r = paramOf ps "user" := by
  cases w with
  | none => simp [requiresOwner] at hw
  | some e =>
    simp only [requiresOwner, List.any_eq_true] at hw
    obtain ⟨c, hc, hs⟩ := hw
    exact holds_scope ps r uc a c hs (holds_conjunct ps r e c (by simpa using h) hc)

/-! ## Restriction -/

theorem rowsOf_restrict (sch : List TableSchema) (uc : String) (u : Value) (db : DB) (t : String) :
    rowsOf (restrict sch uc u db) t = (rowsOf db t).filter (owned sch uc u t) := by
  induction db with
  | nil => rfl
  | cons e db ih =>
    obtain ⟨n, rs⟩ := e
    simp only [restrict, List.map_cons] at ih ⊢
    unfold rowsOf
    by_cases h : n = t
    · subst h; simp
    · simp [h, ih]

theorem filterMap_filter_of {α β : Type} (f : α → Option β) (p : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = false → f x = none) : (l.filter p).filterMap f = l.filterMap f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases hp : p x
    · simp [List.filter_cons, hp, ih', h x List.mem_cons_self hp]
    · simp only [List.filter_cons, hp, ite_true]
      rw [List.filterMap_cons, List.filterMap_cons, ih']

theorem flatMap_filter_of {α β : Type} (f : α → List β) (p : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = false → f x = []) : (l.filter p).flatMap f = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases hp : p x
    · simp [List.filter_cons, hp, ih', h x List.mem_cons_self hp]
    · simp [List.filter_cons, hp, ih']

/-! ## Joins -/

/-- One joined table extending one row (what `joinRows` does per row). -/
def extJ (sch : List TableSchema) (db : DB) (ps : Params) (g : FromItem) (a : JRow) : List JRow :=
  let sg := schemaOf sch g.table
  let rs := (rowsOf db g.table).map (bind sg g.alias)
  let gnulls := bind sg g.alias (sg.cols.map fun _ => .null)
  let ms := rs.filterMap fun b => if (g.on.map (holds ps (a ++ b))).getD true then some (a ++ b) else none
  if ms.isEmpty && g.left then [a ++ gnulls] else ms

theorem joinRows_cons (sch : List TableSchema) (db : DB) (ps : Params) (f : FromItem) (fs : List FromItem) :
    joinRows sch db ps (f :: fs) =
      fs.foldl (fun acc g => acc.flatMap (extJ sch db ps g)) ((rowsOf db f.table).map (bind (schemaOf sch f.table) f.alias)) := rfl

/-- The aliases of a joined row's columns. -/
def aliases (r : JRow) : List String := r.map (·.1.1)

theorem extJ_restrict (sch : List TableSchema) (uc : String) (u : Value) (db : DB) (ps : Params)
    (hps : paramOf ps "user" = u) (g : FromItem) (hg : requiresOwner uc g.alias g.on = true)
    (hown : hasOwner sch uc g.table = true) (a : JRow) (ha : g.alias ∉ aliases a) :
    extJ sch db ps g a = extJ sch (restrict sch uc u db) ps g a := by
  unfold extJ
  simp only [rowsOf_restrict]
  have : ((rowsOf db g.table).map (bind (schemaOf sch g.table) g.alias)).filterMap
        (fun b => if (g.on.map (holds ps (a ++ b))).getD true then some (a ++ b) else none) =
      (((rowsOf db g.table).filter (owned sch uc u g.table)).map (bind (schemaOf sch g.table) g.alias)).filterMap
        (fun b => if (g.on.map (holds ps (a ++ b))).getD true then some (a ++ b) else none) := by
    rw [List.filterMap_map, List.filterMap_map, filterMap_filter_of]
    intro r _ hr
    simp only [Function.comp_apply]
    split_ifs with hh
    · exfalso
      have hl := holds_requires ps _ uc g.alias g.on hg hh
      rw [lookup_append_right _ _ _ (by
          intro hk; obtain ⟨k, hk, he⟩ := List.mem_map.mp hk
          exact ha (List.mem_map.mpr ⟨k, hk, by rw [he]⟩)),
        lookup_bind _ _ _ _ (hasOwner_mem hown)] at hl
      simp [owned, hl, hps] at hr
    · rfl
  rw [this]

/-- Every row of a join starting from `[a]` extends `a` with columns of the joined aliases. -/
theorem fold_prefix (sch : List TableSchema) (db : DB) (ps : Params) :
    ∀ (fs : List FromItem) (acc : List JRow), ∀ x ∈ fs.foldl (fun acc g => acc.flatMap (extJ sch db ps g)) acc,
      ∃ a ∈ acc, ∃ y, x = a ++ y ∧ ∀ al ∈ aliases y, al ∈ fs.map (·.alias) := by
  intro fs
  induction fs with
  | nil => intro acc x hx; exact ⟨x, hx, [], by simp, by simp [aliases]⟩
  | cons g fs ih =>
    intro acc x hx
    obtain ⟨b, hb, y, rfl, hy⟩ := ih _ x hx
    obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp hb
    unfold extJ at hb
    simp only at hb
    have : ∃ z, b = a ++ z ∧ ∀ al ∈ aliases z, al = g.alias := by
      split_ifs at hb
      · simp only [List.mem_singleton] at hb
        exact ⟨_, hb, fun al hal => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hal
          exact keys_bind _ _ _ k.1 (List.mem_map.mpr ⟨k, hk, rfl⟩)⟩
      · obtain ⟨c, hc, hcb⟩ := List.mem_filterMap.mp hb
        split_ifs at hcb
        · simp only [Option.some.injEq] at hcb
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc
          exact ⟨_, hcb.symm, fun al hal => by
            obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hal
            exact keys_bind _ _ _ k.1 (List.mem_map.mpr ⟨k, hk, rfl⟩)⟩
    obtain ⟨z, rfl, hz⟩ := this
    refine ⟨a, ha, z ++ y, by simp, fun al hal => ?_⟩
    simp only [aliases, List.map_append, List.mem_append] at hal
    rcases hal with h | h
    · simp [hz al h]
    · simp [hy al h]

theorem fold_flatMap (sch : List TableSchema) (db : DB) (ps : Params) :
    ∀ (fs : List FromItem) (acc : List JRow),
      fs.foldl (fun acc g => acc.flatMap (extJ sch db ps g)) acc =
        acc.flatMap fun a => fs.foldl (fun acc g => acc.flatMap (extJ sch db ps g)) [a] := by
  intro fs
  induction fs with
  | nil => intro acc; simp
  | cons g fs ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih, List.flatMap_assoc]
    congr 1; funext a
    rw [ih]; simp

theorem fold_restrict (sch : List TableSchema) (uc : String) (u : Value) (db : DB) (ps : Params)
    (hps : paramOf ps "user" = u) :
    ∀ (fs : List FromItem) (seen : List String) (acc : List JRow),
      (∀ a ∈ acc, ∀ al ∈ aliases a, al ∈ seen) → (∀ g ∈ fs, g.alias ∉ seen) → (fs.map (·.alias)).Nodup →
      (∀ g ∈ fs, hasOwner sch uc g.table = true ∧ requiresOwner uc g.alias g.on = true) →
      fs.foldl (fun acc g => acc.flatMap (extJ sch db ps g)) acc =
        fs.foldl (fun acc g => acc.flatMap (extJ sch (restrict sch uc u db) ps g)) acc := by
  intro fs
  induction fs with
  | nil => intros; rfl
  | cons g fs ih =>
    intro seen acc hacc hfs hnd hsc
    simp only [List.foldl_cons]
    have hstep : acc.flatMap (extJ sch db ps g) = acc.flatMap (extJ sch (restrict sch uc u db) ps g) := by
      apply List.flatMap_congr; intro a ha
      exact extJ_restrict sch uc u db ps hps g (hsc g List.mem_cons_self).2 (hsc g List.mem_cons_self).1 a
        (fun h => hfs g List.mem_cons_self (hacc a ha _ h))
    rw [hstep]
    apply ih (g.alias :: seen)
    · intro x hx al hal
      obtain ⟨a, ha, y, rfl, hy⟩ := fold_prefix sch (restrict sch uc u db) ps [g] acc x (by simpa using hx)
      simp only [aliases, List.map_append, List.mem_append] at hal
      rcases hal with h | h
      · exact List.mem_cons_of_mem _ (hacc a ha al h)
      · have := hy al h; simp at this; simp [this]
    · intro g' hg'
      simp only [List.mem_cons, not_or]
      refine ⟨fun h => ?_, hfs g' (List.mem_cons_of_mem _ hg')⟩
      have := (List.nodup_cons.mp hnd).1
      exact this (List.mem_map.mpr ⟨g', hg', h⟩)
    · exact (List.nodup_cons.mp hnd).2
    · exact fun g' hg' => hsc g' (List.mem_cons_of_mem _ hg')

/-- **Read isolation.** A scoped SELECT returns exactly what it returns on the user's own data. -/
theorem select_isolated (sch : List TableSchema) (uc : String) (u : Value) (ps : Params)
    (hps : paramOf ps "user" = u) (q : Select) (hq : scopedSelect sch uc q = true) (db : DB) :
    runSelect sch db ps q = runSelect sch (restrict sch uc u db) ps q := by
  unfold scopedSelect at hq
  split at hq
  · simp at hq
  rename_i f fs hfrom
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hq
  obtain ⟨⟨⟨hnd, hown⟩, hw⟩, hon⟩ := hq
  rw [hfrom] at hnd
  have hnd' := List.nodup_cons.mp hnd
  have key : (joinRows sch db ps q.from_).filter (fun r => (q.where_.map (holds ps r)).getD true) =
      (joinRows sch (restrict sch uc u db) ps q.from_).filter (fun r => (q.where_.map (holds ps r)).getD true) := by
    rw [hfrom, joinRows_cons, joinRows_cons, fold_flatMap, fold_flatMap, rowsOf_restrict]
    -- the later tables give the same rows on both databases
    have hrest : ∀ a ∈ (rowsOf db f.table).map (bind (schemaOf sch f.table) f.alias),
        fs.foldl (fun acc g => acc.flatMap (extJ sch db ps g)) [a] =
          fs.foldl (fun acc g => acc.flatMap (extJ sch (restrict sch uc u db) ps g)) [a] := by
      intro a ha
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
      apply fold_restrict sch uc u db ps hps fs [f.alias] _ _ _ hnd'.2 hon
      · intro a' ha' al hal
        simp only [List.mem_singleton] at ha'; subst ha'
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hal
        simp [keys_bind _ _ _ k.1 (List.mem_map.mpr ⟨k, hk, rfl⟩)]
      · intro g hg h
        simp only [List.mem_singleton] at h
        exact hnd'.1 (List.mem_map.mpr ⟨g, hg, h⟩)
    rw [List.flatMap_congr hrest, List.filter_flatMap, List.filter_flatMap, List.flatMap_map, List.flatMap_map]
    -- rows of the first table that another user owns fail WHERE
    symm
    apply flatMap_filter_of
    intro r _ hr
    rw [List.filter_eq_nil_iff]
    intro x hx hW
    obtain ⟨a, ha, y, rfl, hy⟩ := fold_prefix sch (restrict sch uc u db) ps fs _ x hx
    simp only [List.mem_singleton] at ha; subst ha
    have hl := holds_requires ps _ uc f.alias q.where_ hw hW
    rw [lookup_append_left _ _ _ (by
        intro hk; obtain ⟨k, hk, he⟩ := List.mem_map.mp hk
        have := hy k.1.1 (List.mem_map.mpr ⟨k, hk, rfl⟩)
        rw [he] at this; exact hnd'.1 this), lookup_bind _ _ _ _ (hasOwner_mem hown)] at hl
    simp [owned, hl, hps] at hr
  unfold runSelect
  rw [key]


/-! ## Writes: the checks -/

/-- A table of a tenant schema: it has the owner column, no INTEGER PRIMARY KEY counter (a counter
shared by all users would tell one user how many rows the others have), every key and UNIQUE set
includes the owner, and every foreign key starts with owner → owner. -/
def tenantTable (uc : String) (s : TableSchema) : Bool :=
  s.cols.any (·.name == uc) && !s.rowidKey && (s.key :: s.uniques).all (fun ks => ks.isEmpty || ks.contains uc) &&
    s.fks.all fun fk => fk.cols.head? == some uc && fk.refCols.head? == some uc

def tenantSchema (sch : List TableSchema) (uc : String) : Bool :=
  decide ((sch.map (·.name)).Nodup) && sch.all (tenantTable uc)

def isUserParam : Ex → Bool
  | .param n => n == "user"
  | _ => false

/-- A write is scoped: an INSERT gives the owner column `:user` (and its DO UPDATE leaves the owner
alone), an UPDATE leaves the owner alone and requires it, a DELETE requires it. -/
def scopedStmt (sch : List TableSchema) (uc : String) : Stmt → Bool
  | .insert t cols vals c => hasOwner sch uc t &&
      (((cols.zip vals).find? (·.1 == uc)).map (fun p => isUserParam p.2)).getD false &&
      (match c with | .update _ sets _ => !sets.any (·.1 == uc) | _ => true)
  | .update t sets w => hasOwner sch uc t && !sets.any (·.1 == uc) && requiresOwner uc t w
  | .delete t w => hasOwner sch uc t && requiresOwner uc t w

/-- The user's rows of each table, and everybody else's. -/
def mine (sch : List TableSchema) (uc : String) (u : Value) (db : DB) (t : String) : List Row :=
  (rowsOf db t).filter (owned sch uc u t)
def theirs (sch : List TableSchema) (uc : String) (u : Value) (db : DB) (t : String) : List Row :=
  (rowsOf db t).filter fun r => !owned sch uc u t r

/-- Two outcomes look the same to the user: the same error, or the same rows of theirs. -/
def SameFor (sch : List TableSchema) (uc : String) (u : Value) : Except String DB → Except String DB → Prop
  | .ok d1, .ok d2 => (d1.map Prod.fst = d2.map Prod.fst) ∧ ∀ t, mine sch uc u d1 t = mine sch uc u d2 t
  | .error e1, .error e2 => e1 = e2
  | _, _ => False

/-! ## Facts about tables and rows -/

theorem rowsOf_setRows (db : DB) (t t' : String) (rs : List Row) :
    rowsOf (setRows db t rs) t' = if t' = t ∧ t ∈ db.map Prod.fst then rs else rowsOf db t' := by
  by_cases h : t' = t
  · subst h
    by_cases hm : t' ∈ db.map Prod.fst
    · simp [hm, rowsOf_setRows_mem]
    · simp only [hm, and_false, ite_false]
      rcases rowsOf_setRows_self db t' rs with h1 | ⟨h1, h2⟩
      · have : rowsOf db t' = [] := by
          clear h1; induction db with
          | nil => rfl
          | cons e db ih =>
            obtain ⟨n, x⟩ := e; rw [List.map_cons, List.mem_cons, not_or] at hm
            simp [rowsOf, Ne.symm hm.1, ih hm.2]
        rw [this]
        have hs : setRows db t' rs = db := by
          clear h1 this; induction db with
          | nil => rfl
          | cons e db ih =>
            obtain ⟨n, x⟩ := e; rw [List.map_cons, List.mem_cons, not_or] at hm
            simp [setRows, Ne.symm hm.1, ih hm.2]
        rw [hs, this]
      · rw [h1, h2]
  · simp [h, rowsOf_setRows_other _ _ h]

theorem names_restrict (sch : List TableSchema) (uc : String) (u : Value) (db : DB) :
    (restrict sch uc u db).map Prod.fst = db.map Prod.fst := by
  simp [restrict, Function.comp_def]

theorem mine_restrict (sch : List TableSchema) (uc : String) (u : Value) (db : DB) (t : String) :
    mine sch uc u (restrict sch uc u db) t = mine sch uc u db t := by
  simp [mine, rowsOf_restrict, List.filter_filter]

theorem mine_setRows (sch : List TableSchema) (uc : String) (u : Value) (db : DB) (t t' : String) (rs : List Row) :
    mine sch uc u (setRows db t rs) t' =
      if t' = t ∧ t ∈ db.map Prod.fst then rs.filter (owned sch uc u t') else mine sch uc u db t' := by
  unfold mine; rw [rowsOf_setRows]; split_ifs <;> rfl

theorem theirs_setRows (sch : List TableSchema) (uc : String) (u : Value) (db : DB) (t t' : String) (rs : List Row) :
    theirs sch uc u (setRows db t rs) t' =
      if t' = t ∧ t ∈ db.map Prod.fst then rs.filter (fun r => !owned sch uc u t' r) else theirs sch uc u db t' := by
  unfold theirs; rw [rowsOf_setRows]; split_ifs <;> rfl

theorem getCol_map (s : TableSchema) (F : Column → Value) (c : String) (v : Value)
    (hc : c ∈ s.cols.map (·.name)) (hF : ∀ col ∈ s.cols, col.name = c → F col = v) :
    getCol s (s.cols.map F) c = v := by
  unfold getCol colIdx
  generalize s.cols = cs at hc hF
  induction cs with
  | nil => simp at hc
  | cons col cs ih =>
    by_cases h : col.name = c
    · simp [h, hF col List.mem_cons_self h]
    · have hc' : c ∈ cs.map (·.name) := by simp at hc ⊢; rcases hc with hc | hc; exact absurd hc.symm h; exact hc
      simp only [List.map_cons, List.idxOf_cons, beq_iff_eq, h, ite_false, List.getD_cons_succ]
      exact ih hc' (fun col' h' => hF col' (List.mem_cons_of_mem _ h'))

theorem schemaOf_mem (sch : List TableSchema) (hnd : (sch.map (·.name)).Nodup) (c : TableSchema) (hc : c ∈ sch) :
    schemaOf sch c.name = c := by
  unfold schemaOf
  induction sch with
  | nil => simp at hc
  | cons d sch ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hc with rfl | hc
    · simp
    · have : ¬ d.name = c.name := fun e => hnd.1 (e ▸ List.mem_map.mpr ⟨c, hc, rfl⟩)
      simp [List.find?_cons, this, ih hnd.2 hc]

theorem tenant_table (sch : List TableSchema) (uc t : String) (h : tenantSchema sch uc = true) :
    (schemaOf sch t).rowidKey = false ∧
    (∀ ks ∈ (schemaOf sch t).key :: (schemaOf sch t).uniques, ks ≠ [] → uc ∈ ks) ∧
    (∀ fk ∈ (schemaOf sch t).fks, fk.cols.head? = some uc ∧ fk.refCols.head? = some uc) := by
  simp only [tenantSchema, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  unfold schemaOf
  cases hf : sch.find? (·.name == t) with
  | none =>
    refine ⟨rfl, fun ks hks hne => ?_, fun fk hfk => ?_⟩
    · simp only [List.mem_cons] at hks
      rcases hks with rfl | hks
      · exact absurd rfl hne
      · have : (default : TableSchema).uniques = [] := rfl
        simp [this] at hks
    · have : (default : TableSchema).fks = [] := rfl
      simp [this] at hfk
  | some s =>
    have := h.2 s (List.mem_of_find?_eq_some hf)
    simp only [tenantTable, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
      List.isEmpty_iff, List.contains_iff_mem, beq_iff_eq, Option.some.injEq] at this
    obtain ⟨⟨⟨_, hrk⟩, hks⟩, hfk⟩ := this
    refine ⟨hrk, fun ks hks' hne => (hks ks hks').resolve_left hne, fun fk hfk' => ?_⟩
    simpa using hfk fk hfk'

/-- Keys that include the owner: the rows that clash with one of `u`'s rows are `u`'s. -/
theorem clashes_owned (sch : List TableSchema) (uc : String) (u : Value) (t : String)
    (hks : ∀ ks ∈ (schemaOf sch t).key :: (schemaOf sch t).uniques, ks ≠ [] → uc ∈ ks)
    (rs : List Row) (r : Row) (hr : owned sch uc u t r = true) :
    clashes (schemaOf sch t) (rs.filter (owned sch uc u t)) r = clashes (schemaOf sch t) rs r := by
  unfold clashes
  apply List.flatMap_congr
  intro ks hks'
  simp only [List.mem_filter, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hks'
  dsimp only
  split_ifs
  · rfl
  · rw [List.filter_filter]
    congr 1; funext x
    cases hk : (keyOf (schemaOf sch t) ks x == keyOf (schemaOf sch t) ks r)
    · simp
    · have hm := hks ks hks'.1 hks'.2
      have heq : keyOf (schemaOf sch t) ks x = keyOf (schemaOf sch t) ks r := by simpa using hk
      have := List.map_inj_left.mp heq uc hm
      simp only [owned] at hr ⊢
      simp [this, hr]

theorem any_filter_of {α : Type} (l : List α) (p q : α → Bool) (h : ∀ x, q x = true → p x = true) :
    (l.filter p).any q = l.any q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hq : q x = true
    · simp [List.filter_cons, h x hq, hq]
    · cases hp : p x <;> simp [List.filter_cons, hp, hq, ih]

theorem keyOf_head (s : TableSchema) (cols : List String) (uc : String) (r : Row) (h : cols.head? = some uc) :
    (keyOf s cols r).head? = some (getCol s r uc) := by
  cases cols with
  | nil => simp at h
  | cons c cs => simp at h; subst h; simp [keyOf]


theorem forIn_congr_mem {α β : Type} {m : Type → Type} [Monad m] (l : List α) (init : β)
    (f g : α → β → m (ForInStep β)) (h : ∀ x ∈ l, f x = g x) : forIn l init f = forIn l init g := by
  induction l generalizing init with
  | nil => rfl
  | cons x l ih =>
    simp only [List.forIn_cons, h x List.mem_cons_self]
    congr 1; funext st
    cases st with
    | done b => rfl
    | yield b => exact ih b (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Foreign keys that start owner → owner: the parent of one of `u`'s rows is one of `u`'s rows,
so checking it on the user's own data gives the same answer. -/
theorem checkRow_restrict (sch : List TableSchema) (uc : String) (u : Value) (db : DB) (s : TableSchema)
    (hfk : ∀ fk ∈ s.fks, fk.cols.head? = some uc ∧ fk.refCols.head? = some uc) (r : Row)
    (hr : getCol s r uc = u) : checkRow sch (restrict sch uc u db) s r = checkRow sch db s r := by
  unfold checkRow
  congr 1; funext _
  congr 1
  apply forIn_congr_mem
  intro fk hfk'
  funext st
  simp only [rowsOf_restrict]
  rw [any_filter_of]
  intro x hx
  have h1 := keyOf_head (schemaOf sch fk.refTable) fk.refCols uc x (hfk fk hfk').2
  have h2 := keyOf_head s fk.cols uc r (hfk fk hfk').1
  have heq : keyOf (schemaOf sch fk.refTable) fk.refCols x = keyOf s fk.cols r := by simpa using hx
  rw [heq, h2] at h1
  simp only [Option.some.injEq] at h1
  simp [owned, ← h1, hr]

theorem find?_zip_map (cols : List String) (vals : List Ex) (f : Ex → Value) (c : String) :
    (cols.zip (vals.map f)).find? (·.1 == c) = ((cols.zip vals).find? (·.1 == c)).map (fun p => (p.1, f p.2)) := by
  rw [List.zip_map_right, List.find?_map]
  rfl

theorem proposedRow_indep (sch : List TableSchema) (db db' : DB) (ps : Params) (t : String) (cols : List String)
    (vals : List Ex) (hrk : (schemaOf sch t).rowidKey = false) :
    proposedRow sch db ps t cols vals = proposedRow sch db' ps t cols vals := by
  simp [proposedRow, hrk]

theorem proposedRow_owner (sch : List TableSchema) (uc : String) (db : DB) (ps : Params) (t : String)
    (cols : List String) (vals : List Ex) (hrk : (schemaOf sch t).rowidKey = false)
    (hown : hasOwner sch uc t = true)
    (hp : (((cols.zip vals).find? (·.1 == uc)).map (fun p => isUserParam p.2)).getD false = true) :
    getCol (schemaOf sch t) (proposedRow sch db ps t cols vals) uc = paramOf ps "user" := by
  unfold proposedRow
  apply getCol_map _ _ _ _ (hasOwner_mem hown)
  intro col _ hname
  subst hname
  simp only [find?_zip_map]
  cases hf : (cols.zip vals).find? (·.1 == col.name) with
  | none => simp [hf] at hp
  | some p =>
    obtain ⟨n, e⟩ := p
    simp only [hf, Option.map_some, Option.getD_some] at hp
    cases e <;> simp [isUserParam] at hp
    subst hp
    simp only [Option.map_some, hrk, Bool.false_eq_true, and_false, Bool.and_false, ite_false]
    rw [eval]; rfl

theorem upsertRow_owner (sch : List TableSchema) (uc : String) (ps : Params) (t : String) (old r : Row)
    (sets : List (String × Ex)) (hown : hasOwner sch uc t = true) (hs : sets.any (·.1 == uc) = false) :
    getCol (schemaOf sch t) (upsertRow sch ps t old r sets) uc = getCol (schemaOf sch t) old uc := by
  unfold upsertRow
  apply getCol_map _ _ _ _ (hasOwner_mem hown)
  intro col _ hname
  subst hname
  have : sets.find? (·.1 == col.name) = none := by
    rw [List.find?_eq_none]; intro x hx
    simp only [List.any_eq_false] at hs; exact hs x hx
  simp [this]

theorem owned_of_clash (sch : List TableSchema) (uc : String) (u : Value) (t : String)
    (hks : ∀ ks ∈ (schemaOf sch t).key :: (schemaOf sch t).uniques, ks ≠ [] → uc ∈ ks)
    (rs : List Row) (r old : Row) (hr : owned sch uc u t r = true)
    (h : old ∈ clashes (schemaOf sch t) rs r) : owned sch uc u t old = true := by
  rw [← clashes_owned sch uc u t hks rs r hr] at h
  exact (List.mem_filter.mp (mem_clashes h).1).2


theorem filter_owned_map (sch : List TableSchema) (uc : String) (u : Value) (t : String) (rs : List Row)
    (g : Row → Row) (hg : ∀ x, owned sch uc u t (g x) = owned sch uc u t x) :
    (rs.map g).filter (owned sch uc u t) = (rs.filter (owned sch uc u t)).map g := by
  induction rs with
  | nil => rfl
  | cons x rs ih => cases h : owned sch uc u t x <;> simp [List.filter_cons, hg, h, ih]

/-- **No oracle on INSERT / upsert.** A scoped INSERT (with or without ON CONFLICT) has the same
outcome for the user — the same error, or the same rows of theirs afterwards — as on the user's own
data alone: another user's rows (including their ids) change nothing the user can observe. -/
theorem insert_isolated (sch : List TableSchema) (uc : String) (u : Value) (ps : Params)
    (hT : tenantSchema sch uc = true) (hps : paramOf ps "user" = u) (t : String) (cols : List String)
    (vals : List Ex) (c : OnConflict) (hs : scopedStmt sch uc (.insert t cols vals c) = true) (db : DB) :
    SameFor sch uc u (exec sch db ps (.insert t cols vals c)) (exec sch (restrict sch uc u db) ps (.insert t cols vals c)) := by
  obtain ⟨hrk, hks, hfk⟩ := tenant_table sch uc t hT
  simp only [scopedStmt, Bool.and_eq_true] at hs
  obtain ⟨⟨hown, hp⟩, hc⟩ := hs
  have hprop := proposedRow_indep sch (restrict sch uc u db) db ps t cols vals hrk
  have hro : owned sch uc u t (proposedRow sch db ps t cols vals) = true := by
    simp [owned, proposedRow_owner sch uc db ps t cols vals hrk hown hp, hps]
  have hrg : getCol (schemaOf sch t) (proposedRow sch db ps t cols vals) uc = u := by
    simpa [owned] using hro
  have hnames := names_restrict sch uc u db
  simp only [exec, hprop, rowsOf_restrict, clashes_owned sch uc u t hks _ _ hro,
    checkRow_restrict sch uc u db _ hfk _ hrg]
  generalize hcl : clashes (schemaOf sch t) (rowsOf db t) (proposedRow sch db ps t cols vals) = cl
  cases checkLocal (schemaOf sch t) (proposedRow sch db ps t cols vals) with
  | error e => exact rfl
  | ok _ =>
  cases cl with
  | nil =>
    simp only
    cases checkRow sch db (schemaOf sch t) (proposedRow sch db ps t cols vals) with
    | error e => exact rfl
    | ok _ =>
      refine ⟨by simp [setRows_names, hnames], fun t' => ?_⟩
      simp only [pure, Except.pure, mine_setRows, hnames]
      split_ifs with h
      · rw [h.1]; simp [List.filter_append, List.filter_filter, hro]
      · exact (mine_restrict sch uc u db t').symm
  | cons old rest =>
    have hold : owned sch uc u t old = true := owned_of_clash sch uc u t hks _ _ old hro (by rw [hcl]; simp)
    have hog : getCol (schemaOf sch t) old uc = u := by simpa [owned] using hold
    cases c with
    | abort => exact rfl
    | nothing _ => exact ⟨hnames.symm, fun t' => (mine_restrict sch uc u db t').symm⟩
    | update target sets w =>
      simp only at hc ⊢
      have hsets : sets.any (·.1 == uc) = false := by simpa using hc
      have hnew : getCol (schemaOf sch t) (upsertRow sch ps t old (proposedRow sch db ps t cols vals) sets) uc = u := by
        rw [upsertRow_owner sch uc ps t old _ sets hown hsets, hog]
      have hnewo : owned sch uc u t (upsertRow sch ps t old (proposedRow sch db ps t cols vals) sets) = true := by
        simp [owned, hnew]
      have hcl2 : clashes (schemaOf sch t) (((rowsOf db t).filter (owned sch uc u t)).filter (· != old))
          (upsertRow sch ps t old (proposedRow sch db ps t cols vals) sets) =
          clashes (schemaOf sch t) ((rowsOf db t).filter (· != old))
          (upsertRow sch ps t old (proposedRow sch db ps t cols vals) sets) := by
        rw [List.filter_comm]; exact clashes_owned sch uc u t hks _ _ hnewo
      simp only [hcl2, checkRow_restrict sch uc u db _ hfk _ hnew]
      split_ifs with hw h2
      · exact rfl
      · cases checkRow sch db (schemaOf sch t) (upsertRow sch ps t old (proposedRow sch db ps t cols vals) sets) with
        | error e => exact rfl
        | ok _ =>
          refine ⟨by simp [setRows_names, hnames], fun t' => ?_⟩
          simp only [pure, Except.pure, bind, Except.bind, mine_setRows, hnames]
          split_ifs with h
          · rw [h.1]
            have hg : ∀ x, owned sch uc u t (if x == old then upsertRow sch ps t old (proposedRow sch db ps t cols vals) sets else x)
                = owned sch uc u t x := by
              intro x; split_ifs with hx
              · simp at hx; subst hx; rw [hnewo, hold]
              · rfl
            rw [filter_owned_map _ _ _ _ _ _ hg, filter_owned_map _ _ _ _ _ _ hg, List.filter_filter]
            simp
          · exact (mine_restrict sch uc u db t').symm
      · exact ⟨hnames.symm, fun t' => (mine_restrict sch uc u db t').symm⟩


/-! ## DELETE and its cascades -/

theorem foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β) (xs : List α)
    (h : ∀ b x, x ∈ xs → P b → P (f b x)) (b : β) (hb : P b) : P (xs.foldl f b) := by
  induction xs generalizing b with
  | nil => exact hb
  | cons x xs ih =>
    exact ih (fun b y hy => h b y (List.mem_cons_of_mem _ hy)) _ (h b x List.mem_cons_self hb)

theorem foldl_rel {α β : Type} (R : β → β → Prop) (f : β → α → β) (xs : List α)
    (h : ∀ b1 b2 x, x ∈ xs → R b1 b2 → R (f b1 x) (f b2 x)) (b1 b2 : β) (hb : R b1 b2) :
    R (xs.foldl f b1) (xs.foldl f b2) := by
  induction xs generalizing b1 b2 with
  | nil => exact hb
  | cons x xs ih =>
    exact ih (fun a1 a2 y hy => h a1 a2 y (List.mem_cons_of_mem _ hy)) _ _ (h b1 b2 x List.mem_cons_self hb)

/-- The rows a cascade deletes in a child table are the user's, when the deleted parents are. -/
theorem child_owned (sch : List TableSchema) (uc : String) (u : Value) (hT : tenantSchema sch uc = true)
    (t : String) (gone : List Row) (hg : ∀ g ∈ gone, owned sch uc u t g = true)
    (c : TableSchema) (hc : c ∈ sch) (fk : ForeignKey) (hfk : fk ∈ c.fks) (x : Row)
    (hx : (gone.map (keyOf (schemaOf sch t) fk.refCols ·)).contains (keyOf c fk.cols x) = true) :
    owned sch uc u c.name x = true := by
  have hnd : (sch.map (·.name)).Nodup := by
    simp only [tenantSchema, Bool.and_eq_true, decide_eq_true_eq] at hT; exact hT.1
  have hsc := schemaOf_mem sch hnd c hc
  obtain ⟨-, -, hfks⟩ := tenant_table sch uc c.name hT
  rw [hsc] at hfks
  obtain ⟨h1, h2⟩ := hfks fk hfk
  simp only [List.contains_iff_mem, List.mem_map] at hx
  obtain ⟨g, hgm, hk⟩ := hx
  have e1 := keyOf_head (schemaOf sch t) fk.refCols uc g h2
  have e2 := keyOf_head c fk.cols uc x h1
  rw [hk, e2] at e1
  simp only [Option.some.injEq] at e1
  have := hg g hgm
  simp only [owned, hsc] at this ⊢
  rw [e1]; exact this

/-- A cascade from rows the user owns deletes only rows the user owns. -/
theorem cascade_theirs (sch : List TableSchema) (uc : String) (u : Value) (hT : tenantSchema sch uc = true) :
    ∀ fuel db t gone, (∀ g ∈ gone, owned sch uc u t g = true) →
      ∀ t', theirs sch uc u (cascade sch fuel db t gone) t' = theirs sch uc u db t' := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ n ih =>
    intro db t gone hg t'
    simp only [cascade]
    apply foldl_inv (fun d => theirs sch uc u d t' = theirs sch uc u db t')
    · intro d c hc hd
      apply foldl_inv (fun d => theirs sch uc u d t' = theirs sch uc u db t')
      · intro d2 fk hfk hd2
        split_ifs
        · exact hd2
        · rw [ih _ _ _ (fun x hx => child_owned sch uc u hT t gone hg c hc fk hfk x
            (by simp only [List.mem_filter, Bool.and_eq_true] at hx; exact hx.2.2))]
          exact hd2
        · exact hd2
      · exact hd
    · rw [theirs_setRows]
      split_ifs with h
      · obtain ⟨rfl, -⟩ := h
        unfold theirs; rw [List.filter_filter]
        congr 1; funext x
        cases ho : owned sch uc u t' x
        · have : gone.contains x = false := by
            cases hm : gone.contains x
            · rfl
            · have := hg x (by simpa using hm); rw [this] at ho; cases ho
          have hx : x ∉ gone := by simpa using this
          simp [hx]
        · simp
      · rfl

/-- On two databases where the user sees the same rows, a cascade from the user's rows leaves the
user seeing the same rows. -/
theorem cascade_mine (sch : List TableSchema) (uc : String) (u : Value) (hT : tenantSchema sch uc = true) :
    ∀ fuel db1 db2 t gone, (∀ g ∈ gone, owned sch uc u t g = true) →
      db1.map Prod.fst = db2.map Prod.fst → (∀ t', mine sch uc u db1 t' = mine sch uc u db2 t') →
      (cascade sch fuel db1 t gone).map Prod.fst = (cascade sch fuel db2 t gone).map Prod.fst ∧
      ∀ t', mine sch uc u (cascade sch fuel db1 t gone) t' = mine sch uc u (cascade sch fuel db2 t gone) t' := by
  intro fuel
  induction fuel with
  | zero => intro db1 db2 _ _ _ hn hm; exact ⟨hn, hm⟩
  | succ n ih =>
    intro db1 db2 t gone hg hn hm
    simp only [cascade]
    let R : DB → DB → Prop := fun d1 d2 =>
      d1.map Prod.fst = d2.map Prod.fst ∧ ∀ t', mine sch uc u d1 t' = mine sch uc u d2 t'
    apply foldl_rel R
    · intro d1 d2 c hc hd
      apply foldl_rel R
      · intro e1 e2 fk hfk he
        by_cases hr : (fk.refTable == t && fk.cascade) = true
        · simp only [hr, ite_true]
          have hch : ∀ (P : Row → Bool), (∀ x, P x = true → owned sch uc u c.name x = true) →
              ∀ e : DB, (rowsOf e c.name).filter P = (mine sch uc u e c.name).filter P := by
            intro P hP e; unfold mine; rw [List.filter_filter]
            congr 1; funext x
            cases hx : P x
            · simp
            · simp [hP x hx]
          have hP : ∀ x, ((!(keyOf c fk.cols x).contains .null) &&
              (gone.map (keyOf (schemaOf sch t) fk.refCols ·)).contains (keyOf c fk.cols x)) = true →
              owned sch uc u c.name x = true := fun x hx => by
            simp only [Bool.and_eq_true] at hx
            exact child_owned sch uc u hT t gone hg c hc fk hfk x hx.2
          rw [hch _ hP e1, hch _ hP e2, he.2 c.name]
          split_ifs
          · exact he
          · exact ih _ _ _ _ (fun x hx => hP x (List.mem_filter.mp hx).2) he.1 he.2
        · simp only [hr, Bool.false_eq_true, ite_false]; exact he
      · exact hd
    · refine ⟨by simp [setRows_names, hn], fun t' => ?_⟩
      simp only [mine_setRows, hn]
      split_ifs with h
      · obtain ⟨rfl, -⟩ := h
        have := hm t'
        unfold mine at this
        rw [List.filter_comm, this, List.filter_comm]
      · exact hm t'

theorem where_owned (sch : List TableSchema) (uc : String) (u : Value) (ps : Params) (hps : paramOf ps "user" = u)
    (t : String) (w : Option Ex) (hown : hasOwner sch uc t = true) (hw : requiresOwner uc t w = true)
    (r : Row) (h : (w.map (holds ps (bind (schemaOf sch t) t r))).getD true = true) :
    owned sch uc u t r = true := by
  have := holds_requires ps _ uc t w hw h
  rw [lookup_bind _ _ _ _ (hasOwner_mem hown)] at this
  simp [owned, this, hps]

theorem any_congr_mem {α : Type} (l : List α) (f g : α → Bool) (h : ∀ x ∈ l, f x = g x) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.any_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- After a cascade on the user's own data, every row left is the user's. -/
theorem restrict_cascade_owned (sch : List TableSchema) (uc : String) (u : Value) (n : Nat) (db : DB) (t : String)
    (gone : List Row) (x : String) :
    ∀ r ∈ rowsOf (cascade sch n (restrict sch uc u db) t gone) x, owned sch uc u x r = true := by
  intro r hr
  have := (cascade_shrinks sch n (restrict sch uc u db) t gone x).subset hr
  rw [rowsOf_restrict] at this
  exact (List.mem_filter.mp this).2

theorem mine_of_all_owned (sch : List TableSchema) (uc : String) (u : Value) (d : DB) (x : String)
    (h : ∀ r ∈ rowsOf d x, owned sch uc u x r = true) : mine sch uc u d x = rowsOf d x := by
  unfold mine; exact List.filter_eq_self.mpr h

/-- The foreign-key check of a scoped DELETE gives the same answer on the user's own data. -/
theorem orphans_restrict (sch : List TableSchema) (uc : String) (u : Value) (hT : tenantSchema sch uc = true)
    (db : DB) (t : String) (gone : List Row) (hg : ∀ g ∈ gone, owned sch uc u t g = true) :
    orphans sch db (cascade sch (sch.length + 1) db t gone) =
      orphans sch (restrict sch uc u db) (cascade sch (sch.length + 1) (restrict sch uc u db) t gone) := by
  set D1 := cascade sch (sch.length + 1) db t gone
  set D2 := cascade sch (sch.length + 1) (restrict sch uc u db) t gone
  have hm := (cascade_mine sch uc u hT (sch.length + 1) db (restrict sch uc u db) t gone hg
    (names_restrict sch uc u db).symm (fun t' => (mine_restrict sch uc u db t').symm)).2
  have h2own := restrict_cascade_owned sch uc u (sch.length + 1) db t gone
  have hth := cascade_theirs sch uc u hT (sch.length + 1) db t gone hg
  -- the rows a delete removed: the same list on both sides, all the user's
  have hrem : ∀ R, (rowsOf db R).filter (fun p => !(rowsOf D1 R).contains p) =
      (rowsOf (restrict sch uc u db) R).filter (fun p => !(rowsOf D2 R).contains p) := by
    intro R
    rw [rowsOf_restrict, List.filter_filter]
    apply List.filter_congr
    intro p hp
    cases ho : owned sch uc u R p
    · -- someone else's row stays: it was not removed
      have : p ∈ theirs sch uc u db R := List.mem_filter.mpr ⟨hp, by simp [ho]⟩
      rw [← hth R] at this
      have hin := (List.mem_filter.mp this).1
      simp [ho]
      exact hin
    · have h1 : p ∈ rowsOf D1 R ↔ p ∈ mine sch uc u D1 R := by simp [mine, List.mem_filter, ho]
      have h2 : p ∈ rowsOf D2 R ↔ p ∈ mine sch uc u D2 R := by
        rw [mine_of_all_owned sch uc u D2 R (h2own R)]
      have e : p ∈ rowsOf D1 R ↔ p ∈ rowsOf D2 R := by rw [h1, h2, hm R]
      simp [ho, e]
  unfold orphans
  apply any_congr_mem
  intro c hc
  apply any_congr_mem
  intro fk hfk
  rw [hrem fk.refTable]
  congr 1
  -- the rows that point at removed rows are the user's
  set rem := (rowsOf (restrict sch uc u db) fk.refTable).filter (fun p => !(rowsOf D2 fk.refTable).contains p)
  have hremown : ∀ p ∈ rem, owned sch uc u fk.refTable p = true := by
    intro p hp
    have := (List.mem_filter.mp hp).1
    rw [rowsOf_restrict] at this
    exact (List.mem_filter.mp this).2
  have hP : ∀ r, ((!(keyOf c fk.cols r).contains .null) &&
      rem.any (fun p => keyOf (schemaOf sch fk.refTable) fk.refCols p == keyOf c fk.cols r)) = true →
      owned sch uc u c.name r = true := by
    intro r hr
    simp only [Bool.and_eq_true] at hr
    apply child_owned sch uc u hT fk.refTable rem hremown c hc fk hfk r
    obtain ⟨p, hp, he⟩ := List.any_eq_true.mp hr.2
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨p, hp, by simpa using he⟩)
  rw [← any_filter_of (rowsOf D1 c.name) (owned sch uc u c.name) _ hP,
    ← any_filter_of (rowsOf D2 c.name) (owned sch uc u c.name) _ hP]
  have := hm c.name
  unfold mine at this
  rw [this]

/-- **No oracle on DELETE.** A scoped DELETE (with its cascades) leaves the user seeing the same
rows as it would on the user's own data alone. -/
theorem delete_isolated (sch : List TableSchema) (uc : String) (u : Value) (ps : Params)
    (hT : tenantSchema sch uc = true) (hps : paramOf ps "user" = u) (t : String) (w : Option Ex)
    (hs : scopedStmt sch uc (.delete t w) = true) (db : DB) :
    SameFor sch uc u (exec sch db ps (.delete t w)) (exec sch (restrict sch uc u db) ps (.delete t w)) := by
  simp only [scopedStmt, Bool.and_eq_true] at hs
  obtain ⟨hown, hw⟩ := hs
  have hgone : ((rowsOf (restrict sch uc u db) t).filter fun r => (w.map (holds ps (bind (schemaOf sch t) t r))).getD true) =
      (rowsOf db t).filter fun r => (w.map (holds ps (bind (schemaOf sch t) t r))).getD true := by
    rw [rowsOf_restrict, List.filter_filter]
    congr 1; funext r
    cases h : (w.map (holds ps (bind (schemaOf sch t) t r))).getD true
    · simp
    · simp [where_owned sch uc u ps hps t w hown hw r h]
  have hgo : ∀ g ∈ (rowsOf db t).filter (fun r => (w.map (holds ps (bind (schemaOf sch t) t r))).getD true),
      owned sch uc u t g = true := fun g hg => where_owned sch uc u ps hps t w hown hw g (List.mem_filter.mp hg).2
  simp only [exec, hgone]
  rw [← orphans_restrict sch uc u hT db t _ hgo]
  split
  · rfl
  · exact cascade_mine sch uc u hT _ _ _ _ _ hgo (names_restrict sch uc u db).symm
      (fun t' => (mine_restrict sch uc u db t').symm)

/-! ## Other users' rows never change -/

theorem filter_theirs_map (sch : List TableSchema) (uc : String) (u : Value) (t : String) (rs : List Row)
    (g : Row → Row) (hg : ∀ x, owned sch uc u t (g x) = owned sch uc u t x)
    (hid : ∀ x, owned sch uc u t x = false → g x = x) :
    (rs.map g).filter (fun r => !owned sch uc u t r) = rs.filter (fun r => !owned sch uc u t r) := by
  induction rs with
  | nil => rfl
  | cons x rs ih => cases h : owned sch uc u t x <;> simp [List.filter_cons, hg, h, ih, hid x]

/-- **Write isolation.** A scoped INSERT, upsert, UPDATE or DELETE never changes another user's rows. -/
theorem exec_others (sch : List TableSchema) (uc : String) (u : Value) (ps : Params)
    (hT : tenantSchema sch uc = true) (hps : paramOf ps "user" = u) (st : Stmt)
    (hs : scopedStmt sch uc st = true) (db db' : DB) (h : exec sch db ps st = .ok db') :
    ∀ t', theirs sch uc u db' t' = theirs sch uc u db t' := by
  intro t'
  cases st with
  | insert t cols vals c =>
    obtain ⟨hrk, hks, hfk⟩ := tenant_table sch uc t hT
    simp only [scopedStmt, Bool.and_eq_true] at hs
    obtain ⟨⟨hown, hp⟩, hc⟩ := hs
    have hro : owned sch uc u t (proposedRow sch db ps t cols vals) = true := by
      simp [owned, proposedRow_owner sch uc db ps t cols vals hrk hown hp, hps]
    cases hcl : clashes (schemaOf sch t) (rowsOf db t) (proposedRow sch db ps t cols vals) with
    | nil =>
      rw [exec_insert_new hcl h, theirs_setRows]
      split_ifs with ht
      · obtain ⟨rfl, -⟩ := ht; simp [theirs, List.filter_append, hro]
      · rfl
    | cons old rest =>
      have hold : owned sch uc u t old = true := owned_of_clash sch uc u t hks _ _ old hro (by rw [hcl]; simp)
      cases c with
      | abort =>
        revert h; simp only [exec, hcl]
        cases checkLocal (schemaOf sch t) (proposedRow sch db ps t cols vals) <;> (intro h; cases h)
      | nothing _ => rw [exec_insert_nothing hcl h]
      | update target sets w =>
        simp only at hc
        have hsets : sets.any (·.1 == uc) = false := by simpa using hc
        have hnewo : owned sch uc u t (upsertRow sch ps t old (proposedRow sch db ps t cols vals) sets) = true := by
          have := upsertRow_owner sch uc ps t old (proposedRow sch db ps t cols vals) sets hown hsets
          simp only [owned] at hold ⊢; rw [this]; exact hold
        have hu := exec_insert_update hcl h
        cases hw : (w.map (holds ps (upsertEnv sch t old (proposedRow sch db ps t cols vals)))).getD true
        · rw [hu.2 hw]
        · rw [hu.1 hw, theirs_setRows]
          split_ifs with ht
          · obtain ⟨rfl, -⟩ := ht
            unfold theirs
            apply filter_theirs_map
            · intro x; split_ifs with hx
              · simp at hx; subst hx; rw [hnewo, hold]
              · rfl
            · intro x hx; split_ifs with hx'
              · simp at hx'; subst hx'; rw [hold] at hx; cases hx
              · rfl
          · rfl
  | update t sets w =>
    simp only [scopedStmt, Bool.and_eq_true, Bool.not_eq_true'] at hs
    obtain ⟨⟨hown, hsets⟩, hw⟩ := hs
    rw [exec_update_eq h, theirs_setRows]
    split_ifs with ht
    · obtain ⟨rfl, -⟩ := ht
      unfold theirs updatedRows
      apply filter_theirs_map
      · intro x
        dsimp only
        split_ifs with hx
        · have hx' := where_owned sch uc u ps hps t' w hown hw x hx
          rw [hx']
          simp only [owned] at hx' ⊢
          rw [getCol_map _ _ _ (getCol (schemaOf sch t') x uc) (hasOwner_mem hown)]
          · exact hx'
          · intro col _ hname; subst hname
            have : sets.find? (·.1 == col.name) = none := by
              rw [List.find?_eq_none]; intro y hy
              simp only [List.any_eq_false] at hsets; exact hsets y hy
            simp [this]
        · rfl
      · intro x hx
        dsimp only
        split_ifs with hx'
        · rw [where_owned sch uc u ps hps t' w hown hw x hx'] at hx; cases hx
        · rfl
    · rfl
  | delete t w =>
    simp only [scopedStmt, Bool.and_eq_true] at hs
    obtain ⟨hown, hw⟩ := hs
    rw [exec_delete_eq h]
    exact cascade_theirs sch uc u hT _ _ _ _ (fun g hg => where_owned sch uc u ps hps t w hown hw g (List.mem_filter.mp hg).2) t'

end PDD.SQL.Tenancy

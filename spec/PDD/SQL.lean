/-!
# PDD.SQL — a SQLite subset with a semantics (pdd-sql)

`tools/pdd-sql` parses a schema (`CREATE TABLE`) and named queries into these syntax trees; this
file gives them their meaning (an evaluator), so proofs about queries are proofs about the SQL
text. The evaluator follows SQLite where the subset reaches: values are NULL / INTEGER / TEXT
(no REAL: money is integer cents), comparisons yield 1, 0 or NULL, `AND`/`OR`/`NOT` are
three-valued, `WHERE` keeps rows whose condition is 1, `SUM` of no values is NULL, `LEFT JOIN`
pads with NULL, `INSERT … ON CONFLICT … DO UPDATE` sees `excluded.*`, `DELETE` cascades along
`ON DELETE CASCADE` foreign keys, and constraint violations (PRIMARY KEY/UNIQUE, NOT NULL,
FOREIGN KEY) are errors. `tools/pdd-sql` checks every query against SQLite on random databases.

Known limits (pdd-sql rejects them, or documents them as gaps): REAL, LIKE/GLOB, collations,
subqueries, window functions, integer overflow (SQLite would switch to REAL), AUTOINCREMENT
counters that outlive deleted rows (modelled as max(rowid)+1), and type affinity conversions
(pdd-sql type-checks queries so comparisons never mix INTEGER and TEXT).
-/
namespace PDD.SQL

inductive Value where
  | null
  | int (v : Int)
  | text (v : String)
  | blob (v : List UInt8)
  deriving DecidableEq, Repr, Inhabited

/-- Bytes compared as SQLite does (memcmp, then the shorter first). -/
def bytesCmp : List UInt8 → List UInt8 → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a :: as, b :: bs => match compare a.toNat b.toNat with
    | .eq => bytesCmp as bs
    | o => o

/-- SQLite's ordering of values: NULL < INTEGER < TEXT < BLOB; text by code point (BINARY
collation), blobs byte by byte. -/
def Value.cmp : Value → Value → Ordering
  | .null, .null => .eq
  | .null, _ => .lt
  | _, .null => .gt
  | .int a, .int b => compare a b
  | .int _, _ => .lt
  | _, .int _ => .gt
  | .text a, .text b => compare a b
  | .text _, .blob _ => .lt
  | .blob _, .text _ => .gt
  | .blob a, .blob b => bytesCmp a b

def Value.ofBool (b : Bool) : Value := .int (if b then 1 else 0)
/-- Truth of a condition: 1 (nonzero) is true, 0 false, NULL unknown. -/
def Value.truth : Value → Option Bool
  | .null => none
  | .int v => some (v != 0)
  | .text _ => some false
  | .blob _ => some false

inductive BinOp where
  | eq | ne | lt | le | gt | ge | add | sub | mul | and | or
  deriving DecidableEq, Repr

inductive AggFn where
  | count | sum | min | max
  deriving DecidableEq, Repr

inductive Ex where
  | col (alias name : String)
  | excluded (name : String)            -- `excluded.c` in an upsert
  | param (name : String)
  | lit (v : Value)
  | bin (op : BinOp) (a b : Ex)
  | not (a : Ex)
  | isNull (a : Ex) (negated : Bool)
  | coalesce (xs : List Ex)
  | caseWhen (arms : List (Ex × Ex)) (els : Ex)
  | inList (a : Ex) (xs : List Ex) (negated : Bool)
  | agg (f : AggFn) (arg : Option Ex)   -- COUNT(*) is `agg .count none`
  deriving Repr, Inhabited

/-- A row during evaluation: every column under its table alias, plus `excluded.*` in upserts. -/
abbrev JRow := List ((String × String) × Value)
abbrev Params := List (String × Value)

def lookup (k : String × String) (r : JRow) : Value := ((r.find? (·.1 == k)).map (·.2)).getD .null

def arith (f : Int → Int → Int) : Value → Value → Value
  | .int a, .int b => .int (f a b)
  | _, _ => .null

def cmpOp (p : Ordering → Bool) : Value → Value → Value
  | .null, _ | _, .null => .null
  | a, b => .ofBool (p (a.cmp b))

def and3 : Value → Value → Value
  | a, b => match a.truth, b.truth with
    | some false, _ | _, some false => .ofBool false
    | some true, some true => .ofBool true
    | _, _ => .null

def or3 : Value → Value → Value
  | a, b => match a.truth, b.truth with
    | some true, _ | _, some true => .ofBool true
    | some false, some false => .ofBool false
    | _, _ => .null

/-- Aggregates over a group's rows (`ev` evaluates the argument on one row). -/
def aggregate (f : AggFn) (arg : Option (JRow → Value)) (rows : List JRow) : Value :=
  match f, arg with
  | .count, none => .int rows.length
  | .count, some ev => .int (rows.filter (fun r => ev r != .null)).length
  | .sum, some ev =>
    let vs := (rows.map ev).filterMap fun | .int v => some v | _ => none
    if vs.isEmpty then .null else .int vs.sum
  | .min, some ev =>
    (rows.map ev).foldl (fun acc v => if v == .null then acc else if acc == .null || v.cmp acc == .lt then v else acc) .null
  | .max, some ev =>
    (rows.map ev).foldl (fun acc v => if v == .null then acc else if acc == .null || v.cmp acc == .gt then v else acc) .null
  | _, none => .null

/-- Evaluate an expression on a row; aggregates range over `group` (the row's group). -/
def eval (ps : Params) (group : List JRow) (r : JRow) : Ex → Value
  | .col a n => lookup (a, n) r
  | .excluded n => lookup ("excluded", n) r
  | .param n => ((ps.find? (·.1 == n)).map (·.2)).getD .null
  | .lit v => v
  | .bin op a b =>
    let x := eval ps group r a; let y := eval ps group r b
    match op with
    | .eq => cmpOp (· == .eq) x y | .ne => cmpOp (· != .eq) x y
    | .lt => cmpOp (· == .lt) x y | .le => cmpOp (· != .gt) x y
    | .gt => cmpOp (· == .gt) x y | .ge => cmpOp (· != .lt) x y
    | .add => arith (· + ·) x y | .sub => arith (· - ·) x y | .mul => arith (· * ·) x y
    | .and => and3 x y | .or => or3 x y
  | .not a => match (eval ps group r a).truth with | some b => .ofBool !b | none => .null
  | .isNull a neg => .ofBool ((eval ps group r a == .null) != neg)
  | .coalesce xs => (xs.attach.map fun ⟨x, _⟩ => eval ps group r x).find? (· != .null) |>.getD .null
  | .caseWhen arms els =>
    match (arms.attach.find? fun ⟨(c, _), _⟩ => (eval ps group r c).truth == some true) with
    | some ⟨(_, v), _⟩ => eval ps group r v
    | none => eval ps group r els
  | .inList a xs neg =>
    let x := eval ps group r a
    let ys := xs.attach.map fun ⟨y, _⟩ => eval ps group r y
    if x == .null then .null
    else if ys.any (· == x) then .ofBool !neg
    else if ys.any (· == .null) then .null else .ofBool neg
  | .agg f arg => aggregate f (arg.attach.map fun ⟨a, _⟩ => fun row => eval ps [] row a) group
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (rename_i h; subst h; simp; omega)
    | (have := List.sizeOf_lt_of_mem ‹_›; simp_all; omega)
    | (have := Option.sizeOf_lt_of_mem ‹_›; simp_all; omega)
    | (rename_i h; have := List.sizeOf_lt_of_mem h; simp_all [Prod.mk.sizeOf_spec]; omega)

def holds (ps : Params) (r : JRow) (c : Ex) : Bool := (eval ps [r] r c).truth == some true

/-! ## Schema and database -/

structure Column where
  name : String
  notNull : Bool := false
  default : Value := .null
  deriving Repr, Inhabited

/-- `FOREIGN KEY (cols) REFERENCES refTable (refCols)`: one column, or several (composite). A row
whose key has a NULL column is not checked (SQLite's MATCH SIMPLE). -/
structure ForeignKey where
  cols : List String
  refTable : String
  refCols : List String
  cascade : Bool
  deriving Repr, Inhabited

structure TableSchema where
  name : String
  cols : List Column
  key : List String          -- PRIMARY KEY columns (empty: none)
  rowidKey : Bool := false   -- INTEGER PRIMARY KEY: assigned max+1 when omitted
  uniques : List (List String) := []
  fks : List ForeignKey := []
  checks : List Ex := []     -- CHECK constraints (columns under the table's own name)
  deriving Repr, Inhabited

abbrev Row := List Value
/-- The database: every table's rows (in insertion order), by table name. -/
abbrev DB := List (String × List Row)

/-- The rows of table `t` (the first entry of that name). -/
def rowsOf : DB → String → List Row
  | [], _ => []
  | (n, rs) :: db, t => if n = t then rs else rowsOf db t
/-- Replace the rows of every entry named `t`. -/
def setRows : DB → String → List Row → DB
  | [], _, _ => []
  | (n, x) :: db, t, rs => (n, if n = t then rs else x) :: setRows db t rs

def bind (s : TableSchema) (alias : String) (r : Row) : JRow := (s.cols.map (·.name)).zip r |>.map fun (c, v) => ((alias, c), v)
def colIdx (s : TableSchema) (c : String) : Nat := (s.cols.map (·.name)).idxOf c
def getCol (s : TableSchema) (r : Row) (c : String) : Value := r.getD (colIdx s c) .null
def keyOf (s : TableSchema) (cols : List String) (r : Row) : List Value := cols.map (getCol s r)

/-! ## SELECT -/

structure FromItem where
  table : String
  alias : String
  on : Option Ex := none     -- none for the first table
  left : Bool := false
  deriving Repr, Inhabited

structure Select where
  distinct : Bool := false
  cols : List Ex
  from_ : List FromItem
  where_ : Option Ex := none
  groupBy : List Ex := []
  aggregated : Bool := false   -- an aggregate without GROUP BY: one group of all rows
  orderBy : List (Ex × Bool) := []   -- (expression, descending)
  limit : Option Nat := none
  deriving Repr, Inhabited

def schemaOf (sch : List TableSchema) (t : String) : TableSchema := (sch.find? (·.name == t)).getD default

def joinRows (sch : List TableSchema) (db : DB) (ps : Params) : List FromItem → List JRow
  | [] => [[]]
  | f :: fs =>
    let s := schemaOf sch f.table
    let here := (rowsOf db f.table).map (bind s f.alias)
    -- left-to-right: each later item joins against the rows so far
    fs.foldl (fun acc g =>
      let sg := schemaOf sch g.table
      let rs := (rowsOf db g.table).map (bind sg g.alias)
      let gnulls := bind sg g.alias (sg.cols.map fun _ => .null)
      acc.flatMap fun a =>
        let ms := rs.filterMap fun b => if (g.on.map (holds ps (a ++ b))).getD true then some (a ++ b) else none
        if ms.isEmpty && g.left then [a ++ gnulls] else ms)
      here

/-- Group rows by key values, in order of first appearance. -/
def groupRows (key : JRow → List Value) (rows : List JRow) : List (List JRow) :=
  let keys := rows.foldl (fun ks r => if ks.contains (key r) then ks else ks ++ [key r]) []
  keys.map fun k => rows.filter (key · == k)

def lexCmp : List (Value × Bool) → List (Value × Bool) → Ordering
  | (a, d) :: xs, (b, _) :: ys => match a.cmp b with
    | .eq => lexCmp xs ys
    | o => if d then o.swap else o
  | _, _ => .eq

def runSelect (sch : List TableSchema) (db : DB) (ps : Params) (q : Select) : List Row :=
  let rows := (joinRows sch db ps q.from_).filter fun r => (q.where_.map (holds ps r)).getD true
  let groups : List (List JRow) :=
    if !q.groupBy.isEmpty then groupRows (fun r => q.groupBy.map (eval ps [r] r)) rows
    else if q.aggregated then [rows] else rows.map ([·])
  let out := groups.map fun g =>
    let r := g.headD []
    (q.cols.map (eval ps g r), q.orderBy.map fun (e, d) => (eval ps g r e, d))
  let sorted := if q.orderBy.isEmpty then out else out.mergeSort fun a b => lexCmp a.2 b.2 != .gt
  let res := sorted.map (·.1)
  let res := if q.distinct then res.foldl (fun acc r => if acc.contains r then acc else acc ++ [r]) [] else res
  match q.limit with | some n => res.take n | none => res

/-! ## INSERT / UPDATE / DELETE -/

inductive OnConflict where
  | abort
  | nothing (target : List String)
  | update (target : List String) (sets : List (String × Ex)) (where_ : Option Ex)
  deriving Repr, Inhabited

inductive Stmt where
  | insert (table : String) (cols : List String) (vals : List Ex) (conflict : OnConflict)
  | update (table : String) (sets : List (String × Ex)) (where_ : Option Ex)
  | delete (table : String) (where_ : Option Ex)
  deriving Repr, Inhabited


/-- Rows of `rs` that clash with `r` on the primary key or a UNIQUE column set (NULLs never clash). -/
def clashes (s : TableSchema) (rs : List Row) (r : Row) : List Row :=
  (s.key :: s.uniques).filter (!·.isEmpty) |>.flatMap fun cols =>
    let k := keyOf s cols r
    if k.contains .null then [] else rs.filter (keyOf s cols · == k)

/-- NOT NULL and CHECK on a row (SQLite checks these on a proposed row before resolving
uniqueness conflicts). A CHECK fails only when its condition is false (NULL passes). -/
def checkLocal (s : TableSchema) (r : Row) : Except String Unit := do
  for c in s.cols do
    if c.notNull && getCol s r c.name == .null then throw s!"NOT NULL constraint failed: {s.name}.{c.name}"
  for c in s.checks do
    if (eval [] [] (bind s s.name r) c).truth == some false then throw s!"CHECK constraint failed: {s.name}"

/-- All constraints on a row that is written: local ones, then foreign keys. -/
def checkRow (sch : List TableSchema) (db : DB) (s : TableSchema) (r : Row) : Except String Unit := do
  checkLocal s r
  for fk in s.fks do
    let v := keyOf s fk.cols r
    if !v.contains .null then
      let ps := schemaOf sch fk.refTable
      unless (rowsOf db fk.refTable).any (keyOf ps fk.refCols · == v) do throw "FOREIGN KEY constraint failed"

/-- Delete rows `gone` of table `t`, then cascade (bounded by the number of tables). -/
def cascade (sch : List TableSchema) : Nat → DB → String → List Row → DB
  | 0, db, _, _ => db
  | fuel + 1, db, t, gone =>
    let s := schemaOf sch t
    let db := setRows db t ((rowsOf db t).filter (!gone.contains ·))
    sch.foldl (fun db c =>
      c.fks.foldl (fun db fk =>
        if fk.refTable == t && fk.cascade then
          let goneKeys := gone.map (keyOf s fk.refCols ·)
          let child := (rowsOf db c.name).filter fun r =>
            !(keyOf c fk.cols r).contains .null && goneKeys.contains (keyOf c fk.cols r)
          if child.isEmpty then db else cascade sch fuel db c.name child
        else db) db) db

/-- The rows of `t` after `UPDATE t SET sets WHERE w` (before constraint checks). -/
def updatedRows (sch : List TableSchema) (db : DB) (ps : Params) (t : String) (sets : List (String × Ex))
    (w : Option Ex) : List Row :=
  let s := schemaOf sch t
  (rowsOf db t).map fun r =>
    let env := bind s t r
    if (w.map (holds ps env)).getD true then
      s.cols.map fun c => match sets.find? (·.1 == c.name) with
        | some (_, e) => eval ps [env] env e | none => getCol s r c.name
    else r

/-- The row `INSERT INTO t (cols) VALUES (vals)` proposes (defaults, and the next rowid for an
omitted INTEGER PRIMARY KEY). -/
def proposedRow (sch : List TableSchema) (db : DB) (ps : Params) (t : String) (cols : List String)
    (vals : List Ex) : Row :=
  let s := schemaOf sch t
  let given := cols.zip (vals.map (eval ps [] []))
  let nextId : Int := ((rowsOf db t).map fun r => match getCol s r (s.key.headD "") with | .int v => v | _ => 0).foldl max 0 + 1
  s.cols.map fun c =>
    match given.find? (·.1 == c.name) with
    | some (_, v) => if v == .null && s.rowidKey && s.key == [c.name] then .int nextId else v
    | none => if s.rowidKey && s.key == [c.name] then .int nextId else c.default

/-- What an upsert's DO UPDATE sees: the existing row under the table's name, the proposed one as
`excluded`. -/
def upsertEnv (sch : List TableSchema) (t : String) (old r : Row) : JRow :=
  bind (schemaOf sch t) t old ++ bind (schemaOf sch t) "excluded" r

/-- The row DO UPDATE SET writes in place of `old`. -/
def upsertRow (sch : List TableSchema) (ps : Params) (t : String) (old r : Row) (sets : List (String × Ex)) : Row :=
  let env := upsertEnv sch t old r
  (schemaOf sch t).cols.map fun c => match sets.find? (·.1 == c.name) with
    | some (_, e) => eval ps [env] env e | none => getCol (schemaOf sch t) old c.name

/-- After a delete (db → db'), some remaining row still points, through a foreign key without ON
DELETE CASCADE, at a row the delete removed: SQLite refuses such a delete. (Only rows that pointed
at removed rows are checked, as in SQLite.) -/
def orphans (sch : List TableSchema) (db db' : DB) : Bool :=
  sch.any fun c => c.fks.any fun fk =>
    !fk.cascade &&
    let ps := schemaOf sch fk.refTable
    let removed := (rowsOf db fk.refTable).filter fun p => !(rowsOf db' fk.refTable).contains p
    (rowsOf db' c.name).any fun r =>
      !(keyOf c fk.cols r).contains .null && removed.any fun p => keyOf ps fk.refCols p == keyOf c fk.cols r

def exec (sch : List TableSchema) (db : DB) (ps : Params) : Stmt → Except String DB
  | .insert t cols vals conflict => do
    let s := schemaOf sch t
    let rs := rowsOf db t
    let r := proposedRow sch db ps t cols vals
    checkLocal s r
    match clashes s rs r, conflict with
    | [], _ => checkRow sch db s r; pure (setRows db t (rs ++ [r]))
    | _, .nothing _ => pure db
    | old :: _, .update _ sets w =>
      if (w.map (holds ps (upsertEnv sch t old r))).getD true then
        let new := upsertRow sch ps t old r sets
        let others := rs.filter (· != old)
        if !(clashes s others new).isEmpty then throw s!"UNIQUE constraint failed: {t}"
        checkRow sch db s new
        pure (setRows db t (rs.map fun x => if x == old then new else x))
      else pure db
    | _, .abort => throw s!"UNIQUE constraint failed: {t}"
  | .update t sets w => do
    let s := schemaOf sch t
    let upd := updatedRows sch db ps t sets w
    for r in upd do
      checkRow sch db s r
    -- keys must stay unique
    if (upd.zipIdx.any fun (r, i) => (clashes s (upd.eraseIdx i) r) != []) then throw s!"UNIQUE constraint failed: {t}"
    pure (setRows db t upd)
  | .delete t w =>
    let s := schemaOf sch t
    let gone := (rowsOf db t).filter fun r => (w.map (holds ps (bind s t r))).getD true
    let db' := cascade sch (sch.length + 1) db t gone
    if orphans sch db db' then throw "FOREIGN KEY constraint failed" else pure db'

/-! ## Typed rows (what language bindings see): decoding a result value -/

def Value.asInt : Value → Option Int | .int v => some v | _ => none
def Value.asText : Value → Option String | .text v => some v | _ => none
def Value.asBlob : Value → Option (List UInt8) | .blob v => some v | _ => none
def Value.asOptBlob : Value → Option (Option (List UInt8)) | .null => some none | .blob v => some (some v) | _ => none
/-- A nullable column: NULL is `some none`; a value of the wrong kind is `none` (decoding fails). -/
def Value.asOptInt : Value → Option (Option Int) | .null => some none | .int v => some (some v) | _ => none
def Value.asOptText : Value → Option (Option String) | .null => some none | .text v => some (some v) | _ => none
def Value.ofOptInt : Option Int → Value | some v => .int v | none => .null
def Value.ofOptText : Option String → Value | some v => .text v | none => .null

/-! ## Canonical forms (for comparing results whose order SQL leaves open) -/

def rowCmp : Row → Row → Ordering
  | a :: as, b :: bs => match a.cmp b with | .eq => rowCmp as bs | o => o
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt

def canonRows (rs : List Row) : List Row := rs.mergeSort fun a b => rowCmp a b != .gt
def canonDB (db : DB) : DB := db.map fun (t, rs) => (t, canonRows rs)

end PDD.SQL

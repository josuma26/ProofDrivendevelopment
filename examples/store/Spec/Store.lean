import PDD
import PDD.DB
import Gen.TS.Store
import Gen.TS.StoreTesting
/-!
# Spec: store   (from design/store.md, requirements in design/store.reqs.md)

The code is TypeScript (`ts/store`, extracted by pdd-ts to `Gen.TS.Store`, namespace `ts.store`).
Security is stated with the PDD.DB vocabulary: `restrict u` (a user's data), `ReadIsolated`,
`WriteIsolated`, `Preserves`. Statements only; proofs live in `proofs/Proofs/Store.lean`.
-/
open PDD PDD.DB ts.store

namespace Spec.Store

/-- R1 (definition): a user's data is the rows of the three tables that carry that user's id.
(Not an obligation itself: it is covered by the approvals of R5/R6, whose hash includes it.) -/
def restrict (u : String) (db : Db) : Db :=
  ⟨ownedBy Item.userId u db.items, ownedBy AccountRow.userId u db.accounts,
   ownedBy TxnRow.userId u db.txns⟩

/-- A row `(user, item)` belongs to an existing item of the same user. -/
def RowOk (items : List Item) (uid iid : String) : Prop := ∃ i ∈ items, i.id = iid ∧ i.userId = uid

instance (items : List Item) (uid iid : String) : Decidable (RowOk items uid iid) :=
  inferInstanceAs (Decidable (∃ i ∈ items, _))

/-- R2 (definition): integrity: item ids are unique, and every account and transaction belongs to
an existing item of the same user. -/
@[req "store#R2"]
def Integrity (db : Db) : Prop :=
  KeysUnique Item.id db.items ∧ (∀ a ∈ db.accounts, RowOk db.items a.userId a.itemId) ∧
    (∀ t ∈ db.txns, RowOk db.items t.userId t.itemId)

instance (db : Db) : Decidable (Integrity db) := by unfold Integrity KeysUnique; infer_instance

/-- R3a (integrity is kept by link), for any caller and arguments. -/
@[req "store#R3a"]
def R3a : Prop := ∀ (u i tok : String), Preserves Integrity (fun db => linkItem db u i tok)

/-- R3b (integrity is kept by unlink), for any caller and arguments. -/
@[req "store#R3b"]
def R3b : Prop := ∀ (u i : String), Preserves Integrity (fun db => unlinkItem db u i)

/-- R3c (integrity is kept by set status), for any caller and arguments. -/
@[req "store#R3c"]
def R3c : Prop := ∀ (u i : String) (st : ItemStatus), Preserves Integrity (fun db => setItemStatus db u i st)

/-- R3d (integrity is kept by put accounts), for any caller and arguments. -/
@[req "store#R3d"]
def R3d : Prop := ∀ (u i : String) (fresh : List AccountRow), Preserves Integrity (fun db => putAccounts db u i fresh)

/-- R3e (integrity is kept by sync), for any caller and arguments. -/
@[req "store#R3e"]
def R3e : Prop := ∀ (u i cur : String) (txs : List TxnRow) (removed : List String), Preserves Integrity (fun db => syncTxns db u i txs removed cur)

/-- R4 (no hijacking): linking an item id that already exists changes nothing. -/
@[req "store#R4"]
def R4 : Prop := ∀ (db : Db) (u i tok : String), (∃ x ∈ db.items, x.id = i) → linkItem db u i tok = db

/-- R5 (read isolation): every query's answer to a user depends only on that user's data. -/
@[req "store#R5"]
def R5 : Prop :=
  ReadIsolated restrict (fun u db => listItems db u) ∧
  ReadIsolated restrict (fun u db => listAccounts db u) ∧
  ReadIsolated restrict (fun u db => listTxns db u) ∧
  ReadIsolated restrict (fun u db => netWorth db u)

/-- R6a (write isolation, link): it never changes another user's data. -/
@[req "store#R6a"]
def R6a : Prop := ∀ (i tok : String), WriteIsolated restrict (fun u db => linkItem db u i tok)

/-- R6b (write isolation, unlink): it never changes another user's data. -/
@[req "store#R6b"]
def R6b : Prop := ∀ (i : String), WriteIsolated restrict (fun u db => unlinkItem db u i)

/-- R6c (write isolation, set status): it never changes another user's data. -/
@[req "store#R6c"]
def R6c : Prop := ∀ (i : String) (st : ItemStatus), WriteIsolated restrict (fun u db => setItemStatus db u i st)

/-- R6d (write isolation, put accounts): it never changes another user's data. -/
@[req "store#R6d"]
def R6d : Prop := ∀ (i : String) (fresh : List AccountRow), WriteIsolated restrict (fun u db => putAccounts db u i fresh)

/-- R6e (write isolation, sync): it never changes another user's data. -/
@[req "store#R6e"]
def R6e : Prop := ∀ (i cur : String) (txs : List TxnRow) (removed : List String), WriteIsolated restrict (fun u db => syncTxns db u i txs removed cur)

/-- The same database with every access token blanked. -/
def scrub (db : Db) : Db := { db with items := db.items.map fun i => { i with accessToken := "" } }

/-- R7 (secrets): no query's answer depends on the stored access tokens. -/
@[req "store#R7"]
def R7 : Prop := ∀ (db : Db) (u : String),
  listItems (scrub db) u = listItems db u ∧ listAccounts (scrub db) u = listAccounts db u ∧
  listTxns (scrub db) u = listTxns db u ∧ netWorth (scrub db) u = netWorth db u

/-- R8 (unlinking is complete): after unlinking, no item, account or transaction of that item
remains for the user. -/
@[req "store#R8"]
def R8 : Prop := ∀ (db : Db) (u i : String),
  let db' := unlinkItem db u i
  (∀ x ∈ db'.items, ¬ (x.id = i ∧ x.userId = u)) ∧ (∀ a ∈ db'.accounts, ¬ (a.itemId = i ∧ a.userId = u)) ∧
    (∀ t ∈ db'.txns, ¬ (t.itemId = i ∧ t.userId = u))

/-- R9 (authorisation of writes): putting accounts for an item the user does not own, or syncing
an item the user does not own as active, changes nothing. -/
@[req "store#R9"]
def R9 : Prop := ∀ (db : Db) (u i cur : String) (fresh : List AccountRow) (txs : List TxnRow)
    (removed : List String),
  ((¬ ∃ x ∈ db.items, x.id = i ∧ x.userId = u) → putAccounts db u i fresh = db) ∧
  ((¬ ∃ x ∈ db.items, x.id = i ∧ x.userId = u ∧ x.status = .active) → syncTxns db u i txs removed cur = db)

end Spec.Store

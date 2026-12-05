import PDD
import Gen.SQL.FindashTenant
/-!
# Spec: findash_tenant — the app's checked queries for many users (sql/findash_tenant)

Statements about the SQL text itself (its meaning in PDD.SQL, checked against SQLite by pdd-sql).
`restrict schema "user_id" u db` is the database with only `u`'s rows; `theirs … u db t` the rows of
table `t` that other users own. Proofs: `proofs/Proofs/FindashTenant.lean` (from PDD.Tenancy).
-/
open PDD.SQL PDD.SQL.Tenancy sql.findash_tenant

namespace Spec.FindashTenant

/-- T1: every query that reads returns what it returns on the user's own data. -/
@[req "findash_tenant#T1"]
def T1 : Prop := ∀ (db : DB) (user start «end» : Value),
  knownAccounts db user = knownAccounts (restrict schema "user_id" user db) user ∧
  shownAmount db user = shownAmount (restrict schema "user_id" user db) user ∧
  periodTxns db user start «end» = periodTxns (restrict schema "user_id" user db) user start «end»

/-- T2: no write changes another user's rows, in any table. -/
@[req "findash_tenant#T2"]
def T2 : Prop := ∀ (db db' : DB) (user : Value) (t : String),
  (∀ id acct date desc amt cat merch pend, upsertTxn db user id acct date desc amt cat merch pend = .ok db' →
    theirs schema "user_id" user db' t = theirs schema "user_id" user db t) ∧
  (∀ id, deleteTxn db user id = .ok db' → theirs schema "user_id" user db' t = theirs schema "user_id" user db t) ∧
  (∀ txn cat merch excl, ruleOverride db user txn cat merch excl = .ok db' →
    theirs schema "user_id" user db' t = theirs schema "user_id" user db t) ∧
  (∀ note txn, setNote db user note txn = .ok db' → theirs schema "user_id" user db' t = theirs schema "user_id" user db t)

/-- T3: adding or changing a transaction or an edit, or deleting a transaction, has the same outcome
for the user (the same error, or the same rows of theirs) as if no other user existed. -/
@[req "findash_tenant#T3"]
def T3 : Prop := ∀ (db : DB) (user : Value),
  (∀ id acct date desc amt cat merch pend, SameFor schema "user_id" user
    (upsertTxn db user id acct date desc amt cat merch pend)
    (upsertTxn (restrict schema "user_id" user db) user id acct date desc amt cat merch pend)) ∧
  (∀ id, SameFor schema "user_id" user (deleteTxn db user id) (deleteTxn (restrict schema "user_id" user db) user id)) ∧
  (∀ txn cat merch excl, SameFor schema "user_id" user (ruleOverride db user txn cat merch excl)
    (ruleOverride (restrict schema "user_id" user db) user txn cat merch excl))

end Spec.FindashTenant

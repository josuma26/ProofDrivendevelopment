import PDD
import Gen.TS.FindashCore
import Gen.TS.FindashCoreTesting
/-!
# Spec: findash_core — finance-dashboard core logic over its SQL queries

The code is TypeScript (`ts/findash_core/src/core.ts`, extracted by pdd-ts) calling the queries in
`sql/findash_core/queries.sql` through the generated port; `Queries.ofDB` gives the port its
meaning (PDD.SQL, checked against SQLite). So these are statements about the TypeScript code and
the SQL text together. Proofs: `proofs/Proofs/FindashCore.lean`.
-/
open PDD ts.findash_core

namespace Spec.FindashCore

/-- D1 (Q1, design/findash.md): after disconnecting a connection, no open account belongs to it. -/
@[req "findash_core#D1"]
def D1 : Prop := ∀ (db db' : PDD.SQL.DB) (item : String),
  PDD.Eff.run (disconnect sql.findash_core.Queries.ofDB item) db = .ok ((), db') →
    ∀ a ∈ sql.findash_core.openAccounts_t db', a.item_id ≠ some item

open PDD.SQL in
/-- D2 (Q3): applying rules never un-excludes a transaction — each override's `excluded` survives,
never smaller, on a row with the same txn_id. -/
@[req "findash_core#D2"]
def D2 : Prop := ∀ (db db' : DB) (ms : List RuleMatch),
  PDD.Eff.run (applyRules sql.findash_core.Queries.ofDB ms) db = .ok ((), db') →
    ∀ old ∈ rowsOf db "txn_overrides", ∀ v, getCol sql.findash_core.table_txn_overrides old "excluded" = .int v →
      ∃ new ∈ rowsOf db' "txn_overrides",
        getCol sql.findash_core.table_txn_overrides new "txn_id" = getCol sql.findash_core.table_txn_overrides old "txn_id" ∧
        ∃ v', getCol sql.findash_core.table_txn_overrides new "excluded" = .int v' ∧ v ≤ v'

open PDD.SQL in
/-- D3 (Q3): applying rules leaves every manual (non-rule) override exactly as it was. -/
@[req "findash_core#D3"]
def D3 : Prop := ∀ (db db' : DB) (ms : List RuleMatch),
  PDD.Eff.run (applyRules sql.findash_core.Queries.ofDB ms) db = .ok ((), db') →
    ∀ old ∈ rowsOf db "txn_overrides", getCol sql.findash_core.table_txn_overrides old "source" ≠ .text "rule" →
      old ∈ rowsOf db' "txn_overrides"

end Spec.FindashCore

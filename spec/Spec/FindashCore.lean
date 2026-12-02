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

end Spec.FindashCore

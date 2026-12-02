import PDD
import Gen.TS.FindashApp
import Gen.TS.FindashAppTesting
/-!
# Spec: findash_app — finance-dashboard's own core code (src/core)

Statements about the code that runs in maxly/finance-dashboard (extracted by pdd-ts from
`src/core/`, linked as ts/findash_app), not about a model. Proofs: `proofs/Proofs/FindashApp.lean`.
-/
open PDD ts.findash_app

namespace Spec.FindashApp

/-- A1 (Q1): closed accounts change none of the dashboard's totals or its allocation. -/
@[req "findash_app#A1"]
def A1 : Prop := ∀ accts : List Holdings, portfolio accts = portfolio (accts.filter fun a => !a.closed)

/-- A2 (Q7): allocation slices plus the offset add up exactly to assets. -/
@[req "findash_app#A2"]
def A2 : Prop := ∀ accts : List Holdings,
  ((portfolio accts).allocation.map (·.cents)).sum + (portfolio accts).allocationOffset = (portfolio accts).assets

/-- A3 (Q9): only connections owning an open brokerage/retirement account are refreshed. -/
@[req "findash_app#A3"]
def A3 : Prop := ∀ (ids : List String) (accts : List LinkedAccount), ∀ i ∈ investmentItemIds ids accts,
  ∃ a ∈ accts, a.itemId = some i ∧ a.closed = false ∧ (a.type = .brokerage ∨ a.type = .retirement)

end Spec.FindashApp

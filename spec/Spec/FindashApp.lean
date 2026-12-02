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

/-- S1 (Q2): a sync never loses a transaction of a known account. -/
@[req "findash_app#S1"]
def S1 : Prop := ∀ (known : List String) (added modified : List TxnRef) (removed : List String),
  ∀ t ∈ added, t.accountId ∈ known →
    t ∈ (planTxnChanges known added modified removed).upserts ∧
    (t.id ∉ removed → t.id ∉ (planTxnChanges known added modified removed).deletes)

/-- S2 (Q10, same sync): a posted charge takes over its pending charge's edits, which are not parked. -/
@[req "findash_app#S2"]
def S2 : Prop := ∀ (known : List String) (added modified : List TxnRef) (removed : List String),
  ∀ t ∈ added, t.accountId ∈ known → pendingOf t ≠ "" →
    ({ «from» := pendingOf t, «to» := t.id } : Carry) ∈ (planTxnChanges known added modified removed).carries ∧
    pendingOf t ∉ (planTxnChanges known added modified removed).parks

/-- S3 (Q10, later sync): a removed charge whose posted charge has not arrived keeps its edits (parked). -/
@[req "findash_app#S3"]
def S3 : Prop := ∀ (known : List String) (added modified : List TxnRef) (removed : List String),
  ∀ id ∈ removed, (∀ c ∈ (planTxnChanges known added modified removed).carries, c.«from» ≠ id) →
    id ∈ (planTxnChanges known added modified removed).parks

/-- R1 (Q3): manual edits win: rules leave a manual override as it is and add no tags. -/
@[req "findash_app#R1"]
def R1 : Prop := ∀ (rules : List RuleSpec) (t : TxnText) (o : Override), o.byRule = false →
  (runRules rules t (some o)).override = some o ∧ (runRules rules t (some o)).tags = []

/-- R2 (Q3): rules never un-exclude: `excluded` never decreases. -/
@[req "findash_app#R2"]
def R2 : Prop := ∀ (rules : List RuleSpec) (t : TxnText) (o o' : Override),
  (runRules rules t (some o)).override = some o' → o.excluded ≤ o'.excluded

/-- R3 (Q3): without edits, the result is excluded exactly when some matching rule excludes. -/
@[req "findash_app#R3"]
def R3 : Prop := ∀ (rules : List RuleSpec) (t : TxnText) (o : Override),
  (runRules rules t none).override = some o →
    (0 < o.excluded ↔ ∃ r ∈ rules, ruleMatches r t = true ∧ 0 < r.excluded)

end Spec.FindashApp

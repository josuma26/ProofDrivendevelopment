import PDD
import Gen.TS.Ledger
import Gen.TS.LedgerTesting
/-!
# Spec: ledger   (from design/ledger.md, requirements in design/ledger.reqs.md)

The code is TypeScript (`ts/ledger`), translated by pdd-ts to `Gen.TS.Ledger` (namespace
`ts.ledger`): plain total Lean functions over `Int`, `Bool`, `String`, `List` and structures, so
specs state equations and properties about them directly (no `Result` monad).
Statements only; proofs live in `proofs/Proofs/Ledger.lean`.
-/
open PDD ts.ledger

namespace Spec.Ledger

/-- R1 (definition): credit and loan accounts are liabilities; depository and investment accounts
are assets. -/
@[req "ledger#R1"]
def Liability (t : AccountType) : Prop := t = .credit ∨ t = .loan

instance : DecidablePred Liability := fun t => inferInstanceAs (Decidable (_ ∨ _))

/-- An account's contribution to net worth: its balance for an asset, minus it for a liability. -/
def signed (a : Account) : Int := if Liability a.type then -a.balanceCents else a.balanceCents

/-- R2 (net worth): net worth is the total balance of the asset accounts minus the total balance
of the liability accounts, i.e. the sum of the signed balances. -/
@[req "ledger#R2"]
def R2 : Prop := ∀ accounts : List Account, netWorthCents accounts = (accounts.map signed).sum

/-- R3 (additivity): the net worth of two sets of accounts together is the sum of their net
worths. -/
@[req "ledger#R3"]
def R3 : Prop := ∀ xs ys : List Account, netWorthCents (xs ++ ys) = netWorthCents xs + netWorthCents ys

/-- R4 (spending): spending in a category is the total amount of the posted (not pending)
transactions in that category whose amount is positive (money out). -/
@[req "ledger#R4"]
def R4 : Prop := ∀ (txns : List Txn) (category : String),
  spendingCents txns category =
    ((txns.filter fun t => decide (t.pending = false ∧ t.category = category ∧ 0 < t.amountCents)).map
      (·.amountCents)).sum

/-- R5 (spending is never negative). -/
@[req "ledger#R5"]
def R5 : Prop := ∀ (txns : List Txn) (category : String), 0 ≤ spendingCents txns category

/-- The ids a sync page mentions (added, modified, removed). -/
def pageIds (added modified : List Txn) (removed : List String) : List String :=
  added.map (·.id) ++ modified.map (·.id) ++ removed

/-- R12 (assumption): a page never mentions the same transaction id twice, neither twice in one
list nor in two lists. -/
@[req "ledger#R12"]
def PageOk (added modified : List Txn) (removed : List String) : Prop :=
  (pageIds added modified removed).Nodup

/-- R6 (sync, removed): after applying a page, no stored transaction has a removed id. -/
@[req "ledger#R6"]
def R6 : Prop := ∀ (cur added modified : List Txn) (removed : List String),
  ∀ t ∈ applySync cur added modified removed, t.id ∉ removed

/-- R7 (sync, page entries): every added or modified transaction whose id is not removed is
stored after applying the page. -/
@[req "ledger#R7"]
def R7 : Prop := ∀ (cur added modified : List Txn) (removed : List String),
  ∀ t ∈ added ++ modified, t.id ∉ removed → t ∈ applySync cur added modified removed

/-- R8 (sync, untouched): every stored transaction whose id the page does not mention stays
stored, unchanged. -/
@[req "ledger#R8"]
def R8 : Prop := ∀ (cur added modified : List Txn) (removed : List String),
  ∀ t ∈ cur, t.id ∉ pageIds added modified removed → t ∈ applySync cur added modified removed

/-- R9 (sync, nothing else): every transaction stored after applying a page comes from the page
(added or modified), or was stored before and its id is not mentioned by the page (so replaced
and removed versions are gone). -/
@[req "ledger#R9"]
def R9 : Prop := ∀ (cur added modified : List Txn) (removed : List String),
  ∀ t ∈ applySync cur added modified removed,
    t ∈ added ∨ t ∈ modified ∨ (t ∈ cur ∧ t.id ∉ pageIds added modified removed)

/-- R10 (sync, idempotent): applying the same page twice gives the same stored transactions as
applying it once (duplicate webhook deliveries are harmless). -/
@[req "ledger#R10"]
def R10 : Prop := ∀ (cur added modified : List Txn) (removed : List String),
  applySync (applySync cur added modified removed) added modified removed =
    applySync cur added modified removed

/-- R11 (sync, distinct ids): for a page satisfying R12, if the stored transactions have distinct
ids, they still have distinct ids after applying the page. -/
@[req "ledger#R11"]
def R11 : Prop := ∀ (cur added modified : List Txn) (removed : List String),
  PageOk added modified removed → (cur.map (·.id)).Nodup →
    ((applySync cur added modified removed).map (·.id)).Nodup

end Spec.Ledger

import PDD
import Gen.TS.Findash
import Gen.TS.FindashTesting
/-!
# Spec: findash   (design/findash.md = docs/system-design.md in maxly/finance-dashboard)

The rules Q1–Q10 stated about `ts.findash`, a model of the code on branch pdd/design-and-fixes
(b583405), and proven in `proofs/Proofs/Findash.lean`. On the model of c972b68 the same rules had
counterexamples, replayed on the real code (notes/findash-bugs.md). The harness checks
model ≡ code on random states. Control requirements (…ok) are kept as sanity checks.
-/
open PDD ts.findash

namespace Spec.Findash

/-- Q1: a closed account (its connection was disconnected) does not count in net worth (account
ids are distinct: they are the table's primary key). -/
@[req "findash#Q1"]
def Q1 : Prop := ∀ (accts : List Account) (bs : List Balance) (a : Account),
  (accts.map (·.id)).Nodup → a ∈ accts → a.closed = true →
    netWorth accts bs = netWorth (accts.filter (fun x => x.id ≠ a.id)) bs

/-- Q1b: disconnecting a connection closes every one of its accounts. -/
@[req "findash#Q1b"]
def Q1b : Prop := ∀ (accts : List Account) (i : String), ∀ a ∈ closeItem accts i, a.itemId = i → a.closed = true

/-- Q2: no transaction is lost: every added transaction of one of the connection's accounts (not
also removed or modified in the same sync) is stored. -/
@[req "findash#Q2"]
def Q2 : Prop := ∀ (st : Store) (linked : List String) (added modified : List Txn) (removed : List String)
    (cur : String),
  ∀ t ∈ added, t.accountId ∈ linked → t.id ∉ removed → (∀ m ∈ modified, m.id ≠ t.id) →
    t ∈ (applySync st linked added modified removed cur).txns

/-- Q3: a rule changes only what it sets: the transaction is excluded iff some matching rule
excludes it. -/
@[req "findash#Q3"]
def Q3 : Prop := ∀ rules : List Rule, (applyRules rules).excluded = rules.any (·.excluded)

/-- Q4: the amount counted for a split charge is never more than the charge, also after the bank
changes the amount (old charge `a`, share `s ≤ a`, new charge `b`, all money out). -/
@[req "findash#Q4"]
def Q4 : Prop := ∀ (id acc note c c' : String) (a b s : Int), 0 < a → 0 < s → s ≤ a → 0 < b →
    let st' := applySync ⟨[acc], [⟨id, acc, -a, false, ""⟩], [⟨id, note, s⟩], [], c⟩ [] [] [⟨id, acc, -b, false, ""⟩] [] c'
    ∀ t ∈ st'.txns, t.cents < 0 → t.cents ≤ shownCents t st'.edits

/-- Q7: the allocation slices plus the offset (negative class totals) add up to total assets. -/
@[req "findash#Q7"]
def Q7 : Prop := ∀ accts : List Cur, allocationTotal accts + allocationOffset accts = assets accts

/-- Q9: only connections that own an investment account are refreshed. -/
@[req "findash#Q9"]
def Q9 : Prop := ∀ (items : List Item) (accts : List Account), ∀ i ∈ investmentItems items accts,
  ∃ a ∈ accts, a.itemId = i.id ∧ (a.type = .brokerage ∨ a.type = .retirement)

/-- Q10: edits on a pending charge reach the posted charge, also when Plaid removes the pending
one in an earlier sync than it adds the posted one. -/
@[req "findash#Q10"]
def Q10 : Prop := ∀ (p posted : Txn) (note c : String),
  p.id ≠ "" → posted.accountId = p.accountId → posted.pendingId = p.id → posted.id ≠ p.id → p.pendingId = "" →
    p.pending = true →
    let st := applySync (applySync ⟨[p.accountId], [p], [⟨p.id, note, 0⟩], [], c⟩ [] [] [] [p.id] "c1") [] [posted] [] [] "c2"
    ∃ e ∈ st.edits, e.txnId = posted.id ∧ e.note = note

/-- Q10 control: in the same sync, the edits are carried. -/
@[req "findash#Q10ok"]
def Q10ok : Prop := ∀ (p posted : Txn) (note c : String),
  p.id ≠ "" → posted.accountId = p.accountId → posted.pendingId = p.id → posted.id ≠ p.id → p.pendingId = "" →
    let st := applySync ⟨[p.accountId], [p], [⟨p.id, note, 0⟩], [], c⟩ [] [posted] [] [p.id] "c1"
    ∃ e ∈ st.edits, e.txnId = posted.id ∧ e.note = note

end Spec.Findash

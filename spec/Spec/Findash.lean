import PDD
import Gen.TS.Findash
import Gen.TS.FindashTesting
/-!
# Spec: findash   (design/findash.md; requirements in design/findash.reqs.md)

The intended rules (Q1–Q10 of the review) stated about `ts.findash`, a model of the CURRENT code of
maxly/finance-dashboard (c972b68). A counterexample here is a bug in the model; the harness
(notes/findash-bugs.md) replays it on the real code. Control requirements (…ok) state behaviour the
current code is expected to get right, to show the model is not rigged.
-/
open PDD ts.findash

namespace Spec.Findash

/-- Q1: an account of a disconnected connection (its item is gone) does not count in net worth. -/
@[req "findash#Q1"]
def Q1 : Prop := ∀ (accts : List Account) (bs : List Balance) (items : List Item) (a : Account),
  a ∈ accts → a.itemId ≠ "" → (∀ i ∈ items, i.id ≠ a.itemId) →
    netWorth accts bs = netWorth (accts.filter (fun x => x.id ≠ a.id)) bs

/-- Q2: no transaction is lost: every added transaction (not also removed) is stored, or the
cursor does not move. -/
@[req "findash#Q2"]
def Q2 : Prop := ∀ (st : Store) (added modified : List Txn) (removed : List String) (cur : String),
  ∀ t ∈ added, t.id ∉ removed → (∀ m ∈ modified, m.id ≠ t.id) →
    t ∈ (applySync st added modified removed cur).txns ∨ (applySync st added modified removed cur).cursor = st.cursor

/-- Q2 control: transactions of a known account are never lost. -/
@[req "findash#Q2ok"]
def Q2ok : Prop := ∀ (st : Store) (added : List Txn) (cur : String),
  (added.map (·.id)).Nodup → ∀ t ∈ added, t.accountId ∈ st.accounts → t ∈ (applySync st added [] [] cur).txns

/-- Q3: a rule changes only what it sets: the transaction is excluded iff some matching rule
excludes it. -/
@[req "findash#Q3"]
def Q3 : Prop := ∀ rules : List Rule, (applyRules rules).excluded = rules.any (·.excluded)

/-- Q4: the amount counted for a split charge is never more than the charge, also after the bank
changes the amount (old charge `a`, share `s ≤ a`, new charge `b`, all money out). -/
@[req "findash#Q4"]
def Q4 : Prop := ∀ (id acc note c c' : String) (a b s : Int), 0 < a → 0 < s → s ≤ a → 0 < b →
    let st' := applySync ⟨[acc], [⟨id, acc, -a, ""⟩], [⟨id, note, s⟩], c⟩ [] [⟨id, acc, -b, ""⟩] [] c'
    ∀ t ∈ st'.txns, t.cents < 0 → t.cents ≤ shownCents t st'.edits

/-- Q7: the allocation adds up to total assets. -/
@[req "findash#Q7"]
def Q7 : Prop := ∀ accts : List Cur, allocationTotal accts = assets accts

/-- Q9: only connections that own an investment account are refreshed. -/
@[req "findash#Q9"]
def Q9 : Prop := ∀ (items : List Item) (accts : List Account), ∀ i ∈ investmentItems items accts,
  ∃ a ∈ accts, a.itemId = i.id ∧ (a.type = .brokerage ∨ a.type = .retirement)

/-- Q10: edits on a pending charge reach the posted charge, also when Plaid removes the pending
one in an earlier sync than it adds the posted one. -/
@[req "findash#Q10"]
def Q10 : Prop := ∀ (p posted : Txn) (note c : String),
  p.id ≠ "" → posted.accountId = p.accountId → posted.pendingId = p.id → posted.id ≠ p.id → p.pendingId = "" →
    let st := applySync (applySync ⟨[p.accountId], [p], [⟨p.id, note, 0⟩], c⟩ [] [] [p.id] "c1") [posted] [] [] "c2"
    ∃ e ∈ st.edits, e.txnId = posted.id ∧ e.note = note

/-- Q10 control: in the same sync, the edits are carried. -/
@[req "findash#Q10ok"]
def Q10ok : Prop := ∀ (p posted : Txn) (note c : String),
  p.id ≠ "" → posted.accountId = p.accountId → posted.pendingId = p.id → posted.id ≠ p.id → p.pendingId = "" →
    let st := applySync ⟨[p.accountId], [p], [⟨p.id, note, 0⟩], c⟩ [posted] [] [p.id] "c1"
    ∃ e ∈ st.edits, e.txnId = posted.id ∧ e.note = note

end Spec.Findash

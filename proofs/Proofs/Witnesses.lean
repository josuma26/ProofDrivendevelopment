import Proofs.FindashCore
import Proofs.FindashApp
import Proofs.Regexdemo
/-! Non-vacuity witnesses: for each spec whose premise is "the run succeeded" (untestable by the
falsifier), a concrete database where the premise holds and the conclusion does real work.
Checked on every build; a spec whose premise could never hold would make one of these fail. -/
open PDD PDD.SQL PDD.Eff

-- findash_core: D1 (disconnect closes the item's open account), D2/D3 (rules over a db with overrides)
namespace W1
open ts.findash_core sql.findash_core
def db0 : DB := [("plaid_items", [[.text "i", .text "Bank", .null]]), ("accounts", [[.text "a", .text "i", .text "depository", .int 0]]),
  ("transactions", [[.text "t1", .text "a", .int (-500), .text "Food", .int 0], [.text "t2", .text "a", .int (-300), .text "Fun", .int 0]]),
  ("txn_overrides", [[.text "t1", .text "Food", .int 1, .null, .text "rule"], [.text "t2", .text "Gifts", .int 0, .null, .text "manual"]]),
  ("budgets", [])]
#guard (openAccounts_t db0).any (·.item_id == some "i")              -- before: an open account of item i
#guard match run (disconnect Queries.ofDB "i") db0 with
  | .ok (_, db') => !(openAccounts_t db').any (·.item_id == some "i")  -- premise holds; conclusion non-trivial
  | .error _ => false
def ms : List RuleMatch := [⟨"t1", "Food", 0⟩, ⟨"t2", "Fun", 1⟩]
#guard match run (applyRules Queries.ofDB ms) db0 with
  | .ok (_, db') => (rowsOf db' "txn_overrides").contains [.text "t1", .text "Food", .int 1, .null, .text "rule"] &&   -- D2: still excluded
                    (rowsOf db' "txn_overrides").contains [.text "t2", .text "Gifts", .int 0, .null, .text "manual"]   -- D3: manual untouched
  | .error _ => false
end W1

-- findash_app: S4 (writes succeed and the added row exists), Q4 (a capped share)
namespace W2
open ts.findash_app sql.findash_app
def db0 : DB := [("accounts", [[.text "a", .text "Bank", .text "Chk", .text "checking", .null, .null]]),
  ("transactions", [[.text "t0", .text "a", .text "2026-01-01", .text "old", .int (-100), .null, .null, .int 0]]),
  ("txn_overrides", [[.text "t0", .null, .null, .int 0, .null, .text "manual", .int 500]])]
def t1 : TxnRef := ⟨"t1", "a", "2026-01-02", "Dinner", -1600, some "FOOD", none, 0, none⟩
#guard match run (do writeUpserts Queries.ofDB (planTxnChanges ["a"] [t1] [] ["t0"])
                     writeDeletes Queries.ofDB (planTxnChanges ["a"] [t1] [] ["t0"])) db0 with
  | .ok (_, db') => (rowsOf db' "transactions").any (fun r => getCol table_transactions r "id" == .text "t1") &&
                    !(rowsOf db' "transactions").any (fun r => getCol table_transactions r "id" == .text "t0")
  | .error _ => false
-- Q4: share 500 on a charge of 100 counts for 100 (capped), not 500
#guard (shownAmount_t db0).map (fun r => (r.amount_cents, r.original_cents)) == [(some (-100), -100)]
def db1 : DB := [db0[0]!, ("transactions", [[.text "t0", .text "a", .text "2026-01-01", .text "old", .int (-1000), .null, .null, .int 0]]), db0[2]!]
#guard (shownAmount_t db1).map (fun r => (r.amount_cents, r.original_cents)) == [(some (-500), -1000)]
end W2

-- regexdemo: both patterns accept real inputs
#guard ts.regexdemo.isPlainAmount " 12.50 "
#guard ts.regexdemo.isHexColor "#a1B2c3"
#guard !ts.regexdemo.isHexColor "#a1B2c"

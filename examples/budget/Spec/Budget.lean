import PDD
import Gen.TS.Budget
import Gen.TS.BudgetTesting
/-!
# Spec: budget   (from design/budget.md, requirements in design/budget.reqs.md)

Code: `ts/budget` (pdd-ts v1: loops, Option, guarded division, generics), namespace `ts.budget`;
it imports the ledger's `Txn`. Statements only; proofs live in `proofs/Proofs/Budget.lean`.
-/
open PDD ts.budget

namespace Spec.Budget

/-- R1 (spent): what was spent in a category is exactly the ledger's spending in it. -/
@[req "budget#R1"]
def R1 : Prop := ∀ (txns : List ts.ledger.Txn) (c : String), spentIn txns c = ts.ledger.spendingCents txns c

/-- R2 (percent used): with a positive limit, the percent is the spent amount as a whole
percentage of the limit rounded down (for a non-negative spent amount); with a limit that is not
positive there is none. -/
@[req "budget#R2"]
def R2 : Prop := ∀ spent limit : Int,
  (limit ≤ 0 → percentUsed spent limit = none) ∧
  (0 < limit → 0 ≤ spent → ∃ p, percentUsed spent limit = some p ∧
      p * limit ≤ spent * 100 ∧ spent * 100 < (p + 1) * limit)

/-- R3 (over): a budget's line is over exactly when what was spent reaches the limit and something
was spent. -/
@[req "budget#R3"]
def R3 : Prop := ∀ (txns : List ts.ledger.Txn) (b : Budget),
  (line txns b).status = .over ↔ b.limitCents ≤ spentIn txns b.category ∧ 0 < spentIn txns b.category

/-- R4 (near): a line is near exactly when it is not over, the limit is positive and at least 80%
of it is used. -/
@[req "budget#R4"]
def R4 : Prop := ∀ (txns : List ts.ledger.Txn) (b : Budget),
  (line txns b).status = .near ↔
    (line txns b).status ≠ .over ∧ 0 < b.limitCents ∧ 80 * b.limitCents ≤ 100 * spentIn txns b.category

/-- R5 (report lines): a line shows the budget's category and limit, the amount spent and the
percent used. -/
@[req "budget#R5"]
def R5 : Prop := ∀ (txns : List ts.ledger.Txn) (b : Budget),
  (line txns b).category = b.category ∧ (line txns b).limitCents = b.limitCents ∧
  (line txns b).spentCents = spentIn txns b.category ∧
  (line txns b).percent = percentUsed (spentIn txns b.category) b.limitCents

/-- R6 (remaining): the first budget for the category determines what remains; without one there
is nothing. -/
@[req "budget#R6"]
def R6 : Prop := ∀ (pre post : List Budget) (b : Budget) (txns : List ts.ledger.Txn) (c : String),
  (∀ x ∈ pre, x.category ≠ c) →
    remaining (pre ++ post) txns c = (if ∃ x ∈ post, x.category = c then remaining post txns c else none) ∧
    (b.category = c → remaining (pre ++ b :: post) txns c = some (b.limitCents - spentIn txns c))

/-- R7 (average): no average of no amounts; otherwise the total divided by the count, rounded
toward zero. -/
@[req "budget#R7"]
def R7 : Prop := averageCents [] = none ∧
  ∀ xs : List Int, xs ≠ [] → averageCents xs = some (Int.tdiv xs.sum xs.length)

end Spec.Budget

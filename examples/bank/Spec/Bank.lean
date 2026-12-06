import PDD
import Gen.ML.Bank
import Gen.ML.BankSql
import Gen.ML.BankTesting
/-!
# Spec: bank   (from design/bank.md, requirements in design/bank.reqs.md)

Code: `ocaml/bank` (OCaml, extracted by pdd-ml) using the queries of `sql/bank` through the
generated binding; `Bank_db.ofDB` is the binding's meaning on a PDD.SQL database (`Gen/ML/BankSql`).
So these are statements about the OCaml code running on the queries' proven SQL semantics.
-/
open PDD ml.bank

namespace Spec.Bank
open PDD.SQL

/-- The total of all balances, as SQL integers (no wrap-around). -/
def total (db : DB) : Int := ((sql.bank.allAccounts_t db).map (·.balance)).sum

/-- A1 (assumption): each operation runs in one transaction, so a failed operation keeps nothing:
the meaning of failure in `PDD.Eff` (a failed run has no final state). -/
@[req "bank#A1"]
def A1 : Prop := ∀ (m : PDD.Eff.M DB Unit) (db : DB) (e : String),
  PDD.Eff.run m db = .error e → ∀ r, PDD.Eff.run m db ≠ .ok r

/-- B1 (transfers keep the money). -/
@[req "bank#B1"]
def B1 : Prop := ∀ (db db' : DB) (src dst : String) (amount : ML.int),
  PDD.Eff.run (Bank.transfer Bank_db.ofDB src dst amount) db = .ok ((), db') → total db' = total db

/-- B2 (no transfer to the same account). -/
@[req "bank#B2"]
def B2 : Prop := ∀ (db : DB) (a : String) (amount : ML.int),
  PDD.Eff.run (Bank.transfer Bank_db.ofDB a a amount) db = .error "same account"

/-- B3 (amounts are positive). -/
@[req "bank#B3"]
def B3 : Prop := ∀ (db : DB) (a : String) (amount : ML.int), amount ≤ 0 →
  PDD.Eff.run (Bank.deposit Bank_db.ofDB a amount) db = .error "amount must be positive" ∧
  PDD.Eff.run (Bank.withdraw Bank_db.ofDB a amount) db = .error "amount must be positive"

/-- B4 (no overdraft). -/
@[req "bank#B4"]
def B4 : Prop := ∀ (db : DB) (a : String) (amount : ML.int) (r : sql.bank.balanceOf_Row),
  0 < amount → sql.bank.balanceOf_t db a = [r] → 0 ≤ r.balance → r.balance < amount.toInt →
  PDD.Eff.run (Bank.withdraw Bank_db.ofDB a amount) db = .error "insufficient funds"

/-- B5 (integers that do not fit are refused). -/
@[req "bank#B5"]
def B5 : Prop := ∀ (db : DB) (a : String) (amount : ML.int) (r : sql.bank.balanceOf_Row),
  0 < amount → sql.bank.balanceOf_t db a = [r] → ¬ (-(2 ^ 62) ≤ r.balance ∧ r.balance < 2 ^ 62) →
  PDD.Eff.run (Bank.deposit Bank_db.ofDB a amount) db = .error "integer out of range for an OCaml int" ∧
  PDD.Eff.run (Bank.withdraw Bank_db.ofDB a amount) db = .error "integer out of range for an OCaml int"

end Spec.Bank

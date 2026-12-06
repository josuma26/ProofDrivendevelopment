import Spec.Bank
/-!
# Proofs: bank   (statements in Spec/Bank.lean, from design/bank.md)

The OCaml code reads balances through the binding (`Bank_db.ofDB`): `balance_one` says what
`Bank.balance` does when the balance query returns one row (its balance, refused when it does not
fit in an OCaml int; the database unchanged); the rules follow from it and the code.
-/
open PDD PDD.SQL ml.bank

namespace Proofs.Bank

theorem balance_one (db : DB) (a : String) (r : sql.bank.balanceOf_Row) (h : sql.bank.balanceOf_t db a = [r]) :
    PDD.Eff.run (Bank.balance Bank_db.ofDB a) db =
      (if -(2 ^ 62) ≤ r.balance ∧ r.balance < 2 ^ 62 then .ok (ML.int.ofInt r.balance, db)
       else .error "integer out of range for an OCaml int") := by
  simp [Bank.balance, Bank_db.ofDB, Bank_db.ofSQL, sql.bank.Queries.ofDB, PDD.Eff.run, h, ML.int.ofSQL]
  split_ifs <;> rfl

theorem _root_.Spec.Bank.A1_proof : Spec.Bank.A1 := by
  intro m db e h r h'; rw [h] at h'; cases h'

theorem _root_.Spec.Bank.B2_proof : Spec.Bank.B2 := by
  intro db a amount
  simp [Bank.transfer, PDD.Eff.run]; rfl

theorem _root_.Spec.Bank.B3_proof : Spec.Bank.B3 := by
  intro db a amount h
  constructor <;> simp [Bank.deposit, Bank.withdraw, PDD.Eff.run, h] <;> rfl

theorem _root_.Spec.Bank.B4_proof : Spec.Bank.B4 := by
  intro db a amount r hpos hq h0 hlt
  have z : (0 : ML.int).toInt = 0 := by rw [ML.int.toInt_ofNat_of_lt 0 (by decide)]; rfl
  have hfit : -(2 ^ 62) ≤ r.balance ∧ r.balance < 2 ^ 62 := by
    have := ML.int.toInt_lt amount; constructor <;> omega
  have hb := balance_one db a r hq
  rw [if_pos hfit] at hb
  have hpos' : 0 < amount.toInt := by have := (ML.int.lt_def 0 amount).1 hpos; omega
  have hnp : ¬ amount ≤ 0 := fun h => by have := (ML.int.le_def amount 0).1 h; omega
  have hgt : amount > ML.int.ofInt r.balance := by
    show (ML.int.ofInt r.balance).toInt < amount.toInt
    rw [ML.int.toInt_ofInt_of_fits _ hfit]; exact hlt
  simp only [Bank.withdraw, PDD.Eff.run_bind, hnp, if_false, PDD.Eff.run_pure, hb, hgt, if_true]
  rfl

theorem _root_.Spec.Bank.B5_proof : Spec.Bank.B5 := by
  intro db a amount r hpos hq hout
  have hb := balance_one db a r hq
  rw [if_neg hout] at hb
  have hpos' : 0 < amount.toInt := by
    have := (ML.int.lt_def 0 amount).1 hpos
    rw [ML.int.toInt_ofNat_of_lt 0 (by decide)] at this; exact_mod_cast this
  have hnp : ¬ amount ≤ 0 := fun h => by
    have := (ML.int.le_def amount 0).1 h
    rw [ML.int.toInt_ofNat_of_lt 0 (by decide)] at this; push_cast at this; omega
  constructor <;> simp only [Bank.deposit, Bank.withdraw, PDD.Eff.run_bind, hnp, if_false, PDD.Eff.run_pure, hb] <;> rfl

end Proofs.Bank

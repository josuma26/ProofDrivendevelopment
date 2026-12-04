import Spec.Budget
import Proofs.Ledger
/-! Proofs for `Spec.Budget` (code: `ts/budget`, extracted by pdd-ts v1 to `Gen.TS.Budget`). -/

namespace Proofs.Budget
open PDD ts.budget Spec.Budget

/-! ## Spent (R1): the loop equals the ledger's filter/reduce -/

theorem foldl_if {α : Type} (p : α → Bool) (f : α → Int) (c : Int) (xs : List α) :
    xs.foldl (fun s t => if p t then s + f t else s) c = (xs.filter p).foldl (fun s t => s + f t) c := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [List.filter_cons, h, ih]

theorem _root_.Spec.Budget.R1_proof : Spec.Budget.R1 := by
  intro txns c
  simp only [spentIn, ts.ledger.spendingCents]
  exact foldl_if _ _ 0 txns

theorem spent_nonneg (txns : List ts.ledger.Txn) (c : String) : 0 ≤ spentIn txns c := by
  rw [R1_proof]; exact Spec.Ledger.R5_proof txns c

/-! ## Percent (R2) -/

theorem percent_pos {spent limit : Int} (hl : 0 < limit) (hs : 0 ≤ spent) :
    percentUsed spent limit = some (spent * 100 / limit) := by
  have : ¬ limit ≤ 0 := by omega
  simp [percentUsed, this, Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ spent * 100)]

theorem _root_.Spec.Budget.R2_proof : Spec.Budget.R2 := by
  intro spent limit
  refine ⟨fun h => by simp [percentUsed, h], fun hl hs => ⟨spent * 100 / limit, percent_pos hl hs, ?_, ?_⟩⟩
  · exact (Int.le_ediv_iff_mul_le hl).mp le_rfl
  · by_contra h
    have := (Int.le_ediv_iff_mul_le hl).mpr (not_lt.mp h)
    omega

/-! ## Status (R3, R4, R5) -/

/-- The status, as a function of spent and limit. -/
theorem status_eq (txns : List ts.ledger.Txn) (b : Budget) :
    (line txns b).status =
      (if b.limitCents ≤ 0 then (if 0 < spentIn txns b.category then .over else .under)
       else if b.limitCents ≤ spentIn txns b.category then .over
       else if 80 * b.limitCents ≤ 100 * spentIn txns b.category then .near else .under) := by
  have hs := spent_nonneg txns b.category
  by_cases hl : b.limitCents ≤ 0
  · have : percentUsed (spentIn txns b.category) b.limitCents = none := by simp [percentUsed, hl]
    simp only [line, this, hl, if_true]
    by_cases h : 0 < spentIn txns b.category <;> simp [h]
  · have hl' : 0 < b.limitCents := by omega
    simp only [line, percent_pos hl' hs, hl, if_false]
    have h100 : (100 : Int) ≤ spentIn txns b.category * 100 / b.limitCents ↔ b.limitCents ≤ spentIn txns b.category := by
      rw [Int.le_ediv_iff_mul_le hl']; omega
    have h80 : (80 : Int) ≤ spentIn txns b.category * 100 / b.limitCents ↔ 80 * b.limitCents ≤ 100 * spentIn txns b.category := by
      rw [Int.le_ediv_iff_mul_le hl']; constructor <;> intro h <;> linarith
    by_cases ho : b.limitCents ≤ spentIn txns b.category
    · simp [ho, h100.mpr ho]
    · have : ¬ (100 : Int) ≤ spentIn txns b.category * 100 / b.limitCents := fun h => ho (h100.mp h)
      by_cases hn : 80 * b.limitCents ≤ 100 * spentIn txns b.category
      · simp [ho, this, hn, h80.mpr hn]
      · have : ¬ (80 : Int) ≤ spentIn txns b.category * 100 / b.limitCents := fun h => hn (h80.mp h)
        simp [ho, hn, *]

theorem _root_.Spec.Budget.R3_proof : Spec.Budget.R3 := by
  intro txns b
  have hs := spent_nonneg txns b.category
  rw [status_eq]
  by_cases hl : b.limitCents ≤ 0
  · by_cases h : 0 < spentIn txns b.category <;> simp [hl, h] <;> omega
  · by_cases ho : b.limitCents ≤ spentIn txns b.category
    · simp [hl, ho]; omega
    · by_cases hn : 80 * b.limitCents ≤ 100 * spentIn txns b.category <;> simp [hl, ho, hn]

theorem _root_.Spec.Budget.R4_proof : Spec.Budget.R4 := by
  intro txns b
  rw [status_eq]
  by_cases hl : b.limitCents ≤ 0
  · by_cases h : 0 < spentIn txns b.category <;> simp [hl, h] <;> omega
  · by_cases ho : b.limitCents ≤ spentIn txns b.category
    · simp [hl, ho]
    · by_cases hn : 80 * b.limitCents ≤ 100 * spentIn txns b.category <;> simp [hl, ho, hn] <;> omega

theorem _root_.Spec.Budget.R5_proof : Spec.Budget.R5 := by
  intro txns b
  simp [line]

/-! ## Remaining (R6) -/

theorem find_append {pre post : List Budget} {c : String} (h : ∀ x ∈ pre, x.category ≠ c) :
    (pre ++ post).find? (fun b => b.category == c) = post.find? (fun b => b.category == c) := by
  induction pre with
  | nil => rfl
  | cons x xs ih =>
    have hx : (x.category == c) = false := by simpa using h x (by simp)
    simp [List.find?_cons, hx, ih (fun y hy => h y (by simp [hy]))]

theorem _root_.Spec.Budget.R6_proof : Spec.Budget.R6 := by
  intro pre post b txns c h
  constructor
  · simp only [remaining, findBudget, find_append h]
    by_cases hx : ∃ x ∈ post, x.category = c
    · simp [hx]
    · have : post.find? (fun b => b.category == c) = none := by
        rw [List.find?_eq_none]; intro x hx'; simpa using fun h => hx ⟨x, hx', h⟩
      simp [hx, this]
  · intro hb
    simp [remaining, findBudget, find_append h, List.find?_cons, hb]

/-! ## Average (R7) -/

theorem foldl_sum_count (xs : List Int) (s n : Int) :
    xs.foldl (fun (acc : Int × Int) x => (acc.1 + x, acc.2 + 1)) (s, n) = (s + xs.sum, n + xs.length) := by
  induction xs generalizing s n with
  | nil => simp
  | cons x xs ih => simp [ih]; constructor <;> ring

theorem _root_.Spec.Budget.R7_proof : Spec.Budget.R7 := by
  refine ⟨rfl, fun xs hne => ?_⟩
  have hlen : (xs.length : Int) ≠ 0 := by
    have : 0 < xs.length := List.length_pos_iff.mpr hne
    omega
  have key := foldl_sum_count xs 0 0
  simp only [zero_add] at key
  unfold averageCents
  simp only []
  rw [show (List.foldl (fun x x_1 => match x with | (sum, n) => (sum + x_1, n + 1)) ((0 : Int), (0 : Int)) xs) =
      (xs.sum, (xs.length : Int)) from by rw [← key]]
  simp [hne]

end Proofs.Budget

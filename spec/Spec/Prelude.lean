import PDD
import Gen.TS.Prelude
import Gen.TS.PreludeTesting
/-!
# Spec: prelude (dates)   (design/prelude.md)
Statements about `ts.prelude`, the pdd-ts dates prelude. Proofs: `proofs/Proofs/Prelude.lean`.
-/
open PDD ts.prelude

namespace Spec.Prelude

/-- P1: floor division: for b > 0, b·q ≤ a < b·(q + 1). -/
@[req "prelude#P1"]
def P1 : Prop := ∀ a b : Int, 0 < b → b * floorDiv a b ≤ a ∧ a < b * (floorDiv a b + 1)

/-- P2: the floor remainder is in [0, b). -/
@[req "prelude#P2"]
def P2 : Prop := ∀ a b : Int, 0 < b → 0 ≤ floorMod a b ∧ floorMod a b < b

/-- P3: day number → date → day number is the identity. -/
@[req "prelude#P3"]
def P3 : Prop := ∀ t : LocalDate, fromYmd (toYmd t) = t

/-- P4: a valid date → day number → date is the identity. -/
@[req "prelude#P4"]
def P4 : Prop := ∀ v : Ymd, isValidYmd v = true → toYmd (fromYmd v) = v

/-- P5: weekdays are 0 (Sunday) … 6 (Saturday). -/
@[req "prelude#P5"]
def P5 : Prop := ∀ t : LocalDate, 0 ≤ dayOfWeek t ∧ dayOfWeek t < 7

/-- P6: adding days composes. -/
@[req "prelude#P6"]
def P6 : Prop := ∀ (t : LocalDate) (a b : Int), addDays (addDays t a) b = addDays t (a + b)

/-- P7: the local date is monotone in the instant (same offset). -/
@[req "prelude#P7"]
def P7 : Prop := ∀ (x y : Instant) (off : Int), x.ms ≤ y.ms → (localDate x off).day ≤ (localDate y off).day

end Spec.Prelude

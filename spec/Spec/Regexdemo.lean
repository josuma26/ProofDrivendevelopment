import PDD
import Gen.TS.Regexdemo
import Gen.TS.RegexdemoTesting
/-! # Spec: regexdemo (design/regexdemo.md). Proofs: proofs/Proofs/Regexdemo.lean. -/
open PDD ts.regexdemo

namespace Spec.Regexdemo

/-- R1: anything accepted as a plain amount is (after trimming) only digits and dots. -/
@[req "regexdemo#R1"]
def R1 : Prop := ∀ s : String, isPlainAmount s = true →
  ∀ c ∈ (PDD.Str.trim s).toList, ('0' ≤ c ∧ c ≤ '9') ∨ c = '.'

/-- R2: a colour is exactly seven characters long. -/
@[req "regexdemo#R2"]
def R2 : Prop := ∀ s : String, isHexColor s = true → s.length = 7

end Spec.Regexdemo

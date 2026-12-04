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

/-- R2: a colour is `#` followed by exactly six hexadecimal digits. -/
@[req "regexdemo#R2"]
def R2 : Prop := ∀ s : String, isHexColor s = true →
  ∃ rest : List Char, s.toList = '#' :: rest ∧ rest.length = 6 ∧
    ∀ c ∈ rest, ('0' ≤ c ∧ c ≤ '9') ∨ ('a' ≤ c ∧ c ≤ 'f') ∨ ('A' ≤ c ∧ c ≤ 'F')

end Spec.Regexdemo

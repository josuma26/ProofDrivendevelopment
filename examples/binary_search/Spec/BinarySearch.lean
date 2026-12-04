import PDD
import Gen.BinarySearch
/-!
# Spec: binary_search   (from design/binary_search.md, requirements in design/binary_search.reqs.md)

Abstract model: a slice is its `List U32` (`a.val`); elements are compared by `.val : ℕ`.
Statements only; proofs live in `proofs/Proofs/BinarySearch.lean`.
-/
open Aeneas Aeneas.Std

namespace Spec.BinarySearch

/-- R1 (assumption): the list is sorted in non-decreasing order: every element is ≤ every
element after it. Duplicates are allowed. -/
@[req "binary_search#R1"]
def Sorted (a : Slice U32) : Prop :=
  a.val.Pairwise (fun x y => x.val ≤ y.val)

/-- R2: if the list is sorted and contains the target, `binary_search` does not panic and
returns `Some i`, where the element at position `i` equals the target. -/
@[req "binary_search#R2"]
def R2 : Prop :=
  ∀ (a : Slice U32) (target : U32), Sorted a → target ∈ a.val →
    binary_search.binary_search a target ⦃ r =>
      ∃ i : Usize, r = some i ∧ a.val[i.val]? = some target ⦄

/-- R4: if the list is sorted and does not contain the target, `binary_search` does not panic
and returns `None`. -/
@[req "binary_search#R4"]
def R4 : Prop :=
  ∀ (a : Slice U32) (target : U32), Sorted a → target ∉ a.val →
    binary_search.binary_search a target ⦃ r => r = none ⦄

end Spec.BinarySearch

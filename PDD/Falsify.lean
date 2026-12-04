import Aeneas
import Plausible
import PDD.JsMap
/-!
# PDD.Falsify — break-it-first testing of specs on extracted code

Makes spec statements *executable* so `plausible` can search for counterexamples before any
proof is attempted (see lean-prover skill, "Falsify first"; run via `tools/pdd falsify`).

* `Decidable (m ⦃ p ⦄)` for `m : Result α`: run the code (through `Result.match`), check `p`.
  Panics (`fail`) and divergence markers make the triple false → reported as counterexample.
  Genuine non-termination hangs evaluation; `tools/pdd falsify` turns that into a timeout.
* Random generators / shrinkers for Aeneas scalars and slices. Values are deliberately *small*
  (biased to 0‥15) so that duplicates, hits/misses and edge cases (0, empty) are frequent.
-/
namespace PDD.Falsify
open Aeneas Aeneas.Std Aeneas.Data.ListN Plausible

instance decSpec {α : Type} (m : Result α) (p : α → Prop) [DecidablePred p] :
    Decidable (WP.spec m p) :=
  match h : m.match with
  | .ok v => decidable_of_iff (p v) (by rw [Result.match.isOk.mp h, WP.spec_ok])
  | .vis e k => isFalse (by rw [Result.match.isVis.mp h, WP.spec_vis]; exact id)
  | .div => isFalse (by rw [Result.match.isDiv.mp h, WP.spec_div]; exact id)

/-- `∀ x, o = some x → P x` only constrains the (at most one) value in `o`: decidable. -/
instance decForallOptEq {α : Type} (o : Option α) (P : α → Prop) [DecidablePred P] :
    Decidable (∀ x, o = some x → P x) :=
  match o with
  | none => isTrue (by simp)
  | some v => decidable_of_iff (P v) (by simp)

/-- Small-biased scalar generator: mostly 0‥15, sometimes anywhere in range (edge: max). -/
def genU (ty : UScalarTy) : Gen (UScalar ty) := do
  let k ← Gen.chooseNat
  let n ← match k % 8 with
    | 0 => pure (UScalar.max ty)                 -- boundary
    | 1 => Gen.choose Nat 0 (UScalar.max ty) (by omega)  |>.map (·.1)
    | _ => Gen.choose Nat 0 15 (by omega) |>.map (·.1)
  pure ⟨BitVec.ofNat _ n⟩

instance (ty : UScalarTy) : Shrinkable (UScalar ty) where
  shrink x := (Shrinkable.shrink x.val).map fun n => ⟨BitVec.ofNat _ n⟩

instance (ty : UScalarTy) : Repr (UScalar ty) := ⟨fun x _ => repr x.val⟩

instance (ty : UScalarTy) : Arbitrary (UScalar ty) := ⟨genU ty⟩

/-- `∀ v, m = ok v → P v` ("if `m` returns `v`, then …"; partial correctness) only constrains
the result of running `m`: decidable. Panics/divergence make it vacuously true. -/
instance decForallResEq {α : Type} (m : Result α) (P : α → Prop) [DecidablePred P] :
    Decidable (∀ v, m = .ok v → P v) :=
  match h : m.match with
  | .ok v => decidable_of_iff (P v) (by rw [Result.match.isOk.mp h]; simp)
  | .vis e k => isTrue (by rw [Result.match.isVis.mp h]; intro v hv; exact absurd hv.symm ok_not_vis)
  | .div => isTrue (by rw [Result.match.isDiv.mp h]; intro v hv; exact absurd hv.symm ok_not_div)

/-- Signed scalars: same small bias as `genU`, both signs, sometimes min/max. -/
def genI (ty : IScalarTy) : Gen (IScalar ty) := do
  let k ← Gen.chooseNat
  let z : Int ← match k % 8 with
    | 0 => pure (if k % 16 == 0 then IScalar.min ty else IScalar.max ty)
    | _ => do let n ← Gen.choose Nat 0 15 (by omega); pure (if k % 3 == 0 then -(n.1 : Int) else n.1)
  pure ⟨BitVec.ofInt _ z⟩

instance (ty : IScalarTy) : Shrinkable (IScalar ty) where
  shrink x := (Shrinkable.shrink x.val).map fun z => ⟨BitVec.ofInt _ z⟩

instance (priority := high) (ty : IScalarTy) : Repr (IScalar ty) := ⟨fun x _ => repr x.val⟩

instance (ty : IScalarTy) : Arbitrary (IScalar ty) := ⟨genI ty⟩

instance {α} [Repr α] : Repr (alloc.vec.Vec α) := ⟨fun v _ => repr v.val⟩

/-- Build a slice from a (short) list. -/
def sliceOfList {α} (l : List α) : Slice α :=
  if h : l.length ≤ Usize.max then ⟨l.length, ListN.fromList l, h⟩
  else ⟨0, ListN.fromList [], by simp⟩

instance {α} [Repr α] : Repr (Slice α) := ⟨fun s _ => repr s.val⟩

instance {α} [Shrinkable α] : Shrinkable (Slice α) where
  shrink s := (Shrinkable.shrink s.val).map sliceOfList

instance {α} [Arbitrary α] : Arbitrary (Slice α) where
  arbitrary := sliceOfList <$> Gen.listOf Arbitrary.arbitrary

/-! JS Map / Set values: random entries, made valid by building them the way JS does (ofList). -/
instance {κ ν} [Shrinkable κ] [Shrinkable ν] : Shrinkable (PDD.JsMap κ ν) where
  shrink m := (Shrinkable.shrink m.entries).map (⟨·⟩)
instance {κ ν} [BEq κ] [Arbitrary κ] [Arbitrary ν] : Arbitrary (PDD.JsMap κ ν) where
  arbitrary := do let xs ← Arbitrary.arbitrary; pure (PDD.JsMap.ofList xs)
instance {α} [Shrinkable α] : Shrinkable (PDD.JsSet α) where
  shrink s := (Shrinkable.shrink s.elems).map (⟨·⟩)
instance {α} [BEq α] [Arbitrary α] : Arbitrary (PDD.JsSet α) where
  arbitrary := do let xs ← Arbitrary.arbitrary; pure (PDD.JsSet.ofList xs)

/-! Phase 1 generators: small values only (0‥15). A timeout here is a real divergence signal;
in phase 2 (default instances, with boundary/full-range values) a timeout may just mean an
expensive precondition (e.g. computing `n!` for huge `n`). -/
namespace Small
scoped instance (priority := high) smallU (ty : UScalarTy) : Arbitrary (UScalar ty) :=
  ⟨(Gen.choose Nat 0 15 (by omega)).map fun n => ⟨BitVec.ofNat _ n.1⟩⟩
scoped instance (priority := high) smallI (ty : IScalarTy) : Arbitrary (IScalar ty) :=
  ⟨(Gen.choose Nat 0 30 (by omega)).map fun n => ⟨BitVec.ofInt _ ((n.1 : Int) - 15)⟩⟩
end Small

/-! Data generators for code from value-oriented languages (pdd-ts): exact integers biased to
small values (cents), and strings from a small pool so ids/categories collide often (otherwise
"removed id hits a transaction" would almost never be tested). Opened by the generated
`Gen.TS.<Pkg>Testing` modules before deriving `Arbitrary`, and by falsify for TS docs. -/
namespace Data
def strPool : List String := ["", "a", "b", "c", "acc-1", "acc-2", "food", "rent"]
scoped instance (priority := high) smallInt : Arbitrary Int :=
  ⟨do let k ← Gen.chooseNat
      match k % 10 with
      | 0 => pure ((2 : Int) ^ 70 + k)               -- beyond 64 bits: bigint is exact
      | 1 => pure (-((2 : Int) ^ 70) - k)
      | _ => (Gen.choose Nat 0 40 (by omega)).map fun n => (n.1 : Int) - 20⟩
scoped instance (priority := high) smallString : Arbitrary String :=
  ⟨(Gen.choose Nat 0 (strPool.length - 1) (by decide)).map fun n => strPool.getD n.1 ""⟩
end Data

end PDD.Falsify

import PDD.OCaml
import PDD.Falsify
/-!
# PDD.OCamlTesting — random OCaml values for falsifying specs about pdd-ml code

`ML.int` values are mostly small (so equalities and comparisons are often true) and sometimes at
the 63-bit edges, where arithmetic wraps. Strings come from `PDD.Falsify.Data`'s small pool, so
names collide (a variable is often in scope). The generated `Gen.ML.<Pkg>Testing` modules derive
`Arbitrary` for the package's types on top of these.
-/
open Plausible

namespace ML

instance : Arbitrary ML.int :=
  ⟨do let k ← Gen.chooseNat
      match k % 12 with
      | 0 => pure (int.max_int - int.ofInt (k % 3))
      | 1 => pure (int.min_int + int.ofInt (k % 3))
      | _ => (Gen.choose Nat 0 40 (by omega)).map fun n => int.ofInt ((n.1 : Int) - 20)⟩
instance : Shrinkable ML.int := ⟨fun _ => []⟩

instance {α ε : Type} [Arbitrary α] [Arbitrary ε] : Arbitrary (result α ε) :=
  ⟨do if (← Gen.chooseNat) % 2 = 0 then return .Ok (← Arbitrary.arbitrary) else return .Error (← Arbitrary.arbitrary)⟩
instance {α ε : Type} : Shrinkable (result α ε) := ⟨fun _ => []⟩

end ML

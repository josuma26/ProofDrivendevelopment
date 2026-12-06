import PDD
import PDD.LTS
import PDD.LTSExec
import Gen.ML.Elevator
import Gen.ML.ElevatorTesting
/-!
# Spec: elevator   (from design/elevator.md, requirements in design/elevator.reqs.md)

Code: `ocaml/elevator` (OCaml actor, extracted by pdd-ml). `Elevator.system` is generated from
the code's `init`, `step` and `msgs` (`system_init`, `system_step` read it off the code), so these
are statements about every run of the OCaml controller. Proofs live in `Proofs/Elevator.lean`.
-/
open PDD ml.elevator

namespace Spec.Elevator
open Elevator

/-- S1 (door): in every reachable state, an open door means the car is stopped. -/
@[req "elevator#S1"]
def S1 : Prop := Elevator.exec.toLTS.Invariant fun s => s.door = door.Open → s.moving = false

/-- S2 (in the building): in every reachable state the car is at a floor between 0 and 3. -/
@[req "elevator#S2"]
def S2 : Prop := Elevator.exec.toLTS.Invariant fun s => (0 : ML.int) ≤ s.floor ∧ s.floor ≤ (3 : ML.int)

/-- S3 (never stuck): every reachable state accepts some message. -/
@[req "elevator#S3"]
def S3 : Prop := Elevator.exec.toLTS.DeadlockFree fun _ => False

end Spec.Elevator

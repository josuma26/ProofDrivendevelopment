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

/-- The building's promises (design: Liveness): an open door is eventually closed (weak fairness of
the close button: it stays possible while the door is open), and a tick that keeps becoming
possible is eventually sent (strong fairness: opening the door disables ticks, so weak fairness
would not do; `#pdd_explore` finds the open/close loop that starves the car under it). -/
def fairness : Fairness msg :=
  { weak := [fun m => m == msg.Close_door], strong := [fun m => m == msg.Tick] }

/-- L1 (a call is answered): under `fairness`, a car with target `f` eventually stands at `f` with
its door open and no target. (Paired with S3: the controller never gets stuck.) -/
@[req "elevator#L1"]
def L1 : Prop := ∀ f : ML.int, Elevator.exec.toLTS.LeadsTo fairness (fun s => s.target = some f)
  (fun s => s.floor = f ∧ s.door = door.Open ∧ s.target = none)

end Spec.Elevator

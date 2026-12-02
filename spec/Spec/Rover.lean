import PDD
import PDD.LTS
import PDD.LTSExec
import PDD.Live
import Spec.Cmdlink
import Gen.Rover.Funs
/-!
# Spec: rover   (from design/rover.md, requirements in design/rover.reqs.md)

Builds on the verified command link (`Spec.Cmdlink`: messages, gate, controller step, attacker)
and the fixed-point matrix library (through the extracted `kinematics.advance`).
* **Code level**: planner, supervisor, kinematics/motor and the whole control `cycle` compute
  their models (`desiredModel`, `limitModel`, `advanceModel`, `cycleModel`).
* **System level**: `roverSystem C K cfg h` = the command-link system (operator, attacker, E-stop)
  plus the control cycle, a static obstacle at distance `dist` ahead and the 2D position. The
  safety sentences of the doc are invariants of it, for every queue capacity `C`, operator budget
  `K`, configuration `cfg` (satisfying R3) and heading `h` (a unit vector in fixed point).
Statements only; proofs live in `proofs/Proofs/Rover.lean`.
-/
open Aeneas Aeneas.Std PDD Spec.Cmdlink

namespace Spec.Rover

/-! ## Configuration and models -/

/-- Configuration (raw fixed-point values; speeds in metres per control cycle). -/
structure Cfg where
  vmax : ℕ
  vslow : ℤ
  dstop : ℤ
  dslow : ℤ
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- R3 (assumption): the configuration margins: `0 ≤ V_slow ≤ V_max`, `V_slow < D_stop ≤ D_slow`
and `V_max < D_slow`. -/
@[req "rover#R3"]
def CfgOk (c : Cfg) : Prop :=
  0 ≤ c.vslow ∧ c.vslow ≤ c.vmax ∧ c.vslow < c.dstop ∧ c.dstop ≤ c.dslow ∧ (c.vmax : ℤ) < c.dslow

instance (c : Cfg) : Decidable (CfgOk c) := by unfold CfgOk; infer_instance

/-- R4 (assumption): the heading is a unit vector in fixed point: both components lie in
`[-1, 1]`, i.e. raw values in `[-65536, 65536]`. -/
@[req "rover#R4"]
def HeadingOk (h : ℤ × ℤ) : Prop := -65536 ≤ h.1 ∧ h.1 ≤ 65536 ∧ -65536 ≤ h.2 ∧ h.2 ≤ 65536

instance (h : ℤ × ℤ) : Decidable (HeadingOk h) := by unfold HeadingOk; infer_instance

/-- Planner model: the commanded speed, or 0 if negative. -/
def desiredModel (v : ℤ) : ℤ := max v 0

/-- Supervisor model: 0 if stopped or closer than `D_stop`; otherwise the desired speed, capped
at `V_slow` closer than `D_slow` and at `V_max` elsewhere. -/
def limitModel (c : Cfg) (stopped : Bool) (desired d : ℤ) : ℤ :=
  if stopped = true ∨ d < c.dstop then 0
  else min desired (if d < c.dslow then c.vslow else c.vmax)

/-- Kinematics model: each coordinate moves by `⌊h_i · speed / 2¹⁶⌋` (the fixed-point product
of heading and speed, rounded down once). -/
def advanceModel (p h : ℤ × ℤ) (speed : ℤ) : ℤ × ℤ :=
  (p.1 + h.1 * speed / 65536, p.2 + h.2 * speed / 65536)

/-- R5 (definition): the planner passes the commanded speed through, or 0 if it is negative;
the supervisor commands 0 if the rover is stopped or the distance ahead is below `D_stop`, else
the desired speed capped at `V_slow` below `D_slow` and at `V_max` otherwise; kinematics moves
each coordinate by the heading component times the speed (fixed-point, rounded down). -/
@[req "rover#R5"]
def R5 : Prop :=
  (∀ v, desiredModel v = max v 0) ∧
  (∀ c st des d, limitModel c st des d =
    if st = true ∨ d < c.dstop then 0 else min des (if d < c.dslow then c.vslow else c.vmax)) ∧
  (∀ p h s, advanceModel p h s = (p.1 + h.1 * s / 65536, p.2 + h.2 * s / 65536))

/-! ## Code level -/

def absLim (l : rover.supervisor.Limits) : Cfg :=
  ⟨l.v_max.val.toNat, l.v_slow.val, l.d_stop.val, l.d_slow.val⟩

/-- A well-formed Rust limits record: its values satisfy R3 (and `v_max ≥ 0`). -/
def LimOk (l : rover.supervisor.Limits) : Prop := 0 ≤ l.v_max.val ∧ CfgOk (absLim l)

instance (l : rover.supervisor.Limits) : Decidable (LimOk l) := by unfold LimOk; infer_instance

/-- A 2-entry slice read as a 2D point/vector. -/
def vec2 (a : List I64) : ℤ × ℤ := ((a.getD 0 0#i64).val, (a.getD 1 0#i64).val)

/-- R6: the planner never panics and returns `max commanded 0`. -/
@[req "rover#R6"]
def R6 : Prop := ∀ v, rover.planner.desired v ⦃ r => r.val = desiredModel v.val ⦄

/-- R7: the supervisor's speed decision never panics (for a well-formed configuration) and
computes `limitModel`. -/
@[req "rover#R7"]
def R7 : Prop :=
  ∀ lim st des d, LimOk lim →
    rover.supervisor.limit lim st des d ⦃ r => r.val = limitModel (absLim lim) st des.val d.val ⦄

/-- R8: moving a 2D position along a unit heading by a non-negative speed (`kinematics.advance`,
and `motor.drive` which calls it) never panics as long as the new position is representable, and
computes `advanceModel` (using the verified fixed-point matrix product and sum). -/
@[req "rover#R8"]
def R8 : Prop :=
  ∀ (pos h : Slice I64) (s : I64), pos.val.length = 2 → h.val.length = 2 →
    HeadingOk (vec2 h.val) → 0 ≤ s.val →
    (let p' := advanceModel (vec2 pos.val) (vec2 h.val) s.val
     I64.min ≤ p'.1 ∧ p'.1 ≤ I64.max ∧ I64.min ≤ p'.2 ∧ p'.2 ≤ I64.max) →
    (rover.kinematics.advance pos h s ⦃ v => v.val.length = 2 ∧
      vec2 v.val = advanceModel (vec2 pos.val) (vec2 h.val) s.val ⦄) ∧
    rover.motor.drive pos h s ⦃ v => v.val.length = 2 ∧
      vec2 v.val = advanceModel (vec2 pos.val) (vec2 h.val) s.val ⦄

/-- R9 (E-stop, position): driving at speed 0 never panics and leaves the position exactly where
it was. -/
@[req "rover#R9"]
def R9 : Prop :=
  ∀ (pos h : Slice I64), pos.val.length = 2 → h.val.length = 2 → HeadingOk (vec2 h.val) →
    rover.motor.drive pos h 0#i64 ⦃ v => v.val = pos.val ⦄

/-- R19: the supervisor's `control` (decide the speed, then drive the motor) never panics for a
well-formed configuration, a unit heading, a non-negative desired speed (the planner's output) and
a representable new position, and returns the decided speed and the moved position. -/
@[req "rover#R19"]
def R19 : Prop :=
  ∀ lim st des d (pos h : Slice I64), LimOk lim → pos.val.length = 2 → h.val.length = 2 →
    HeadingOk (vec2 h.val) → 0 ≤ des.val →
    (let p' := advanceModel (vec2 pos.val) (vec2 h.val) (limitModel (absLim lim) st des.val d.val)
     I64.min ≤ p'.1 ∧ p'.1 ≤ I64.max ∧ I64.min ≤ p'.2 ∧ p'.2 ≤ I64.max) →
    rover.supervisor.control lim st des d pos h ⦃ r =>
      r.1.val = limitModel (absLim lim) st des.val d.val ∧ r.2.val.length = 2 ∧
      vec2 r.2.val = advanceModel (vec2 pos.val) (vec2 h.val) (limitModel (absLim lim) st des.val d.val) ⦄

/-- The model of one control cycle: a command-link controller step, then planner, supervisor (on
the new stop state and velocity, with the distance read this cycle) and kinematics. -/
def cycleModel (c : Cfg) (ctl : Ctl) (d : ℤ) (p h : ℤ × ℤ) : Ctl × ℤ × (ℤ × ℤ) :=
  let ctl' := ctlStep ctl
  let s := limitModel c ctl'.gate.stopped (desiredModel ctl'.vel) d
  (ctl', s, advanceModel p h s)

/-- R10: the Rust control `cycle`, on a well-formed queue, gate and configuration, a unit
heading and a position that stays representable, never panics and computes `cycleModel`: the
verified command-link step, then the speed decision and the move. -/
@[req "rover#R10"]
def R10 : Prop :=
  ∀ q g sp vel lim (d : I64) (pos h : Slice I64),
    QueueOk q → GateOk g → LimOk lim → pos.val.length = 2 → h.val.length = 2 →
    HeadingOk (vec2 h.val) →
    (let r := cycleModel (absLim lim) (absCtl q g sp vel) d.val (vec2 pos.val) (vec2 h.val)
     I64.min ≤ r.2.2.1 ∧ r.2.2.1 ≤ I64.max ∧ I64.min ≤ r.2.2.2 ∧ r.2.2.2 ≤ I64.max) →
    rover.cycle q g sp vel lim d pos h ⦃ r =>
      QueueOk r.2.1 ∧ GateOk r.2.2.1 ∧ r.1.2.val.length = 2 ∧
      (absCtl r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2, r.1.1.val, vec2 r.1.2.val) =
        cycleModel (absLim lim) (absCtl q g sp vel) d.val (vec2 pos.val) (vec2 h.val) ⦄

/-! ## The rover as a system -/

/-- System state: the command-link system, the distance to the (static) obstacle ahead, the
distance the sensor read in the last cycle, the motor speed, the position, and (history, for
stating requirements) the position before the last cycle and the initial distance and position. -/
structure RState where
  link : Sys
  dist : ℤ
  seen : ℤ
  speed : ℤ
  pos : ℤ × ℤ
  prevPos : ℤ × ℤ
  d0 : ℤ
  pos0 : ℤ × ℤ
  deriving DecidableEq, Repr, Hashable, Inhabited

inductive RAct where
  | link (a : Act) | cycle
  deriving DecidableEq, Repr

/-- R1 (definition): initially the command link is in its initial state (maximum speed
`V_max`), the obstacle is some positive distance `d0` ahead, the motor is still and the rover is
at its start position. -/
@[req "rover#R1"]
def RInit (c : Cfg) (s : RState) : Prop :=
  SysInit c.vmax s.link ∧ 0 < s.d0 ∧ s.dist = s.d0 ∧ s.seen = s.d0 ∧ s.speed = 0 ∧
  s.pos = s.pos0 ∧ s.prevPos = s.pos0

/-- R2 (definition): the moves of the rover system. Operator, attacker and E-stop act on the
command link exactly as in the command-link system (R3 of cmdlink), except that the controller
step only happens as part of a control `cycle`. A `cycle` runs the command-link controller step,
reads the distance, lets planner and supervisor decide the speed, drives it (the obstacle does not
move, so the distance shrinks by exactly the speed) and moves the position along heading `h`. -/
@[req "rover#R2"]
def RStep (C K : ℕ) (c : Cfg) (h : ℤ × ℤ) (s : RState) (a : RAct) (t : RState) : Prop :=
  match a with
  | .link a => a ≠ .control ∧ ∃ l', SysStep C K s.link a l' ∧ t = { s with link := l' }
  | .cycle => ∃ l', SysStep C K s.link .control l' ∧
      let v := limitModel c l'.gate.stopped (desiredModel l'.vel) s.dist
      t = { s with link := l', seen := s.dist, speed := v, dist := s.dist - v,
                   prevPos := s.pos, pos := advanceModel s.pos h v }

def roverSystem (C K : ℕ) (c : Cfg) (h : ℤ × ℤ) : LTS RState RAct where
  init := RInit c
  step := RStep C K c h

/-! ## Safety requirements (for every capacity, budget, configuration and unit heading) -/

/-- R11 (E-stop): whenever the rover is stopped, its speed is 0 and the last control cycle did not
change its position; this lasts until an (operator) reset clears the stop. -/
@[req "rover#R11"]
def R11 : Prop :=
  ∀ C K c h, CfgOk c → HeadingOk h → (roverSystem C K c h).Invariant fun s =>
    s.link.gate.stopped = true → s.speed = 0 ∧ s.pos = s.prevPos

/-- R12 (slowing): the speed is 0 whenever the distance read in the last cycle was below
`D_stop`, and at most `V_slow` whenever it was below `D_slow`. -/
@[req "rover#R12"]
def R12 : Prop :=
  ∀ C K c h, CfgOk c → HeadingOk h → (roverSystem C K c h).Invariant fun s =>
    (s.seen < c.dstop → s.speed = 0) ∧ (s.seen < c.dslow → s.speed ≤ c.vslow)

/-- R13 (no collision, safety margin): the distance to the obstacle ahead stays positive and never
drops below the smallest of the starting distance, `D_slow − V_max` and `D_stop − V_slow`. -/
@[req "rover#R13"]
def R13 : Prop :=
  ∀ C K c h, CfgOk c → HeadingOk h → (roverSystem C K c h).Invariant fun s =>
    0 < s.dist ∧ min s.d0 (min (c.dslow - c.vmax) (c.dstop - c.vslow)) ≤ s.dist

/-- R14 (speed limits): the speed is always between 0 and `V_max`. -/
@[req "rover#R14"]
def R14 : Prop :=
  ∀ C K c h, CfgOk c → HeadingOk h → (roverSystem C K c h).Invariant fun s =>
    0 ≤ s.speed ∧ s.speed ≤ c.vmax

/-- R15 (only the operator): a non-zero speed is never more than the value of a move command the
operator sent. -/
@[req "rover#R15"]
def R15 : Prop :=
  ∀ C K c h, CfgOk c → HeadingOk h → (roverSystem C K c h).Invariant fun s =>
    s.speed ≠ 0 → ∃ m ∈ s.link.sent, m.kind = 0 ∧ s.speed ≤ m.value

/-- R16 (bounded travel): each coordinate of the position stays within `2·(d0 − dist)` of the
start: the rover only travels as far as the free distance it has used up (with at most one unit of
rounding per moving cycle). In particular it never leaves a box of size `2·d0` around its start,
so a start position at least `2·d0` away from the coordinate limits can never overflow. -/
@[req "rover#R16"]
def R16 : Prop :=
  ∀ C K c h, CfgOk c → HeadingOk h → (roverSystem C K c h).Invariant fun s =>
    |s.pos.1 - s.pos0.1| ≤ 2 * (s.d0 - s.dist) ∧ |s.pos.2 - s.pos0.2| ≤ 2 * (s.d0 - s.dist)

/-- R20 (review G1): the rover's command link behaves exactly like the verified command-link
system: every rover step is a command-link step (or leaves the link unchanged). Hence all of
cmdlink's security requirements hold for the rover's link, in particular only the operator can
reset a stopped rover (cmdlink R19), no command is executed twice (R20) and the queue stays
bounded (R17). -/
@[req "rover#R20"]
def R20 : Prop :=
  ∀ C K c h, LTS.Refines (roverSystem C K c h) (system C c.vmax K) RState.link

/-! ## The Rust rover as a system (code ↔ model; self-review F2/F6) -/

/-- State of the running Rust rover: the command link's Rust state (`RSys`), the obstacle
distance, the speed and position as the Rust code holds them, and the same history as `RState`. -/
structure IRState where
  r : RSys
  dist : ℤ
  seen : ℤ
  speed : I64
  pos : alloc.vec.Vec I64
  prevPos : alloc.vec.Vec I64
  d0 : ℤ
  pos0 : ℤ × ℤ

def absIR (s : IRState) : RState :=
  ⟨absSys s.r, s.dist, s.seen, s.speed.val, vec2 s.pos.val, vec2 s.prevPos.val, s.d0, s.pos0⟩

/-- The system running the Rust code with limits `lim` and heading `hs`: the command link as in
cmdlink's `implSystem`; the initial distance fits in `i64` and the start position is at least
`2·d0` away from the coordinate limits; a control cycle calls `rover.cycle` with the current
distance as the sensor reading. -/
def implRover (C K : ℕ) (lim : rover.supervisor.Limits) (hs : Slice I64) : LTS IRState RAct where
  init s := (implSystem C lim.v_max.val.toNat K).init s.r ∧ 0 < s.d0 ∧ s.d0 ≤ I64.max ∧
    s.dist = s.d0 ∧ s.seen = s.d0 ∧ s.speed.val = 0 ∧ s.pos.val.length = 2 ∧
    vec2 s.pos.val = s.pos0 ∧ s.prevPos = s.pos ∧
    I64.min + 2 * s.d0 ≤ s.pos0.1 ∧ s.pos0.1 + 2 * s.d0 ≤ I64.max ∧
    I64.min + 2 * s.d0 ≤ s.pos0.2 ∧ s.pos0.2 + 2 * s.d0 ≤ I64.max
  step s a t := match a with
    | .link a => a ≠ .control ∧ ∃ r', (implSystem C lim.v_max.val.toNat K).step s.r a r' ∧ t = { s with r := r' }
    | .cycle => ∃ (dI : I64), ∃ res, dI.val = s.dist ∧
        rover.cycle s.r.q s.r.g s.r.sp s.r.vel lim dI s.pos.deref hs = .ok res ∧
        t = { s with r := { s.r with q := res.2.1, g := res.2.2.1, sp := res.2.2.2.1, vel := res.2.2.2.2,
                                     applied := s.r.applied ++ (acceptedNext (absSys s.r)).toList },
                     seen := s.dist, speed := res.1.1, dist := s.dist - res.1.1.val,
                     prevPos := s.pos, pos := res.1.2 }

/-- R17: for a well-formed configuration, a unit heading and a queue capacity `1 ≤ C ≤ usize::MAX`,
the running Rust rover refines the rover model: every implementation step is a model step or
invisible. Hence every model requirement (R11–R16) holds for the Rust rover. -/
@[req "rover#R17"]
def R17 : Prop :=
  ∀ C K lim (hs : Slice I64), LimOk lim → hs.val.length = 2 → HeadingOk (vec2 hs.val) →
    1 ≤ C → C ≤ Usize.max →
    LTS.Refines (implRover C K lim hs) (roverSystem C K (absLim lim) (vec2 hs.val)) absIR

/-- R18: the running Rust rover never crashes: in every reachable state, pushing any message
returns normally, and a control cycle (with the current distance as sensor reading, which fits in
`i64`) returns normally. A refinement alone could not show this. -/
@[req "rover#R18"]
def R18 : Prop :=
  ∀ C K lim (hs : Slice I64), LimOk lim → hs.val.length = 2 → HeadingOk (vec2 hs.val) →
    1 ≤ C → C ≤ Usize.max →
    (implRover C K lim hs).Invariant fun s =>
      (∀ rm, ∃ res, cmdlink.push s.r.q rm = .ok res) ∧
      ∃ (dI : I64), ∃ res, dI.val = s.dist ∧
        rover.cycle s.r.q s.r.g s.r.sp s.r.vel lim dI s.pos.deref hs = .ok res

/-- R23 (frame): operator, attacker and E-stop actions never change the speed or the position;
only a control cycle does. -/
@[req "rover#R23"]
def R23 : Prop :=
  ∀ C K c h s a t, (roverSystem C K c h).step s (.link a) t → t.speed = s.speed ∧ t.pos = s.pos

/-! ## Liveness -/

/-- R21 (assumption): the control loop is weakly fair: if control cycles stay possible (they
always are), one eventually happens, however many messages arrive. -/
def roverFairness : Fairness RAct where
  weak := [fun a => decide (a = .cycle)]

/-- R22: under R21, every E-stop press is eventually handled: whenever a stop request is pending,
eventually the rover is stopped and its speed is 0. -/
@[req "rover#R22"]
def R22 : Prop :=
  ∀ C K c h, CfgOk c → HeadingOk h →
    (roverSystem C K c h).LeadsTo roverFairness (fun s => s.link.pending = true)
      (fun s => s.link.gate.stopped = true ∧ s.speed = 0)

/-- R21 (assumption, as a checkable statement): control cycles are weakly fair. -/
@[req "rover#R21"]
def R21 : Prop := (fun a => decide (a = RAct.cycle)) ∈ roverFairness.weak

/-! ## Finite sample for exploration -/

/-- Representative configurations (exploration only). -/
@[pdd_values] def sampleCfgs : List Cfg := [⟨2, 1, 2, 3⟩, ⟨3, 1, 2, 5⟩]
/-- Representative headings: along x, diagonal (≈ 0.7071 each), backwards along y. -/
@[pdd_values] def sampleHeadings : List (ℤ × ℤ) := [(65536, 0), (46341, 46341), (0, -65536)]

def roverNext (C K : ℕ) (c : Cfg) (h : ℤ × ℤ) (s : RState) : List (RAct × RState) :=
  let linkMoves := (sampleNext C c.vmax K s.link).filterMap fun (a, l') =>
    if a = .control then none else some (RAct.link a, { s with link := l' })
  let l' := ((sampleNext C c.vmax K s.link).find? (·.1 = .control)).map (·.2)
  let cyc := match l' with
    | some l' =>
      let v := limitModel c l'.gate.stopped (desiredModel l'.vel) s.dist
      [(RAct.cycle, { s with link := l', seen := s.dist, speed := v, dist := s.dist - v,
                             prevPos := s.pos, pos := advanceModel s.pos h v })]
    | none => []
  linkMoves ++ cyc

/-- A finite sample of `roverSystem`: initial distances `D_slow + 1` and `D_slow + 4` (at least 1 and
4, so they are positive for every configuration: review G5), start at the origin, and the
command-link sample's operator/attacker messages. -/
@[pdd_explore_model Spec.Rover.roverSystem]
def roverSample (C K : ℕ) (c : Cfg) (h : ℤ × ℤ) : ExecLTS RState RAct where
  init := [max (c.dslow + 1) 1, max (c.dslow + 4) 4].map fun d0 =>
    ⟨⟨[], ⟨OP, c.vmax, 0, false⟩, false, 0, [], []⟩, d0, d0, 0, (0, 0), (0, 0), d0, (0, 0)⟩
  next := roverNext C K c h

/-- C1 (model): the exploration sample is a subsystem of the rover system, so counterexamples it
finds are real. -/
@[req "rover#C1"]
def C1 : Prop := ∀ C K c h, (roverSample C K c h).toLTS.SubsystemOf (roverSystem C K c h)

/-! ## Generators for random testing (code level) -/
section Gen
open Plausible

instance : Repr rover.supervisor.Limits := ⟨fun l _ => repr (absLim l)⟩

def genLim : Gen rover.supervisor.Limits := do
  let c ← Spec.Cmdlink.pick [(2, 1, 2, 3), (3, 1, 2, 5), (5, 0, 1, 6), (0, 0, 1, 1)] (2, 1, 2, 3)
  pure ⟨i64 c.1, i64 c.2.1, i64 c.2.2.1, i64 c.2.2.2⟩
def genVec2 (vals : List ℤ) : Gen (Slice I64) := do
  let a ← Spec.Cmdlink.pick vals 0; let b ← Spec.Cmdlink.pick vals 0
  pure (PDD.Falsify.sliceOfList [i64 a, i64 b])
def headings : List ℤ := [65536, -65536, 46341, -46341, 0, 1, 65535]
def coords : List ℤ := [0, 5, -7, 2 ^ 63 - 1, -(2 ^ 63), 2 ^ 63 - 3, 1000000]

-- longer tuples first
@[pdd_gen] def genCycle : Gen (cmdlink.Queue × cmdlink.Gate × Bool × I64 × rover.supervisor.Limits ×
    I64 × Slice I64 × Slice I64) := do
  pure (← Spec.Cmdlink.genQueue, ← Spec.Cmdlink.genGate, ← Spec.Cmdlink.pick [false, true] false,
        ← Spec.Cmdlink.genValue, ← genLim, i64 (← Spec.Cmdlink.pick [0, 1, 2, 3, 4, 6, 100, -1] 0),
        ← genVec2 coords, ← genVec2 headings)
@[pdd_gen] def genControl : Gen (rover.supervisor.Limits × Bool × I64 × I64 × Slice I64 × Slice I64) := do
  pure (← genLim, ← Spec.Cmdlink.pick [false, true] false, ← Spec.Cmdlink.genValue,
        i64 (← Spec.Cmdlink.pick [0, 1, 2, 3, 4, 5, 6, -1] 0), ← genVec2 coords, ← genVec2 headings)
@[pdd_gen] def genLimDecide : Gen (rover.supervisor.Limits × Bool × I64 × I64) := do
  pure (← genLim, ← Spec.Cmdlink.pick [false, true] false, ← Spec.Cmdlink.genValue,
        i64 (← Spec.Cmdlink.pick [0, 1, 2, 3, 4, 5, 6, -1, 2 ^ 63 - 1] 0))
@[pdd_gen] def genDrive : Gen (Slice I64 × Slice I64 × I64) := do
  pure (← genVec2 coords, ← genVec2 headings, i64 (← Spec.Cmdlink.pick [0, 1, 2, 7, 65536, 2 ^ 40] 0))
@[pdd_gen] def genPosH : Gen (Slice I64 × Slice I64) := do pure (← genVec2 coords, ← genVec2 headings)

end Gen

end Spec.Rover

import PDD
import PDD.LTS
import PDD.LTSExec
import Gen.CmdlinkActor
import Gen.Cmdlink
/-!
# Spec: cmdlink   (from design/cmdlink.md, requirements in design/cmdlink.reqs.md)

Two layers (D4/D5):
* **Code level**: each Rust function (`push`, `pop`, `accept`, `emergency_stop`, `step`) computes
  exactly an abstract model (lists of messages, `gateStep`, `ctlStep`), never panicking on
  well-formed state, whatever the message contents.
* **System level**: the operator, an attacker, the E-stop button and the controller as a
  transition system `system C V K` (capacity `C`, maximum speed `V`, the operator sends at most
  `K` messages). The security requirements are invariants of it, proven for all `C V K`.
  The attacker may inject *any* message not carrying the operator's id and replay any message the
  operator sent, so the system is infinite; `sample C V K` is a finite subsystem for exploration
  (`@[pdd_explore_model]`), and C1 states that it really is a subsystem.
Statements only; proofs live in `proofs/Proofs/Cmdlink.lean`.
-/
open Aeneas Aeneas.Std PDD

namespace Spec.Cmdlink

/-! ## Abstract model -/

/-- A message: sender id, sequence number, kind (0 move, 1 stop, 2 reset), value. -/
structure M where
  sender : ℕ
  seq : ℕ
  kind : ℕ
  value : ℤ
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- The gate's state: operator id, maximum speed, highest accepted sequence number, stopped. -/
structure G where
  operator : ℕ
  maxSpeed : ℤ
  lastSeq : ℕ
  stopped : Bool
  deriving DecidableEq, Repr, Hashable, Inhabited

def absMsg (m : cmdlink.Msg) : M := ⟨m.sender.val, m.seq.val, m.kind.val, m.value.val⟩
def absGate (g : cmdlink.Gate) : G := ⟨g.operator.val, g.max_speed.val, g.last_seq.val, g.stopped⟩

def zeroMsg : cmdlink.Msg := ⟨0#u32, 0#u64, 0#u8, 0#i64⟩

/-- Capacity of a ring buffer. -/
def capOf (q : cmdlink.Queue) : ℕ := q.buf.val.length

/-- The messages in a ring buffer, oldest first: `len` slots starting at `head`, wrapping. -/
def contents (q : cmdlink.Queue) : List M :=
  (List.range q.len.val).map fun k => absMsg (q.buf.val.getD ((q.head.val + k) % capOf q) zeroMsg)

/-! ## Definitions -/

/-- R4 (definition): the message kinds in the code: `MOVE = 0`, `STOP = 1`, `RESET = 2`. -/
@[req "cmdlink#R4"]
def R4 : Prop := cmdlink.MOVE.val = 0 ∧ cmdlink.STOP.val = 1 ∧ cmdlink.RESET.val = 2

/-- R5 (assumption): a well-formed queue: capacity at least one, `head` inside the buffer, and at
most `capacity` messages. -/
@[req "cmdlink#R5"]
def QueueOk (q : cmdlink.Queue) : Prop :=
  0 < capOf q ∧ q.head.val < capOf q ∧ q.len.val ≤ capOf q

/-- R7 (assumption): a well-formed gate: the maximum speed is not negative. -/
@[req "cmdlink#R7"]
def GateOk (g : cmdlink.Gate) : Prop := 0 ≤ g.max_speed.val

/-- R8 (definition): the gate accepts message `m` iff it comes from the operator, its sequence
number is higher than any accepted before, and it is a stop, a reset, or a move whose value lies
in `[-maxSpeed, maxSpeed]` while the robot is not stopped. -/
@[req "cmdlink#R8"]
def Accepts (g : G) (m : M) : Prop :=
  m.sender = g.operator ∧ g.lastSeq < m.seq ∧
    (m.kind = 1 ∨ m.kind = 2 ∨
      (m.kind = 0 ∧ g.stopped = false ∧ -g.maxSpeed ≤ m.value ∧ m.value ≤ g.maxSpeed))

instance (g : G) (m : M) : Decidable (Accepts g m) := by unfold Accepts; infer_instance

/-- The gate's decision: new gate state and the commanded velocity (`none` = rejected). -/
def gateStep (g : G) (m : M) : G × Option ℤ :=
  if Accepts g m then
    if m.kind = 1 then ({ g with lastSeq := m.seq, stopped := true }, some 0)
    else if m.kind = 2 then ({ g with lastSeq := m.seq, stopped := false }, some 0)
    else ({ g with lastSeq := m.seq }, some m.value)
  else (g, none)

/-- R9 (definition): effect of the gate. A rejected message changes nothing and commands
nothing. An accepted message records its sequence number; a stop sets `stopped` and commands
velocity 0, a reset clears `stopped` and commands 0, a move commands its value. -/
@[req "cmdlink#R9"]
def R9 : Prop :=
  ∀ g m, gateStep g m =
    if Accepts g m then
      if m.kind = 1 then ({ g with lastSeq := m.seq, stopped := true }, some 0)
      else if m.kind = 2 then ({ g with lastSeq := m.seq, stopped := false }, some 0)
      else ({ g with lastSeq := m.seq }, some m.value)
    else (g, none)

/-- The controller's state: queue contents, gate, pending E-stop request, motor velocity. -/
structure Ctl where
  queue : List M
  gate : G
  pending : Bool
  vel : ℤ
  deriving DecidableEq, Repr

/-- One controller step on the model. -/
def ctlStep (c : Ctl) : Ctl :=
  if c.pending then { c with gate := { c.gate with stopped := true }, pending := false, vel := 0 }
  else match c.queue with
    | [] => c
    | m :: rest => { c with queue := rest, gate := (gateStep c.gate m).1,
                            vel := (gateStep c.gate m).2.getD c.vel }

/-- R10 (definition): a controller step. A pending E-stop request is handled first: the gate
becomes stopped, the velocity 0, the request cleared, and the queue is untouched. Otherwise, an
empty queue changes nothing; else the oldest message is removed and passed to the gate; if
accepted, the velocity becomes the commanded value, if rejected it stays. -/
@[req "cmdlink#R10"]
def R10 : Prop :=
  ∀ c, ctlStep c =
    if c.pending then { c with gate := { c.gate with stopped := true }, pending := false, vel := 0 }
    else match c.queue with
      | [] => c
      | m :: rest => { c with queue := rest, gate := (gateStep c.gate m).1,
                              vel := (gateStep c.gate m).2.getD c.vel }

def absCtl (q : cmdlink.Queue) (g : cmdlink.Gate) (sp : Bool) (vel : I64) : Ctl :=
  ⟨contents q, absGate g, sp, vel.val⟩

/-! ## Code-level requirements (Rust ⊑ model) -/

/-- R11: `queue_new cap` (capacity at least 1) does not panic and returns a well-formed, empty
queue of that capacity. -/
@[req "cmdlink#R11"]
def R11 : Prop :=
  ∀ cap : Usize, 0 < cap.val →
    cmdlink.queue_new cap ⦃ q => QueueOk q ∧ capOf q = cap.val ∧ contents q = [] ⦄

/-- R12: `push` on a well-formed queue never panics and keeps it well-formed with the same
capacity. If the queue is not full, the message is added at the back and `true` is returned; if it
is full, `false` is returned and the contents are unchanged. -/
@[req "cmdlink#R12"]
def R12 : Prop :=
  ∀ q m, QueueOk q → cmdlink.push q m ⦃ r =>
    QueueOk r.2 ∧ capOf r.2 = capOf q ∧
    (if (contents q).length < capOf q
     then r.1 = true ∧ contents r.2 = contents q ++ [absMsg m]
     else r.1 = false ∧ contents r.2 = contents q) ⦄

/-- R13: `pop` on a well-formed queue never panics and keeps it well-formed with the same
capacity. It returns the oldest message (or nothing if empty) and removes it. -/
@[req "cmdlink#R13"]
def R13 : Prop :=
  ∀ q, QueueOk q → cmdlink.pop q ⦃ r =>
    QueueOk r.2 ∧ capOf r.2 = capOf q ∧
    r.1.map absMsg = (contents q).head? ∧ contents r.2 = (contents q).tail ⦄

/-- R14: `accept` never panics, whatever the message contents (no crash by malformed input), and
computes exactly the gate model `gateStep`: same new state, same commanded velocity. -/
@[req "cmdlink#R14"]
def R14 : Prop :=
  ∀ g m, GateOk g → cmdlink.accept g m ⦃ r =>
    (absGate r.2, r.1.map (·.val)) = gateStep (absGate g) (absMsg m) ⦄

/-- R15: `emergency_stop` never panics and only sets `stopped`. -/
@[req "cmdlink#R15"]
def R15 : Prop :=
  ∀ g, cmdlink.emergency_stop g ⦃ g' => absGate g' = { absGate g with stopped := true } ⦄

/-- R16: the controller `step` never panics on a well-formed queue and gate, keeps them
well-formed (same capacity), and computes exactly the model step `ctlStep`. -/
@[req "cmdlink#R16"]
def R16 : Prop :=
  ∀ q g sp vel, QueueOk q → GateOk g → cmdlink.step q g sp vel ⦃ r =>
    QueueOk r.1 ∧ capOf r.1 = capOf q ∧ GateOk r.2.1 ∧
    absCtl r.1 r.2.1 r.2.2.1 r.2.2.2 = ctlStep (absCtl q g sp vel) ⦄

/-! ## The system: operator, attacker, E-stop, controller -/

/-- The operator's id (the attacker's ids are all others). -/
def OP : ℕ := 1

/-- System state. `sent` (operator messages so far) and `applied` (messages the gate accepted) are
history for stating requirements; the real system does not store them. -/
structure Sys where
  queue : List M
  gate : G
  pending : Bool
  vel : ℤ
  sent : List M
  applied : List M
  deriving DecidableEq, Repr, Hashable, Inhabited

inductive Act where
  | send (m : M) | inject (m : M) | replay (m : M) | estop | control
  deriving DecidableEq, Repr

def toCtl (s : Sys) : Ctl := ⟨s.queue, s.gate, s.pending, s.vel⟩

/-- The message accepted by the next controller step, if any. -/
def acceptedNext (s : Sys) : Option M :=
  if s.pending then none else
  match s.queue with
  | [] => none
  | m :: _ => if Accepts s.gate m then some m else none

/-- R2 (definition): initially the queue is empty, the gate belongs to the operator with maximum
speed `V`, has accepted nothing (last sequence number 0) and is not stopped, no E-stop is pending
and the motor is still. -/
@[req "cmdlink#R2"]
def SysInit (V : ℕ) (s : Sys) : Prop :=
  s = ⟨[], ⟨OP, V, 0, false⟩, false, 0, [], []⟩

/-- R3 (definition): the moves of the system with queue capacity `C`, where the operator sends at
most `K` messages:
* `send m`: the operator transmits its next message (sender `OP`, sequence number one more than it
  transmitted before, at most `K`; any kind and value). Every transmission is recorded in `sent`
  (so the attacker can replay it); it is added to the queue only if the queue is not full,
  otherwise it is refused and the queue is unchanged;
* `inject m`: the attacker adds any message not carrying the operator's id, if not full;
* `replay m`: the attacker adds a copy of any message the operator transmitted, if not full;
* `estop`: the E-stop button sets the pending request (always possible);
* `control`: one controller step (`ctlStep`), recording an accepted message in `applied`. -/
@[req "cmdlink#R3"]
def SysStep (C K : ℕ) (s : Sys) (a : Act) (t : Sys) : Prop :=
  match a with
  | .send m => m.sender = OP ∧ m.seq = s.sent.length + 1 ∧ m.seq ≤ K ∧
      t = { s with queue := if s.queue.length < C then s.queue ++ [m] else s.queue,
                   sent := s.sent ++ [m] }
  | .inject m => s.queue.length < C ∧ m.sender ≠ OP ∧ t = { s with queue := s.queue ++ [m] }
  | .replay m => s.queue.length < C ∧ m ∈ s.sent ∧ t = { s with queue := s.queue ++ [m] }
  | .estop => t = { s with pending := true }
  | .control =>
      let c := ctlStep (toCtl s)
      t = { s with queue := c.queue, gate := c.gate, pending := c.pending, vel := c.vel,
                   applied := s.applied ++ (acceptedNext s).toList }

/-- The system as a transition system. -/
def system (C V K : ℕ) : LTS Sys Act where
  init := SysInit V
  step := SysStep C K

/-! ## Security requirements (system level, for every capacity, speed and budget) -/

/-- R17 (security 2, bounded memory): the queue never holds more than its capacity. -/
@[req "cmdlink#R17"]
def R17 : Prop :=
  ∀ C V K, (system C V K).Invariant fun s => s.queue.length ≤ C

/-- R18 (security 3, origin): whenever the motor moves, its velocity is the value of a move
command the operator actually sent. -/
@[req "cmdlink#R18"]
def R18 : Prop :=
  ∀ C V K, (system C V K).Invariant fun s =>
    s.vel ≠ 0 → ∃ m ∈ s.sent, m.kind = 0 ∧ m.value = s.vel

/-- R19 (security 3 and 6, authority): every message the gate ever accepted (moves, stops and
resets) is one the operator sent; in particular the attacker can never reset a stopped robot. -/
@[req "cmdlink#R19"]
def R19 : Prop :=
  ∀ C V K, (system C V K).Invariant fun s => ∀ m ∈ s.applied, m ∈ s.sent

/-- R20 (security 4, no replay): no message is ever accepted twice, even if replayed. -/
@[req "cmdlink#R20"]
def R20 : Prop :=
  ∀ C V K, (system C V K).Invariant fun s => s.applied.Nodup

/-- R21 (security 5, speed limit): the motor velocity always lies in `[-V, V]`. -/
@[req "cmdlink#R21"]
def R21 : Prop :=
  ∀ C V K, (system C V K).Invariant fun s => -(V : ℤ) ≤ s.vel ∧ s.vel ≤ V

/-- R22 (security 6, stop latch): whenever the robot is stopped, the motor velocity is 0. -/
@[req "cmdlink#R22"]
def R22 : Prop :=
  ∀ C V K, (system C V K).Invariant fun s => s.gate.stopped = true → s.vel = 0

/-- R23 (security 7, E-stop always works): in every reachable state the E-stop button can be
pressed (however full the queue), and a controller step with a pending request always stops the
robot (velocity 0) without looking at the queue. -/
@[req "cmdlink#R23"]
def R23 : Prop :=
  (∀ C V K, (system C V K).Invariant fun s => ∃ t, SysStep C K s .estop t) ∧
  ∀ c : Ctl, c.pending = true →
    (ctlStep c).gate.stopped = true ∧ (ctlStep c).vel = 0 ∧ (ctlStep c).queue = c.queue

/-! ## The Rust implementation as a system (closes the gap between code and R17–R23) -/

/-- System state: the Rust robot (`cmdlink.link.Robot`: queue, gate, E-stop flag, velocity) plus the
same history as `Sys`. -/
structure RSys extends cmdlink.link.Robot where
  sent : List M
  applied : List M

/-- What a Rust system state means in the model. -/
def absSys (r : RSys) : Sys := ⟨contents r.q, absGate r.g, r.sp, r.vel.val, r.sent, r.applied⟩

/-- The system running the Rust code: the robot's own transition system (`cmdlink.link.system`,
built by `#pdd_actor` from `link.init` / `link.step`: power-on with capacity `C` and maximum speed
`V`; a message received is pushed; the E-stop button sets the flag; a controller step) driven by
its environment, which is all that is written here: the operator sends its next message (at most
`K`), the attacker injects any message not carrying the operator's id or replays one the operator
sent; and the history (`sent`, `applied`). -/
def implSystem (C V K : ℕ) : LTS RSys Act where
  init r := (∃ (cu : Usize) (vI : I64), cu.val = C ∧ vI.val = V ∧
      (cmdlink.link.system cu vI).init r.toRobot) ∧ r.sent = [] ∧ r.applied = []
  step r a t :=
    -- the robot reacts to `e` as its code does (`link.step`, the step of `cmdlink.link.system`)
    let code (e : cmdlink.link.Event) := cmdlink.link.step r.toRobot e = .ok t.toRobot
    match a with
    | .send m => m.sender = OP ∧ m.seq = r.sent.length + 1 ∧ m.seq ≤ K ∧
        ∃ rm, absMsg rm = m ∧ code (.Receive rm) ∧ t.sent = r.sent ++ [m] ∧ t.applied = r.applied
    | .inject m => m.sender ≠ OP ∧
        ∃ rm, absMsg rm = m ∧ code (.Receive rm) ∧ t.sent = r.sent ∧ t.applied = r.applied
    | .replay m => m ∈ r.sent ∧
        ∃ rm, absMsg rm = m ∧ code (.Receive rm) ∧ t.sent = r.sent ∧ t.applied = r.applied
    | .estop => code .Estop ∧ t.sent = r.sent ∧ t.applied = r.applied
    | .control => code .Control ∧ t.sent = r.sent ∧
        t.applied = r.applied ++ (acceptedNext (absSys r)).toList

/-- R25: for any capacity `1 ≤ C` (fitting in `usize`) and maximum speed `V` (fitting in
`i64`), the system running the Rust code refines the model: every step of the implementation is
either invisible in the model or a model step. Hence every model invariant (R17–R23) holds for the
Rust implementation. -/
@[req "cmdlink#R25"]
def R25 : Prop :=
  ∀ (C V K : ℕ), 1 ≤ C → C ≤ Usize.max → (V : ℤ) ≤ I64.max →
    LTS.Refines (implSystem C V K) (system C V K) absSys

/-- R26: the security requirements hold for the Rust implementation itself: in every reachable
state of `implSystem`, the queue holds at most `C` messages, a moving motor runs at the value of a
move the operator sent, everything accepted was sent by the operator, nothing was accepted twice,
the velocity is within `[-V, V]`, and stopped means velocity 0. -/
@[req "cmdlink#R26"]
def R26 : Prop :=
  ∀ (C V K : ℕ), 1 ≤ C → C ≤ Usize.max → (V : ℤ) ≤ I64.max →
    (implSystem C V K).Invariant fun r =>
      let s := absSys r
      s.queue.length ≤ C ∧
      (s.vel ≠ 0 → ∃ m ∈ s.sent, m.kind = 0 ∧ m.value = s.vel) ∧
      (∀ m ∈ s.applied, m ∈ s.sent) ∧ s.applied.Nodup ∧
      (-(V : ℤ) ≤ s.vel ∧ s.vel ≤ V) ∧ (s.gate.stopped = true → s.vel = 0)

/-- R27: the Rust implementation never crashes: in every reachable state of `implSystem`, pushing
any message and running the controller step both return normally. (R25 alone would not show this:
a step that panics simply has no transition, which a refinement cannot see.) -/
@[req "cmdlink#R27"]
def R27 : Prop :=
  ∀ (C V K : ℕ), 1 ≤ C → C ≤ Usize.max → (V : ℤ) ≤ I64.max →
    (implSystem C V K).Invariant fun r =>
      (∀ rm, ∃ res, cmdlink.push r.q rm = .ok res) ∧
      ∃ res, cmdlink.step r.q r.g r.sp r.vel = .ok res

/-! ## Finite sample for exploration -/

/-- Operator messages the sample tries: every kind 0‥3 (3 is invalid), move values in
`[-(V+1), V+1]` (the extremes are too fast). -/
def opChoices (V seq : ℕ) : List M :=
  ((List.range (2 * V + 3)).map fun i => (⟨OP, seq, 0, (i : ℤ) - (V + 1)⟩ : M)) ++
    [⟨OP, seq, 1, 0⟩, ⟨OP, seq, 2, 0⟩, ⟨OP, seq, 3, 0⟩]

/-- Attacker messages the sample tries (besides replays): forged move, stop and reset with a
high sequence number, and a move with sequence number 0. -/
def attackerChoices (V K : ℕ) : List M :=
  [⟨2, K + 1, 0, V⟩, ⟨2, K + 1, 1, 0⟩, ⟨2, K + 1, 2, 0⟩, ⟨2, 0, 0, 1⟩]

def sampleNext (C V K : ℕ) (s : Sys) : List (Act × Sys) :=
  let room := decide (s.queue.length < C)
  let c := ctlStep (toCtl s)
  let ctl : Sys := { s with queue := c.queue, gate := c.gate, pending := c.pending, vel := c.vel,
                            applied := s.applied ++ (acceptedNext s).toList }
  (if decide (s.sent.length + 1 ≤ K) then
      (opChoices V (s.sent.length + 1)).map fun m =>
        (Act.send m, { s with queue := if room then s.queue ++ [m] else s.queue,
                              sent := s.sent ++ [m] })
    else []) ++
  (if room then (attackerChoices V K).map fun m => (Act.inject m, { s with queue := s.queue ++ [m] })
    else []) ++
  (if room then s.sent.dedup.map fun m => (Act.replay m, { s with queue := s.queue ++ [m] })
    else []) ++
  [(Act.estop, { s with pending := true }), (Act.control, ctl)]

/-- A finite sample of `system C V K`. -/
@[pdd_explore_model Spec.Cmdlink.system]
def sample (C V K : ℕ) : ExecLTS Sys Act where
  init := [⟨[], ⟨OP, V, 0, false⟩, false, 0, [], []⟩]
  next := sampleNext C V K

/-- C1 (model): the exploration sample is a subsystem of the real system, so counterexamples it
finds are real. -/
@[req "cmdlink#C1"]
def C1 : Prop := ∀ C V K, (sample C V K).toLTS.SubsystemOf (system C V K)

/-! ## Generators for random testing (code level) -/
section Gen
open Plausible

instance : Repr cmdlink.Msg := ⟨fun m _ => repr (absMsg m)⟩
instance : Repr cmdlink.Gate := ⟨fun g _ => repr (absGate g)⟩
instance : Repr cmdlink.Queue := ⟨fun q _ =>
  s!"⟨cap {capOf q}, head {q.head.val}, len {q.len.val}, contents {reprStr (contents q)}⟩"⟩

def u32 (n : ℕ) : U32 := ⟨BitVec.ofNat _ n⟩
def u64 (n : ℕ) : U64 := ⟨BitVec.ofNat _ n⟩
def us (n : ℕ) : Usize := ⟨BitVec.ofNat _ n⟩
def i64 (z : ℤ) : I64 := ⟨BitVec.ofInt _ z⟩
def pick {α} (xs : List α) (d : α) : Gen α := do
  let i ← Gen.choose Nat 0 (xs.length - 1) (by omega); pure (xs.getD i.1 d)

/-- Values biased to the edges an attacker would try. -/
def genValue : Gen I64 := do
  let z ← pick [-(2 ^ 63), 2 ^ 63 - 1, -(2 ^ 63) + 1, 0, 1, -1, 2, -2, 3, -3, 5, -5] 0
  pure (i64 z)

def genMsg : Gen cmdlink.Msg := do
  pure ⟨u32 (← pick [1, 2, 0] 1), u64 (← pick [0, 1, 2, 3, 4, 2 ^ 64 - 1] 0),
        ⟨BitVec.ofNat _ (← pick [0, 1, 2, 3, 255] 0)⟩, ← genValue⟩

def genGate : Gen cmdlink.Gate := do
  pure ⟨u32 1, i64 (← pick [0, 1, 2, 3, 2 ^ 63 - 1] 1), u64 (← pick [0, 1, 2, 3] 0),
        ← pick [false, true] false⟩

def genQueue : Gen cmdlink.Queue := do
  let cap ← pick [1, 2, 3, 4] 2
  let msgs ← (List.range cap).mapM fun _ => genMsg
  let head ← Gen.choose Nat 0 (cap - 1) (by omega)
  let len ← Gen.choose Nat 0 cap (by omega)
  pure ⟨⟨PDD.Falsify.sliceOfList msgs⟩, us head.1, us len.1⟩

-- longer tuples first (the first generator whose types match a spec's leading binders is used)
@[pdd_gen] def genStep : Gen (cmdlink.Queue × cmdlink.Gate × Bool × I64) := do
  pure (← genQueue, ← genGate, ← pick [false, true] false, ← genValue)
@[pdd_gen] def genGM : Gen (cmdlink.Gate × cmdlink.Msg) := do pure (← genGate, ← genMsg)
@[pdd_gen] def genQM : Gen (cmdlink.Queue × cmdlink.Msg) := do pure (← genQueue, ← genMsg)
@[pdd_gen] def genQ : Gen cmdlink.Queue := genQueue
@[pdd_gen] def genG : Gen cmdlink.Gate := genGate
@[pdd_gen] def genCap : Gen Usize := do pure (us (← pick [1, 2, 3, 5] 1))

end Gen
end Spec.Cmdlink

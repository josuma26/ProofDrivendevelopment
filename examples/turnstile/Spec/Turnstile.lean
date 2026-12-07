import PDD
import PDD.LTSExec
import Gen.TS.Turnstile
import Gen.TurnstileRsActor
/-!
# Spec: turnstile   (from design/turnstile.md, requirements in design/turnstile.reqs.md)

The same rules for two implementations: `ts.turnstile.system` (TypeScript, pdd-ts) and
`turnstile_rs.system` (Rust, Aeneas). Both systems are built from the code by `#pdd_actor`.
-/
open PDD Aeneas Aeneas.Std

namespace Spec.Turnstile

/-- T1 (nobody passes without paying), TypeScript. -/
@[req "turnstile#T1"]
def T1 : Prop := ts.turnstile.exec.toLTS.Invariant fun s => s.passes ≤ s.coins

/-- T2 (never stuck), TypeScript. -/
@[req "turnstile#T2"]
def T2 : Prop := ts.turnstile.exec.toLTS.DeadlockFree fun _ => False

/-- R1 (nobody passes without paying), Rust. -/
@[req "turnstile#R1"]
def R1 : Prop := turnstile_rs.exec.toLTS.Invariant fun s => s.passes.val ≤ s.coins.val

/-- R2 (never stuck while the counts have room), Rust. -/
@[req "turnstile#R2"]
def R2 : Prop := turnstile_rs.exec.toLTS.DeadlockFree fun s => s.coins.val = U64.max ∨ s.passes.val = U64.max

end Spec.Turnstile

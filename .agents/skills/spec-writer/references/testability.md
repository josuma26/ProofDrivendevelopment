# Making specs testable (PDD.Exec)

`tools/pdd falsify` turns each obligation into a *testing variant* (`pdd_exec_def`): `@[req]`
definitions and PDD wrappers are unfolded, registered oracles replace their predicates, inputs come
from a registered generator, and quantifiers are normalised so bounded forms become decidable:
`∀ t, t < n → …`, `∀ x, o = some x → …`, `List.all`, `decide`.

## Oracles
```lean
/-- R10 (definition): t is reachable from s iff some path from s to t exists. -/
@[req "doc#R10"] def Reachable (w : Slice U64) (n s t : ℕ) : Prop := ∃ p, IsPath w n s t p

/-- executable: BFS for n rounds -/
@[pdd_oracle Reachable] def reachableB (w : Slice U64) (n s t : ℕ) : Bool := …

/-- O1 (oracle): the BFS oracle decides reachability. -/
@[req "doc#O1"] def O1 : Prop := ∀ w n s t, Reachable w n s t ↔ reachableB w n s t = true
```
reqs.md entry for O1: `kind: oracle`, `source: ""`, `status: formalized`.
Keep oracles simple and obviously correct (brute force is fine: inputs are small).
Use bounded loops (`List.range`, `Nat.iterate`), never `partial def` (a hang is reported as divergence).

## Generators
```lean
/-- valid inputs: n ∈ 1‥5, w of length n·n (~40% "no edge", else 0‥20), src < n -/
@[pdd_gen] def genInput : Gen (Slice U64 × Usize × Usize) := do
  let n ← Gen.choose Nat 1 5 (by omega)
  …
  pure (PDD.Falsify.sliceOfList ws, ⟨BitVec.ofNat _ n.1⟩, ⟨BitVec.ofNat _ s.1⟩)
```
The tuple must match the leading `∀` binders of the behaviors (same types, same order). Bias toward
small values and include edge cases (empty-ish, max values, duplicates).

## Vacuity
`VACUOUS?` means every spec about a function still holds when it returns `ok default`. Typical cause:
`∀ x, r[t]? = some x → P x` with no requirement on the result's length/shape.

## Matrices and partial-correctness statements
- Mathlib `Matrix (Fin r) (Fin c) α` statements are testable: falsify makes `Matrix` locally
  reducible in the test file, so `∀ i j, …` and `A = B` are decided by enumeration.
- "If it returns v, then P v" is written `∀ v, f x = .ok v → P v` (decidable via
  `PDD.Falsify.decForallResEq`). Use it for *partial* claims ("overflow never unnoticed",
  error bounds), and `f x ⦃ v => … ⦄` when no panic is promised.
- Several generators in one namespace: the first one (declaration order) whose tuple type matches
  the leading binders wins, so declare longer tuples first.
- Probe disputed readings: write the literal reading as a temporary `@[req]`, run
  `tools/pdd falsify <doc> --all`, put the counterexample in the ambiguity question, then delete
  the probe.

## TypeScript code (pdd-ts)
- Specs talk about `ts.<pkg>.f` directly (plain functions); `import Gen.TS.<Pkg>Testing` so
  falsify has generators (derived `Arbitrary`, small `Int`/`String` pools so ids collide).
- Write list properties as bounded quantifiers `∀ t ∈ xs, …` (decided over the list) and state
  models differently from the code (a sum of signed balances, not "assets − liabilities"), or
  the proof is trivial and the spec adds nothing.
- Validate with planted bugs in the `.ts` source (`tools/pdd extract <pkg>` then falsify).
- Multi-tenant state (PDD.DB): state isolation with `ReadIsolated`/`WriteIsolated restrict` and
  integrity with `Preserves`, **one requirement per operation**; "secrets never reach a client" as
  invariance of every query under blanking the secrets.

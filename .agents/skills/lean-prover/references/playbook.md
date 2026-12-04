# Proof playbook (Aeneas + Lean 4 + Mathlib)

## Reading generated code
- Every Rust op that may panic is monadic: `let x ← a + b` (overflow), `Slice.index_usize a i`
  (bounds), `/` (div by zero). `Result` = `ok v | fail e | div`.
- `x.val` (shown `↑x`) is the `Nat`/`Int` value of a scalar; `s.val : List α` for slices,
  `s.length` its length. `U64.max`, `Usize.max` are irreducible — `scalar_tac` knows bounds.
- Loops become `loop (fun s => f_loop.body … s) init` with `ControlFlow.cont s'` / `.done r`;
  early `return` inside a loop becomes `.done`.

## Specs: `f x ⦃ r => P r ⦄`
Total correctness: `f x` returns `ok r` with `P r` (no panic, terminates). Spec lemmas about
library functions are tagged `@[step]`, so `step` uses them automatically.

## Core tactics
| Tactic | Use |
|--|--|
| `unfold f` / `simp only [f]` | expose body (`simp only` also beta-reduces lambdas/matches) |
| `step as ⟨ x, hx ⟩` | consume the next monadic bind using a `@[step]` lemma; leaves side goals (e.g. `hmax`: no overflow) *before* the main goal, or discharges them automatically |
| `step*` | repeated `step` + case splits; good for straight-line code. `step*?` prints the script |
| `split` | case-split on `if`/`match` in goal |
| `scalar_tac` | linear arithmetic over scalars with their bounds (≈ omega + bounds) |
| `scalar_decr_tac` | `decreasing_by` for recursion on scalars |
| `simp_all`, `omega`, `grind` | finishing |
| `simp only [WP.spec_ok]` | goal `ok v ⦃ P ⦄` → `P v` (often `step`/`simp` already does it) |

## Recursion
```lean
theorem f_spec (n : U64) (h : …) : f n ⦃ r => … ⦄ := by
  unfold f; split
  · simp_all
  · step as ⟨ i, hi ⟩; step as ⟨ r1, hr1 ⟩  -- recursive call uses f_spec itself
    …
termination_by n.val
decreasing_by scalar_decr_tac
```

## Loops (step does NOT handle `loop` itself)
```lean
theorem f_loop_spec (…) (hinv : Inv s0) : f_loop … s0 ⦃ r => Post r ⦄ := by
  unfold f_loop
  apply loop.spec_decr_nat (measure := fun s => …) (inv := fun s => Inv s)
  · rintro ⟨a, b⟩ ⟨h1, h2, …⟩       -- destructure state and invariant
    simp only at h1 h2               -- beta-reduce projections
    simp only [f_loop.body]          -- NOT `unfold` (leaves a match on the tuple)
    split
    · …; step …                      -- cont branch: goal becomes `Inv s' ∧ measure s' < measure s`
    · …                              -- done branch: goal is `Post r`
  · exact ⟨…⟩                        -- invariant holds initially
```
- After `step`s, the post is usually already simplified to a conjunction; use
  `refine ⟨by scalar_tac, …, ?_⟩` and solve the interesting part by hand.
- Invariant design: (1) bounds keeping all ops in range, (2) the "progress so far" fact,
  (3) facts about the input that the post needs. Write it in terms of `.val`.
- Overflow on `i + 1`: often needs a fact derived from the precondition (e.g. `n! ≤ max → n < max`).
  Prove such facts *before* the `step`s with `have`.

## Debugging
- `trace_state; sorry` prints the goal. Error "Step failed: could not find…" → the next bind
  has no spec: check you unfolded/beta-reduced, or prove a helper spec.
- "No goals to be solved" → a previous tactic (often `step`) already closed it; delete the line.
- `rewrite failed: did not find pattern` → the goal is already rewritten/simplified;
  `trace_state` and adapt.
- Name clashes between `Gen.X` and `Proofs.X` modules are avoided by the directory layout.

## Search
- Mathlib source: `.lake/packages/mathlib/Mathlib/`. `grep -rn "theorem .*<keyword>" …`
- Aeneas lemmas: `~/.pdd-tools/aeneas/backends/lean/Aeneas/Std/` (e.g. `Slice.lean`,
  `Scalar/`), tactics in `Aeneas/Tactic/`. Examples: `~/.pdd-tools/aeneas/tests/lean/`.
- Names change between versions (e.g. `Nat.mul_factorial_pred` takes `n ≠ 0`, not `0 < n`);
  check the signature before using.

## Patterns from examples
- **One loop lemma, match on outcome** (binary search): post
  `match r with | some i => … | none => …`, then derive each requirement as a corollary with
  `WP.spec_mono (loop_spec …)` + `rintro (_ | i) h`.
- **Invariant = window + exclusion + precondition**: e.g. `lo ≤ hi ≤ len ∧ ∀ j outside [lo,hi), a[j] ≠ t`;
  sortedness is used only in the narrowing step via `List.Pairwise.rel_getElem_of_lt`.
- `Slice.length` vs `(↑a).length`: unfold with `simp [Slice.length]` before `omega`.
- `U32` (in)equalities: `scalar_tac` handles `<`/`≤` hyps on scalars; for `≠` go through `.val`
  (`fun h => hne (by scalar_tac)`).

## Partial correctness ("if it returns v, then …")
Aeneas triples are total. For specs of the form `∀ v, f x = ok v → P v` (no promise of success),
see `examples/linear_algebra/Proofs/Fixmat.lean`:
- `bind_eq_ok'` splits `(m >>= k) = ok y` into `m = ok x ∧ k x = ok y`.
- `of_spec_eq_ok (total_spec …) h` gets the post of an op that cannot fail here.
- `IScalar.add_equiv` / `mul_equiv`, `massert_eq_ok` handle ops that may fail.
- `loop_partial` (measure + invariant) is the loop rule; use `refine loop_partial (post := fun
  (v : T) => …) _ ?_ init ?_`, annotating the post's binder type.
- "Same outcome" specs: prove `partial(lhs) → precondition of total(rhs)`, both directions.
- Own inner-loop lemmas aren't `@[step]`: chain them with `apply WP.spec_bind (lemma …)`;
  register small constant specs (e.g. `ONE_spec`) with `@[step]` so `step` sees through
  nested `do` blocks.

## Transition systems (PDD.LTS)
- Safety: find an **inductive** invariant `I` (holds initially, preserved by every `Step`) that
  implies the requirement; close with `LTS.invariant_of_inductive`. First rewrite `toLTS.step`
  to the readable `Step` using the model-equivalence requirement (philosophers E1).
- Strengthen `I` with bookkeeping facts the step proofs need (e.g. `s.length = n`).
- Deadlock freedom = `Invariant (fun s => final s ∨ Enabled s)`. Usually: take the reachable
  state, assume nothing is enabled, and derive a contradiction from the invariant (e.g. an extremal
  element: the hungry philosopher holding the highest-numbered fork can always proceed).
- Fixed small instances can be proven by exhaustion with `ExecLTS.invariant_of_closed` /
  `deadlockFree_of_closed` (the list is `reachableStates`; side conditions by `decide`). Parameterised
  (`∀ n`) requirements need the inductive argument.
- Refinement: `LTS.Refines.invariant` transfers safety from an abstract model to an
  implementation. Deadlock freedom does **not** transfer along a forward simulation.

## Lessons from dijkstra_precise (graph / multi-loop proofs)
- Own loop lemma whose result is a tuple: `step with my_loop_spec args as ⟨ a, b, h1, h2 ⟩`
  (plain `apply WP.spec_bind` leaves an irreducible `let (a, b) := (a, b)`).
- `Vec.index_mut`: prove the bound with a `have` first, then `step as ⟨ old, back, hold, hback ⟩; subst hback`.
- Post after `step` in a loop body is flattened: `refine ⟨h1, h2, h3, by scalar_tac⟩`.
- Abstract `Vec` contents as `ℕ`-valued functions (`dv d x := (d.getD x 0#u64).val`) with
  `dv_eq`/`dv_set` lemmas; keep the invariant a `structure` and prove its maintenance as a pure
  lemma, separate from the monadic code.
- Constants: use `local notation "INFN" => (2 ^ 64 - 1 : ℕ)`, not `abbrev` (omega can't see through).
- Index-based path specs: prove a single bridge to an inductive relation (snoc-built `Walk`), then
  prove prefix / cycle-removal (`Walk.simple`) / bound-by-`n` lemmas once and reuse them for all
  oracles (BFS, Bellman–Ford, enumeration) and for the algorithm.

## Lessons from cmdlink (refinement + security invariants)
- Ring buffers: abstract to a list with `slot q k := buf[(head + k) % cap]`; key lemma: distinct
  `k < l < cap` give distinct slots (`Nat.modEq_iff_dvd'`); `Nat.mod_add_mod` for advancing `head`.
- `-x`, `x - y` on signed scalars: `step` needs the no-overflow fact up front (`0 ≤ max` ⇒ `-max`
  is fine).
- Security invariants: put every ghost fact the step proofs need into one `structure Inv`
  (fields = named facts), prove `Inductive`, then each requirement is a field projection.
- Code↔model link: prove an implementation invariant (well-formed buffers, fixed config) by
  `Inductive`, then `Refines` step by step: refused operations (full queue) are stutters.
  Transfer with `LTS.Refines.invariant`. Pair with a no-crash invariant (`eq_ok_of_spec`).

## Lessons from the rover (composition across crates)
- Reuse the dependency's *internal* lemmas (`Proofs.Fixmat.mat_mul_spec`, `Proofs.Cmdlink.step_spec`):
  the rover's extracted code calls the same constants (dependency-linked extraction).
- Implementation refinement whose totality needs model invariants: prove a partial-correctness
  lemma first (`cycle_partial`: `= ok res → matches the model`), refine with it, then get
  totality (no crash) from the model invariants via `Refines.reachable`, applied to the model's
  next state when the bound is about the result.
- Multi-line `{ s with … }` inside tactic blocks may not parse; use anonymous constructors.
- `generalize` shared subterms before `omega` when they occur in different syntactic forms.

## Liveness (PDD.Live)
- `wf1` (weak fairness of `p`): give (1) `P` preserved unless `Q`, (2) a `p`-step from `P` gives
  `Q`, (3) `p` enabled in `P ∧ ¬Q`. `sf1` (strong): (3) becomes `P ∧ ¬Q ~> EnabledBy p ∨ Q`.
- Chain with `leadsTo_trans/or/mono/exists`; use `leadsTo_of_invariant` to get the inductive
  invariant (lengths, mutual exclusion) inside the leads-to.
- **PSP** (`psp`): when a wait is proven by a chain about *someone else* (the fork holder eats,
  releases), carry the waiting party's stable state along: `P ∧ R ~> (Q ∧ R) ∨ R'`.
- Waiting chains (resource ordering): strong induction on a measure (`n - secondFork i`); the
  holder of my resource waits for a strictly higher one.
- A per-actor "what a step does to `k`" lemma (`step_phase`: unchanged or `k`'s own move) makes
  every `hstep` a 4-line `rcases`. Rover R22 (E-stop eventually handled) was a 15-line `wf1`.

## TypeScript code (pdd-ts, `Gen.TS.*`)
- Extracted functions are plain total Lean (`List.foldl/filter/map/any`, `Int`, `Bool`): no
  `step`/`Result`. Specs are equations; prove them with list induction and `simp`.
- `reduce((s, x) => s + f x, 0n)` becomes `List.foldl`: first rewrite with a lemma
  `foldl (fun s a => s + f a) c xs = c + (xs.map f).sum` (induction generalizing `c`).
- `const` bindings arrive as `have`s: `dsimp only [f]` zeta-reduces them (`show` won't match).
- Bool vs Prop: state `x = true ↔ P` bridge lemmas (`isLiability_iff`, `touched_iff`) and a
  membership characterisation (`mem_applySync`) once, then every requirement is a few `rcases`.
- `==` on `String` vs `decide (=)`: `cases h : (a == b) <;> simp_all` (plain `simp` can loop).
- v1 code: `match x with | none => … | some x => …` comes from narrowing; `Int.tdiv` from division
  (`Int.tdiv_eq_ediv_of_nonneg`, `Int.le_ediv_iff_mul_le` for rounding bounds); loops are
  `List.foldl` over accumulator tuples (prove a fold lemma generalising the initial state).

## SQL (PDD.SQL) and effects (PDD.Eff)
- Unfold a port run with `simp only [f, Queries.ofDB, PDD.Eff.run, StateT.run, Bind.bind, StateT.bind,
  Except.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, set,
  MonadStateOf.set]` (write `Bind.bind`: with PDD.SQL open, `bind` is the row binder), then
  `cases h : q_t db args` per query.
- Query results: `exec_update_eq` (exact rows), `exec_delete_shrinks` (+ `Shrinks` transitivity),
  `mem_runSelect_single` (a result row comes from a table row satisfying WHERE), then reason on
  one row: `have : schemaOf schema "t" = table_t := rfl` and `simp [table_t, eval, lookup, …]`.
- Keep a symbolic row's column values opaque (`generalize hv : eval … (Ex.col …) = v`) and relate
  WHERE and the decoded field through the same term.
- Effects: `Ok m s Q` with `ok_bind`, `ok_pure`, `ok_forIn` (loop invariants).

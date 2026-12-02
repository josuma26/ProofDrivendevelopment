# Lessons learned (living document)

Toy examples are probes; this file is the real output. Each lesson names the example that
surfaced it and the change it caused (or should cause) in tools/skills.

## 1. Where ambiguities surface

| # | Pattern | Example | Why it matters / handling |
|---|---------|---------|---------------------------|
| 1 | **Edge behavior left implicit by a conditional** ("when it fits, return it") | factorial overflow | The "else" branch is unspecified, but the code always does *something* (panic). Spec-writer should compare code behavior (every `fail` path in the extracted Lean) with the doc and flag uncovered failure paths. → coverage check, §4 |
| 2 | **Definite article presuming uniqueness** ("*its* position", "*the* shortest path") | binary search duplicates | Common, easy to miss. Handle by formalizing the common core ("*a* position") and splitting off the disputed part as its own ambiguous requirement. |
| 3 | **Unquantified equivalence** ("behave identically") | factorial R3 | Same result? Same panics? Same cost? Ask which observations count. |
| 4 | **Implicit order or direction** ("sorted") | binary search | Prose didn't say ascending; the *diagram* did (`less → lo = mid+1`). The spec-writer resolved it silently from the diagram. Fine, but **the provenance must be shown** ("inferred from diagram"), otherwise the user approves something they never wrote. |
| 5 | **Caller obligations vs. checks** ("callers are responsible…") | binary search R1 | Becomes a precondition (assumption predicate). Behavior on violating inputs is unspecified, and that is a legitimate design choice, not an ambiguity. |
| 6 | **Non-functional requirements** ("fast", "logarithmic") | binary search R5 | Not ambiguous; *not expressible in the current backend*. Separate status (`deferred`) from `ambiguous`, so users don't get questions they can't usefully answer. See §2. |
| 7 | **Normative vs. illustrative** (diagram, examples) | binary search flowchart | Every diagram needs a declared role; see §3. |
| 8 | **Guaranteed by the language** ("the list is never modified") | `&[u32]` | Rust's type system discharges it; no proof needed. Rust-as-target pays off: ownership/borrowing turns a class of English requirements (immutability, no aliasing, no data races in safe code) into type facts. Track these explicitly as "discharged by types" rather than silently dropping them. |

Process lessons:
- **Approval must cover everything a statement depends on.** Approval hashes the statement text; if a helper (`Sorted`) changes, the statement text doesn't. Fixed by `@[req]`-tagging predicates so they are approved on their own.
- **Show the user four aligned views**: design quote → English requirement → back-translation → Lean. Mismatches between the 1st and 3rd are the cheapest way for a human to catch a wrong spec.

## 2. Modelling runtime cost

Aeneas yields a *pure* model with no notion of time, so today cost is unprovable (R5).
Options, in order of increasing fidelity/effort:

1. **Iteration/recursion bounds on the existing model (cheap, no code changes).** Loops are
   `loop body s`. Define in `PDD` an iteration-counting semantics
   `loopN : ℕ → (α → Result (ControlFlow α β)) → α → Option (Result β)` and the predicate
   `IterBound f n k := "f's loop finishes within k iterations on input of size n"`. "Logarithmic"
   becomes `IterBound binary_search_loop n (Nat.log2 n + 1)`. Proof reuses the existing
   loop invariant plus a measure that *halves* (here `hi - lo`). Covers most algorithmic claims
   (`O(log n)`, `O(n²)` comparisons) for single loops / simple recursion.
2. **Tick translation (medium).** Post-process the generated Lean (it's mechanical) to run in
   a cost-writer monad `CResult α := Result (α × ℕ)` that charges 1 per bind / call / loop
   iteration (or per *selected* operations, e.g. comparisons, `index_usize`). Composes across
   function calls and nested loops; a theorem `cost (f x) ≤ g (size x)` is then ordinary Lean.
   Needs a proof that erasing ticks gives back the original function (generic, proven once).
3. **Asymptotics.** State bounds with explicit constants (`≤ 3·log₂ n + 2`) rather than `O(·)`.
   Constants are easier to prove and to check against the English; the spec-writer can
   translate "logarithmic" to "∃ c, cost ≤ c·(log₂ n + 1)" and ask if constants matter.
4. **Out of scope:** wall-clock/WCET, cache effects, allocation cost. These need a hardware
   or compiler model. If a design says "within 5 ms", flag it as *unverifiable by proof* and
   suggest a test or benchmark obligation instead.

Ambiguities this introduces, which the checklist should ask about: cost *in what unit* (comparisons,
iterations, memory reads)? Worst case or average? Is size measured in elements or bits?

Proposed next step: implement (1) in `PDD.Cost` and prove R5 for binary search. Then do (2) for
the matrix library, where nested loops make (1) insufficient.

## 3. Diagrams as specification

Position: **diagrams are normative unless marked otherwise.** They state structure
(components, states) and interaction (edges) that prose often leaves out. The tools must turn
them into requirements and cross-check them against the prose, other diagrams and the code.

### Extraction
Parse each diagram (Mermaid deterministically; images via a vision model) into
`design/<x>.diagrams.json`: nodes, edges, labels, guards, diagram kind. Each element becomes a
requirement whose source quote is the diagram line, so stable IDs and STALE detection work
unchanged.

| Diagram kind | Yields |
|---|---|
| component / architecture | component definitions; **allowed dependencies** (edges); with closed-world reading, **forbidden** dependencies (non-edges) |
| sequence | message ordering and protocol constraints (traces); who initiates; request/response pairing |
| state machine | states, transitions, guards → transition system (`PDD.LTS`, ties to D5); "never moves when X" = invariant over reachable states |
| flowchart | algorithm structure. Usually illustrative, but labels carry semantics (sortedness direction) |
| class / ER | data types, fields, cardinalities → type invariants |

### Rules the spec-writer must enforce (flag otherwise)
1. **Every node must be defined.** If a diagram mentions C1, C2…, the doc must say what each
   one is (a module, crate, struct, state, actor) and what it is responsible for. Undefined node →
   "undefined component" question. Each defined component must map to a code entity (crate,
   module, type, function); unmapped → coverage gap.
2. **Every edge must have a meaning.** Call? Message? Data flow? Ownership? Its direction,
   and sync vs async. Unlabeled edges between components produce a question.
3. **Closed vs open world.** Does a missing edge mean "must not interact"? Ask once per diagram,
   then record the answer. The closed-world reading is where most of the *implicit* spec lives
   ("C3 never talks to C1 directly").
4. **Diagram role.** Normative (default) or illustrative. Ask when the diagram depicts *how*
   (flowchart) while the prose only says *what*.
5. **Cross-checks (conflicts are errors, not questions):**
   - prose ↔ diagram: prose says "C2 notifies C1" but there is no C2→C1 edge; prose names a
     component absent from the diagram
   - diagram ↔ diagram: the same component has different neighbours or states in two diagrams
   - diagram ↔ code: the **call graph from Charon's LLBC** has a C1→C3 call that the diagram
     forbids (closed world), or a diagram edge has no corresponding call or channel. This is
     checkable *without proofs*, which makes it a cheap early win.
   - state machine ↔ code: every Rust state/enum variant appears in the diagram and vice versa
6. **Provenance.** Requirements derived (fully or partly) from a diagram are labeled `from-diagram`
   in reqs.md and in `pdd review`, so the user sees inferred meaning explicitly (lesson 1.4).

## 4. Proving

- **Skeleton → trace_state → fill** worked: the binary-search loop proof built on the
  first full attempt once the goals were visible. The intellectual work is the **invariant**
  (window bounds, "target not outside the window", plus the precondition used for narrowing).
- **One loop lemma with a match-on-outcome postcondition** (`some i → … | none → …`) then
  cheap per-requirement corollaries. Much better than one loop proof per requirement.
- **Distinguish "code is wrong" from "proof is hard".** Mutating `lo = mid + 1` → `lo = mid`
  (non-termination) only produced `And is not a supported spec statement`, which is useless for
  diagnosis. Add **falsification before proving**: run the extracted Lean on random/small inputs
  (`#eval`, `plausible`) or proptest the Rust against the spec. A counterexample is reported as
  a code or spec bug, and the proof is never attempted.
- **Falsification works and is cheap** (`tools/pdd falsify`, built on Plausible): `Result` is
  executable via `Result.match`, so `m ⦃ p ⦄` is decidable for concrete inputs. All three
  mutants were caught (swapped comparison → counterexample `[1,10], 1`; `+` for `*` → `x := 1`;
  `lo = mid` → divergence on small inputs), and correct code passes. Gotchas found along the way:
  - **Preconditions can be costlier than the code under test** (`n! ≤ U64.max` for huge random
    `n`). Two phases: small values (a timeout here means real divergence), then edge values (a
    timeout here is inconclusive, reported as `PASS*`).
  - **Import loading dominates wall time** (~60 s for Mathlib-heavy specs on this machine).
    Measure the import-only time as a baseline and add it to the timeout.
  - **Kill the whole process group on timeout**: `lake` spawns `lean`, and an orphaned child
    keeps the output pipe open, so the harness hangs.
  - **Generators should be small-biased** so that duplicates, hits/misses and 0/empty come up
    often. Specs with rare preconditions (e.g. `Sorted`) still work for short lists but would need
    custom generators for larger structures.
- **Panic coverage for free:** a `⦃ ⦄` triple proves "no panic" too (index in bounds,
  no overflow in `lo + (hi-lo)/2`). That is worth surfacing to users as a proven property.

## 5. Elicitation at scale (M3, details in notes/m3-elicitation-results.md)
- Independent spec-writer agents found all planted issues. Questions shrank 6 → 4 → 2 with
  doc precision; with a precise doc the questions became real defects (a contradiction).
- New risks: **vacuous specs** (`r[i]? = some x → …`), **over-strong preconditions**, and
  **untestable specs** (unbounded quantifiers). Spec-writer should emit executable reference
  oracles + dependent generators so falsification still works.

## 6. Falsification cost at scale
One Lean process per spec × phase pays ~60 s of import loading each. A 20-spec doc (Dijkstra
precise) did not finish in 90 min. Batch all specs of a doc into one file and run phases in
parallel before relying on falsify in the loop. A spec-writer agent did produce oracles and a
generator from the guidance alone, so the authoring side works; the runner is the bottleneck.

Fixed (TF.1): one Lean process per (doc, phase), phases in parallel. `lean` only prints messages
when the file is done, so each case is wrapped in `pdd_case`, which streams START and result
lines to a progress file; a watchdog kills a hung case and restarts with the rest. Dijkstra
precise went from >90 min to 87 s, and fixmat runs 18 obligations in 20 s.

## 7. Matrix library (M4, fixmat)
- **Falsify catches contradictions in the design doc itself.** "Multiplication is
  associative" and "each entry rounded once (down)" cannot both hold. A probe spec for the literal
  reading got a COUNTER in seconds. The pattern: probe a disputed reading with falsify *before*
  asking, so the question to the user carries a counterexample.
- **Random testing misses magnitude edge cases.** A spurious panic in `mul` (an i128 partial sum
  overflows although the result fits) needs entries near ±2⁶³ that cancel. Falsify PASSed the
  literal spec; the case was found by reasoning about the code. Generators need *structured*
  extremes (cancelling MIN/MAX pairs), not only random near-max values.
- **Debug vs release semantics.** Aeneas assumes checked arithmetic, while release Rust wraps.
  Proofs say nothing about a release binary unless `overflow-checks = true` (or explicit
  `checked_*`). The spec-writer should flag this whenever a doc says overflow is detected.
- **Mathlib `Matrix` is opaque to instance search**: `∀ i j, A i j ≤ x` / `A = B` aren't found
  `Decidable` for a matrix *variable*, because `Matrix` is a def. Falsify makes `Matrix` locally
  reducible in the generated test file only. Plausible also prefers its own `∀`/`→` handling over
  `Decidable`, so the testing variant now wraps decidable hypotheses/conclusions as
  `decide P = true` (`PDD.Exec.decidify`).
- **Bit-exact relational guarantees** (commutativity, `(AB)ᵀ = BᵀAᵀ`) are best stated as
  `SameOutcome` (same result, panics on the same inputs) rather than `Result` equality: the
  *panic kind* can differ when the iteration order differs.
- **Proving (M4).** All 16 obligations proven in one session, about 1,100 lines. What worked:
  - A generic `Filled out len C f` invariant ("out holds the first len entries of the row-major
    matrix f") served transpose, identity and mul. `Filled.push`/`.row`/`.ent` plus `idx_inj`
    / `idx_split` (flat index ↔ (i, j)) handled all the index arithmetic.
  - **Partial correctness was missing from Aeneas** (its `⦃ ⦄` is total). A 30-line layer
    (`bind_eq_ok`, `of_spec_eq_ok`, `loop_partial` by strong induction on `loop`'s unfolding)
    covered "if it returns v, then …" (R11, R14, R21, R22) and "same outcome" (R13, R20). In
    partial proofs, only the risky op (i64/i128 `+`, `massert`) needs `*_equiv`; every other op
    reuses its total spec via `of_spec_eq_ok`.
  - Characterising success exactly (`DotOk`: all prefix sums fit ∧ the result fits) made
    `(AB)ᵀ = BᵀAᵀ` easy. Both sides have the same prefix sums, so one succeeds iff the other does.
  - The spec-level proofs (Matrix ↔ flat lists) were short once `toMat_apply`/`realMat_apply`
    were `rfl` lemmas and the matrix product was rewritten as a `Finset.range` sum.

## 8. Transition systems (M5 start)
- **Exploration beats random sampling for protocols.** BFS over the state space found the
  classic dining-philosophers deadlock in 2 steps (n = 2), with a trace a human can read. The correct
  protocol is checked *exhaustively* for n = 2…6 (≤ 169 states) in seconds.
- **Small-scope hypothesis as a falsify strategy**: parameterised specs (`∀ n ≥ 2`) are
  instantiated with n = 0…6, and hypotheses are evaluated to skip meaningless sizes.
- **Validate the falsifier with a mutant**: my first hand-written mutant passed because its
  "fork is free" check was wrong (too strict, so it accidentally avoided deadlock). A falsifier that
  never fails is untested. Always run a known-bad variant.
- **Keep named predicates folded when evaluating**: unfolding `@[req]` definitions inside the
  property lost their `Decidable` instances. Unfold only the requirement itself.
- Liveness needs a fairness decision from the user (philosophers A1). Starvation freedom is
  false without strong fairness, a good elicitation example.
- **Proving the protocol was cheap once the model was right** (about 250 lines): mutual exclusion is
  an inductive invariant (`length = n ∧ no fork held twice`) via a `holds_set` lemma ("only the
  moving philosopher's holdings change"). Deadlock freedom is a contradiction from "nobody can move":
  the hungry philosopher with the highest first fork (`Finset.exists_max_image`) must find its higher
  second fork free. Deriving `Holds` from phases (not storing owners) made both arguments local.
- Proving the executable model equal to the readable relation (E1) was easiest after naming the
  per-component branch (`branch n s i`) and connecting it to `next` by `rfl`.

## 9. Security properties (cmdlink)
- **Threat model as a transition system**: the attacker is just another actor (inject anything
  without the operator's id, replay anything recorded). Security requirements become invariants
  with ghost history (`sent`, `applied`): "every accepted message was sent by the operator",
  "no message accepted twice", "stopped → velocity 0".
- **Falsify found a one-message DoS** without targeting: a planted `-m.value > max` check panics on
  `i64::MIN`. R14/R16 ("never panics, whatever the contents") got a counterexample on the first run
  because the generator biases values to attacker-style edges.
- **Unmodelled library calls are a silent trust gap**: `i64::abs` was extracted as an axiom and
  made the whole module noncomputable. `tools/pdd report` now lists axioms in `gen/`.
- **Infinite attacker alphabets**: explore a registered finite sample (`@[pdd_explore_model]`) whose
  soundness (`SubsystemOf`) is a proof obligation; counterexamples in the sample are real.
- **Mutants again**: dropping the replay check or the sender check each produced a 1–4 step attack
  trace. Exploration also turned a vague worry into a concrete design question: flooding the
  shared queue starves the operator (A1), a classic availability trade-off.
- **A dishonest check is worse than none**: the vacuity check silently tested the real code when
  the result type had no `Inhabited` instance, and flagged every spec as vacuous. It now says
  "unavailable".
- **Delegated review paid off**: an adversarial pass over the *elaborated* statements found a too-weak
  attacker (refused messages not replayable), a missing code↔model link, and, in my own fix, that a
  refinement over `= ok` results hides crashes. All three are now in the self-review checklist.
- **Proof shape (643 lines)**: the code level is a set of refinement lemmas (ring buffer ↔ list via
  `(head + k) mod cap`; gate ↔ `gateStep` by case analysis); the system level is one inductive
  invariant with ghost history (`queued operator messages ∈ sent`, `applied` seqs strictly
  increasing and ≤ `lastSeq`); the link is `Refines implSystem system absSys` from those lemmas,
  after which every model invariant transfers to the Rust code (`Refines.invariant`).
- **Aeneas tuple results**: `step with lemma as ⟨a, b, …⟩` destructures; `WP.spec_bind` + `rintro`
  leaves an irreducible `let (a, b) := (a, b)` that neither `simp` nor `split` removes (also seen in
  dijkstra). Wrap pure `if`s that compute an index (`free_slot_spec`) as their own spec lemma, then
  `WP.spec_bind` past them.

## 10. Robot simulator (M6): diagrams, dependency linking, elicitation
- **Elicitation worked as designed**: four vague safety sentences produced four questions with
  concrete options (latched vs held E-stop, zones vs proportional, static vs moving obstacles, closed
  vs open world). Once answered, every sentence became an exact invariant. "Never hits an obstacle"
  needed a world assumption and a configuration margin, and exploration confirmed the margin is
  necessary (V_max ≥ D_slow collides in 2 steps).
- **Diagrams as spec pay off cheaply**: the extractor found the planted undefined "Kinematics"
  component, an unlabeled E-stop edge and undefined states, and on existing docs reproduced the
  M3 "Planner/Ranker undefined" finding. The closed-world check against Charon's call graph caught a
  mutant where the planner calls the motor directly.
- **Composing verified crates**: Charon `--opaque <dep>` + Aeneas `-split-files -all-computable`
  produce external templates whose names coincide with the dependency's own extraction, so the
  external files just import `Gen.<Dep>`: the rover's code calls the *proven* cmdlink and fixmat
  definitions (no axioms, no copies). Fields of opaque dependency types are not accessible, so add
  accessors (`cmdlink::is_stopped`).
- **Falsify caught my own spec bug**: R19 ("control never panics when the final position fits")
  failed for a desired speed of i64::MIN, because the *intermediate* displacement overflows in the
  verified multiply. It needed the planner's non-negativity as a precondition. The counterexample
  appeared in only about 1 run in 3; edge-heavy generators matter, and re-running falsify is cheap.
- **Self-review again added the code↔system link** (R17 refinement, R18 no-crash). Bounded
  travel (R16) is the invariant that makes "no position overflow" provable: the rover can only
  travel the free distance it uses up.
- `@[pdd_values]` extends the small-scope hypothesis to non-numeric parameters (configurations,
  headings); 24 instances explore in seconds.
- **Untestable + approved = unchecked.** The rover's C1 ("the exploration sample is a
  subsystem") passed review but was *false* for configurations with negative D_slow (the
  sample's start distance was not positive). Falsify had marked it UNTESTABLE; only planning the
  proof exposed it. TR.1 then correctly reopened C1 when the sample changed.
- **Proof shape for the rover (685 lines)**: code level = reuse of fixmat's internal lemmas
  (mat_mul_spec / partial, mat_add_total / exact) and cmdlink's step_spec; system level = one
  structure invariant on top of cmdlink's (via the link refinement R20); R17 needed a
  *partial-correctness* version of the Rust cycle (if it returns, it matches the model), because
  the position bounds that make it total come from the model invariant reached through R17 itself.
  R18 then gets those bounds from bounded travel (R16) applied to the model's *next* state.
- omega needs syntactically identical atoms: `generalize` a model expression that appears in two
  forms (cycleModel vs the next state's field) before calling it.

## 11. Liveness and the thread runtime (M5 T5.2c/T5.3c)
- **Fairness is a requirement, not a footnote.** Written as its own `assumption` (a `Fairness`
  value plus a membership `Prop`), the reviewer sees exactly what the scheduler must provide.
  The explorer showed why it matters: with weak fairness for taking the second fork, philosopher
  0 starves while 1 loops pick/take/release forever; without fairness for release, a neighbour
  eats forever; without fairness for the rover's control loop, E-stop presses are never handled.
- **Fair-lasso search is cheap.** All philosopher instances up to n = 4 and the rover sample
  (1,648 states) are checked in seconds; mutants give 3–6 step lassos.
- **The starvation-freedom proof was the classic one**: induction on fork index from the top,
  SF1 for taking, WF1 for releasing, and PSP to keep "i is still hungry" across the holder's
  progress. Building the rules first (Live.lean) made the proof ~120 lines.
- **Test the testers.** loom (every version tried, 0.5.6–0.7.3) reports a C11-impossible outcome
  for `swap` racing a `store` and then a load after `join`; a 10-line reproducer settled it
  before we "fixed" a correct runtime. A mutant that the tests must catch (the lost E-stop
  press) is what shows the remaining tools (shuttle, Miri) actually see the bug.
- `set -o pipefail` + `cargo test … | grep -q` misreports: grep exits early (SIGPIPE) and an
  expected test failure fails the pipeline. Capture output first, then grep.

## 12. Change propagation (M6 T6.4)
- **Requirement quotes are the anchor.** Clause diff + "whose quote is hit" gives the direct set;
  the Lean dependency lists (already in the report for approval hashing) give the indirect set.
  The prediction is conservative (a reworded definition flags all its users); the approval hashes
  then decide what actually needs review, so nothing is re-reviewed needlessly.
- **Rewordings must not cost approvals**: the spec-writer updates only the quote, the Lean is
  byte-identical, the hash is unchanged. In the rover demo R3/R14/R16 kept approval and proof.
- **Containment is the safety net for agents**: after re-derivation, any approved spec that changed
  outside the predicted set (in any doc) is an error, which catches an agent "tidying up" unrelated specs.
- **Baseline needs more than git**: the doc a reqs file was extracted from is often uncommitted.
  Order: current file (hash unchanged = format-only edit) → local snapshot → git history.
- Scope matters for speed: falsifying only the edited doc's changed specs took a propagate run
  from 6.5 min to ~1 min.

## 13. Second and third languages (pdd-ts, Kotlin tier C)
- **A value-oriented subset makes the Lean side trivial.** No `Result` monad, no loops: specs are
  equations about plain functions, and the 11 ledger proofs took ~150 lines.
- **Differential-test the translator, always.** Node vs Lean on random inputs is cheap (6 s) and
  caught a real translator bug (TypeScript's narrowing drops type aliases) on the first run.
- **Choose exact semantics and reject the rest**: bigint ↦ ℤ is exact; `number`, `/`, `.length`,
  `reduce` without init, `===` on objects are rejected with a reason rather than approximated.
- **Generators must make collisions likely**: random strings never collide, so "a removed id hits
  a stored transaction" was untested until strings came from a small pool.
- **Falsify fix**: `∀ t ∈ result, …` was sampled (t random → precondition never holds); bounded
  quantifiers are now decided over the list.
- **Tier C needs the same discipline as tier P**: a planted bug must fail it (79/600 mismatches).

## 14. Multi-tenant databases (PDD.DB, ts/store)
- **State isolation as single-state properties.** "u's answer is unchanged if everyone else's data
  is deleted" (ReadIsolated) and "an op by u leaves restrict v unchanged" (WriteIsolated) are
  equivalent to two-state noninterference (proved once, generically) but testable by plain
  random falsification. Three planted bugs (unlink without owner check, a leaking query, unstamped
  rows) were each caught.
- **"Secrets never reach a client"** = every query is invariant under blanking the secrets.
- **One requirement per operation.** A conjunction over five operations made one huge test that
  timed out; split, each runs in seconds and a failure names the operation.
- **Preconditions like "the database is integral" make random tests weak** (R3d missed a bug that
  R6d caught): integrity needs its own generator.
- Proof pattern: bridge `==` to `decide (=)` once (`ownedBy_eq`), then every isolation proof is a
  `rw` chain of the PDD.DB row lemmas; integrity proofs track the witness item of each row.

## 15. pdd-ts v1
- **Resolve names by declaration, not by string**: once packages import each other, two packages
  define `AccountType`; keying everything by the TypeScript declaration node made imports trivial.
- **Follow TypeScript's narrowing only where it maps to Lean**: `if (x === undefined) return …`
  and ternaries become `match`; anything else TypeScript narrows (fields, `&&` chains) is rejected
  with a hint, instead of producing Lean that fails to typecheck later.
- **Division needs a visible guard**, and a guard on a `let` only counts if nothing reassigns it
  afterwards (a loop reassigning the divisor after the check was correctly rejected).
- **Loops as folds over accumulator tuples** made loop code as easy to prove as reduce code
  (`foldl_if`, `foldl_sum_count` lemmas).
- **Random testing still misses narrow bands** (75% vs 80% threshold): planted-bug runs are what
  reveal where generators need help; the proof is the backstop.
- Test-directory cleanup in zsh: an unmatched glob aborts the whole `rm`, leaving files behind.

## 16. Language-agnostic SQL and effects (TP.8)
- **Split by what varies.** The meaning of SQL (PDD.SQL), its proof library (PDD.SQLLemmas), typed
  query ports and the effects monad (PDD.Eff) are language-agnostic Lean; only translators and
  bindings (pdd-ts, bind-ts) are per language. A Kotlin binding would reuse every Lean piece.
- **A deep embedding + one evaluator** made generic lemmas possible (cascades only shrink, UPDATE
  result, single-table SELECT), and the differential check keeps the evaluator honest: it found
  SQLite's "NOT NULL/CHECK before conflict resolution" rule.
- **Define for proofs.** Redefining `rowsOf`/`setRows` by plain recursion (same semantics, rechecked
  against SQLite) turned awkward `find?`/`map` proofs into one-line simps; named table definitions
  (`table_accounts`) let `simp` evaluate the schema.
- **First end-to-end proof over real code + SQL (D1)** needed ~60 lines once the generic lemmas
  existed: unfold the run, split the two query outcomes, apply exec_update_eq /
  exec_delete_shrinks / mem_runSelect_single, then case on the row.
- Generated-code bugs hide in degenerate cases: a port method with no parameters produced
  `fun => …`; Lean's error recovery let 78 of 80 conformance cases still "pass".

## 17. Schema migrations and checked SQL in a brownfield app (TP.13)
- **Pin across the migration.** Old code on an old-schema database vs new code on its migrated copy
  tests the refactor *and* the migration on every random case.
- **Rename, don't reinterpret.** Moving money to cents under new column names (`*_cents`) made every
  missed reference fail loudly ("no such column") instead of being silently 100× off.
- **Generated code needs drift guards in the app's own tests:** schema.sql vs the real schema, the
  view's expression vs the proven query, the generated driver vs queries.sql.
- **Prove expression-level facts generically.** Q4 needed no join reasoning: every output row of a
  plain SELECT is its select list evaluated on one joined row, so two columns of the same row are
  related by evaluating both on one environment.
- **Rewrite with equations, not generalize,** when later unfolding re-exposes the term
  (`cases h : lookup … ` instead of `generalize lookup … = x`).

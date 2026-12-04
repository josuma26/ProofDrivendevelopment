# Tasks

Legend: `[ ]` todo · `[~]` in progress · `[x]` done · 🔒 blocked on approval

## M0 — Toolchain & smoke test
- [x] T0.1 Approve design decisions (all approved except D5 — deferred)
- [x] T0.2 Install elan/Lean 4, create Lake project with pinned Mathlib
- [x] T0.3 Install Charon + Aeneas (script in `tools/setup.sh`), add Aeneas Lean lib as dependency
- [x] T0.4 Write `rust/factorial` (u64, checked mul; recursive + iterative)
- [x] T0.5 Extract to `examples/factorial/Gen/Factorial.lean` via Charon/Aeneas
- [x] T0.6 Hand-write spec + proof: returns `n!` when `n! ≤ U64.max` (recursive + iterative)
- [—] T0.6b Overflow behaviour — dropped; factorial frozen as M0 smoke test (A1/A2 deferred)
- [x] T0.7 `tools/pdd check`: one command that extracts + builds + reports

## M1 — PDD framework & design format
- [x] T1.1 Define derived `reqs.md` format: stable req IDs, quoted source span, kind (behavior/assumption/definition), status
- [x] T1.2 Write `design/factorial.md` free-form (no template)
- [x] T1.2b Requirement extractor (part of spec-writer): free-form doc → `reqs.md`; stable IDs across edits via span matching
- [x] T1.3 Spec notation: reuse Aeneas `⦃ ⦄` triples (no new notation needed); `Implements`/`ImplementsTotal`/`Equivalent` in `PDD.Refine`
- [x] T1.4 `PDD.Trace`: `@[design "file#Rn"]` attribute + report of which clauses are covered/proven
- [x] T1.5 `PDD.Refine` (backend-agnostic interface; Aeneas is first instance): refinement relation between Rust model and abstract Mathlib model
- [x] T1.6 Coverage report: every extracted requirement ↔ ≥1 proven theorem
- [x] T1.7 Approval gate: `tools/pdd review|approve|pending`, approvals invalidated on spec change

## M2 — Agent skills
- [x] T2.0 lean-prover only works on `tools/pdd pending` (approved, unproven) specs
- [x] T2.1 Survey: settled in practice: Aeneas `step`/`scalar_tac`/`simp_all`/`omega` + Mathlib cover every proof so far (≈5k lines); LeanCopilot-style search not needed yet. Lessons live in the lean-prover playbook
- [x] T2.2 `skills/lean-prover`: loop (write → `lake build` → read errors → fix), tactic playbook, no-`sorry` rule
- [x] T2.3 `skills/spec-writer` (evaluated on 8 docs incl. elicitation, protocols, liveness, change propagation) (v0 written in M1; needs evaluation on more examples): English clause → Lean statement, plus back-translation to English for review
- [x] T2.4 Binary search example: design + Rust + agent-generated spec + agent proof (R2, R4 proven; mutation caught)
- [x] T2.6 Falsification step: `tools/pdd falsify` — eval extracted Lean / proptest Rust against specs before proving

## M3 — Ambiguity elicitation
- [x] T3.1 Ambiguity checklist (quantifiers, overflow, ties, empty input, termination, units) in spec-writer
- [x] T3.1b Flag un-extractable prose: vague/untestable statements, unclear if normative vs. explanatory, missing scope
- [x] T3.2 `design/<x>.ambiguities.md` format: question, options, candidate Lean for each
- [x] T3.3 Dijkstra: vague / medium / precise design docs; verify questions raised shrink with precision (6→4→2; see notes/m3-elicitation-results.md)
- [x] T3.3b Executable reference models (decidable oracle + equivalence proof) for unbounded quantifiers; dependent generators from assumptions
- [x] T3.3c Vacuity check: warn if a spec also holds for a trivial result (`[]`, `none`, 0)
- [x] T3.4 Dijkstra Rust impl + proofs against precise spec (12/12 proven by a separate lean-prover session)

## M4 — Matrix library
- [x] T4.1 Numeric type: Q47.16 fixed point (i64, floor rounding), per design doc
- [x] T4.2 Design doc with linear-algebra theorems (`design/fixmat.md`, free-form)
- [x] T4.2b spec-writer on fixmat: 22 reqs, 16 obligations + 3 predicates against Mathlib `Matrix ℚ`; falsify all PASS; A1 (mul assoc **false**, counterexample → claim dropped), A2 (intermediate i128 panic → allowed), A3 (diagram conceptual), A4 (shape mismatch unspecified) resolved; approved
- [x] T4.3 Rust impl in Aeneas subset (`rust/fixmat`, extracted); refinement to Mathlib `Matrix` via `realMat`/`toMat` (release `overflow-checks = true`, A5)
- [x] T4.4 Prove all clauses: 16/16 fixmat obligations proven (`examples/linear_algebra/Proofs/Fixmat.lean`), incl. partial-correctness layer (`loop_partial`)
- [x] T4.5 Promote total mul correctness (`mat_mul_spec`, no panic when all i128 prefix sums fit) to a requirement

## M5 — Phase 2: concurrency (D5 approved: LTS protocol models + actors)
- [x] T5.0 Maintain `notes/aeneas-limitations.md` (ongoing habit; up to date through cmdlink)
- [x] T5.1 Survey backends for concurrency (notes/concurrency-survey.md): LTS/Leslie/Veil (protocol), actors+Aeneas / Verus / Iris-Lean / RefinedRust (impl), loom/shuttle (testing)
- [x] T5.2 D5 approved (Phase 2a: LTS + actors; 2b shared memory deferred)
- [x] T5.2a `PDD.LTS`: LTS, Reachable, Invariant, DeadlockFree, inductive-invariant rule, refinement + invariant transfer, ExecLTS, BFS `explore` with traces, `invariant_of_closed` / `deadlockFree_of_closed` (model checking as proof)
- [x] T5.2b `#pdd_explore` + falsify integration (small-scope instantiation of `∀ n`); deadlocking mutant caught with a 2-step trace
- [x] T5.2c Liveness: PDD.Live (fair executions, `LeadsTo`, WF1/SF1/PSP/well-founded rules; fair-lasso search in `#pdd_explore`). Philosophers starvation freedom R10 (+R11 fairness, R12) and rover E-stop response R22 (+R21) proven; mutants without the needed fairness give lassos
- [x] T5.2d Actor refinement: Rust step function (Aeneas) implements an LTS action (done in cmdlink R25; the runtime part is T5.3c)
- [x] T5.3a Dining philosophers: design → 10 reqs → specs, falsify exhaustive n=2..6 (mutant deadlock caught), E1/R2/R7/R8 proven for all n ≥ 2 (R7 inductive invariant, R8 highest-held-fork argument); R9/R10 liveness deferred (A1 fairness)
- [x] T5.3b cmdlink (producer/consumer + security, for M6) — reviewed (delegated; R3 rejected+revised, R25–R27 added) and **all 20 obligations proven** (643 lines): bounded ring-buffer queue, gate (auth, replay, validation, E-stop latch), controller step in Rust; 25 reqs: code-level refinement (R11–R16) + system invariants vs an attacker (R17–R23); falsify caught a planted i64::MIN DoS, exploration exhaustive for 27 parameter combos (≤ 28k states), replay/auth mutants caught with attack traces; A1 (flooding starves operator) accepted as limitation (R24)
- [x] T5.3c Actor runtime `rust/rover_rt` (Mutex queue + atomic E-stop around verified `rover::cycle`), `tools/pdd runtime-test`: loom (queue, all interleavings, preemption ≤ 3), shuttle random+PCT (incl. E-stop), lost-press mutant caught, Miri 16 seeds. loom mis-models an RMW racing a store (notes/loom-rmw-reproducer.rs), so the E-stop flag is covered by shuttle/Miri only
- [x] T5.2e Framework: `SubsystemOf` + `@[pdd_explore_model]` (finite samples of infinite systems), multi-parameter small scope, honest vacuity check (no `Inhabited` → unavailable instead of false VACUOUS?), `pdd report` lists axioms in extracted code

## M6 — Robot simulator & change propagation
- [x] T6.1 Rover design doc (design/rover.md) with deliberately vague safety requirements + component and state diagrams
- [x] T6.2 Elicitation: 4 questions (E-stop latch, slowing zones, obstacle assumptions, closed world) answered and folded into the doc; 20 reqs + C1; delegated review (G1–G5)
- [x] T6.3 rust/rover on fixmat (kinematics) + cmdlink (commands), linked to their verified extraction; **all 17 obligations proven** (685 lines): code refinement, E-stop latch, slowing, no collision, speed limits, operator-only motion, bounded travel, Rust rover refines the model (R17) and never crashes (R18)
- [x] T6.4 Change propagation: `tools/pdd impact | propagate | watch` (clause diff vs. extracted version, quote + Lean-dependency impact, work order, containment check, scoped falsify, broken-proof list). Rover demo: 4 edits (margin strengthening, 2 rewordings, 1 new sentence) → R13 re-derived + re-proven, R23 added + proven, R3/R14/R16 quote-only (approvals survived), containment held

## Follow-ups (post-MVP)
- [x] TR.2 `tools/pdd approve` takes several requirement ids/docs in one call (one report rebuild); unknown ids are reported
- [x] TF.4 Falsify: bounded quantifiers `∀ x ∈ l, …` are decided over the list instead of sampling x (also when normalisation reorders hypotheses)
- [x] TF.3 UNTESTABLE on a `kind: assumption` requirement is shown as expected (review + report)
- [x] TF.2 Falsify verdicts persist (.lake/falsify/results.json, keyed by spec hash); review shows them (⚠ NOT TESTED / never run / stale), report counts approved-but-untested obligations (currently 14: relational steps and refinement statements)
- [x] TR.1 Approval hashes cover the definitions a statement depends on (transitively within the spec namespace); today editing `Step`/`system` does not invalidate approvals of invariants about them (found in cmdlink review, F5) — lessons-driven, see notes/lessons.md
- [ ] T3.5 A* with admissible-heuristic assumption (punted from M3)
- [x] T3.4b Dijkstra precise: regenerated by agent (A1/A2 resolved, oracles O1–O5 + generator), falsify 12/12 PASS, approved, all 12 proven
- [x] TF.1b factorial falsify: 913 s was contention with a parallel session; real cost 262 s = two 90 s edge timeouts (n! for huge n). Edge phase now waits timeout/3 (a timeout there is only ever PASS*): 90 s. `--verbose` prints a per-batch timeline
- [x] TF.1 Falsify performance: one Lean file per (doc, phase), phases in parallel, `pdd_case` progress streaming + watchdog (dijkstra_precise >90 min → 87 s; fixmat 18 obligations in 20 s)
- [ ] TC.1 `PDD.Cost` iteration-bound semantics for `loop`; prove binary_search R5 (log₂ n + 1 iterations)
- [ ] TC.2 Tick translation of generated Lean into a cost monad + erasure theorem (for nested loops / matrix lib)
- [x] TD.1 Diagram extractor: `tools/pdd diagrams` → design/<x>.diagrams.json (flowchart, state, sequence, class)
- [x] TD.2 Checks: UNDEFINED / UNDIAGRAMMED / UNLABELED / CONFLICT / CLOSED? / ROLE?
- [x] TD.3 Architecture conformance: `--code` checks the closed-world diagram against Charon's call graph (mutant caught)
- [x] TD.4 Multi-component example: the rover (command link → planner → supervisor → motor → kinematics)
- [x] TA.1 Coverage check (`tools/pdd panics`): every `fail` path in extracted code ↔ some requirement (or flagged)


## M7 — Finance app (long-term goal; tracking note: notes/finance-app.md)
- [x] T7.0 Prerequisites: pdd-ts (R2.6) ✔, Kotlin tier C (R2.7) ✔, DB-state modelling ✔: PDD.DB (ReadIsolated / WriteIsolated / Preserves, single-state so falsify can test them; noninterference theorem; row lemmas) and `ts/store` (items with secret tokens, accounts, transactions; link/unlink/status/put/sync/queries) — 15/15 proven: integrity per operation, no hijacking, read + write isolation, tokens never reach clients, complete unlink, write authorisation. 3 planted security bugs caught
- [ ] T7.0c Falsify generator for *integral* databases (R3d did not catch an unstamped-rows bug on its own; R6d did)
- [x] T7.0b pdd-ts v1: imports (within/between packages, dependency-ordered extraction), `T | undefined` ↦ Option (narrowing by early return/ternary ↦ match, `??`, `find`; field narrowing rejected with a hint), guarded division (literal, if/?:/&&/early-return guards; `let` divisors only if not reassigned after the guard), generics, `for…of` + `let` accumulators ↦ foldl (tuples), assigning `if`s. `ts/budget` 7/7 proven; `ts/store` now imports the ledger. Recursion still rejected
- [ ] T7.0d Falsify: targeted generators for line-level properties (a 75%-vs-80% threshold mutant in budget slipped through random testing; proofs catch it)
- [ ] T7.1 Design docs (component + state diagrams): verified core, Plaid item lifecycle, sync protocol, security; elicitation of the open questions
- [ ] T7.2 Verified core in TS: money, net worth, transaction views, sync reconciliation, authz policy
- [ ] T7.3 Trusted shell: HTTP API, Plaid client, Postgres with encrypted tokens; integration + mutant tests
- [ ] T7.4 Security review (threat model ↔ requirements), README section

- [x] T7.5 Review of maxly/finance-dashboard (c972b68): design reconstructed and revised with the owner (design/findash.md: multi-user service, Coinbase API); model of the current code in pdd-ts (ts/findash), intended rules in Lean (Spec.Findash), falsify counterexamples replayed on the real code (findash-harness): **8 bugs confirmed** (Q1 double-counted reconnects, Q2 lost transactions, Q3 rules un-exclude, Q4 split share > charge, Q5 loose budget parsing, Q7 allocation ≠ assets, Q9 connections by name, Q10 edits lost across syncs), 2 refuted (Q6, Q8). Report: notes/findash-bugs.md
- [x] T7.5b findash fixes (repo branch pdd/design-and-fixes, b583405): design doc in the repo (docs/system-design.md), 8 bugs fixed with 11 regression tests (99/99 tests, typecheck, lint, format, build green); model of the fixed code proven (Q1–Q10, Proofs.Findash), model ≡ code checks 5/5; gaps G1–G12 in notes/verification-gaps.md
- [ ] T7.5c Close verification gaps for findash: G3 random-sync differential, G4 keyed tables, G9 link-before-disconnect, G7 regex/parsers, G6 dates (see notes/verification-gaps.md)
- [x] TP.1 Provability tooling: `tools/pdd provability <dir>` (tools/pdd-ts/provability.mjs + features.json): per-function blockers → feature/recipe, classes provable/framework/refactor/mixed/shell/ui (transitive), refactor estimate by recipe. Control: our ts/ packages 100% provable. findash baseline: notes/findash-provability.md
- [x] TP.2 Skill `provable-refactor` (workflow + recipes R1–R12 keyed to blocker kinds)
- [x] TP.3 Dates prelude `ts/prelude` (LocalDate/Instant, Hinnant conversions, addMonths clamp, ISO, explicit offset; ≡ JS Date on 41,743 days; P1, P2, P5–P7 proven, P3/P4 round trips open: G13) and string prelude in pdd-ts (PDD.Str, JS semantics)
- [x] TP.4 Regex subset: PDD.Regex (Matches semantics, derivative matcher proven equivalent: accepts_iff; chars_of_matches, length_of_matches, test_anchored), tools/pdd-ts/regex.mjs (parser ≡ JS RegExp on 30,000 random tests; precise rejections), `.test` on literals/top-level consts; ts/regexdemo: 2 parser properties proven
- [x] TP.5 Effects: ports (interfaces → structures over σ), PDD.Eff.M = StateT σ (Except String), async/await (←), throw/try-catch, let mut, for…of/break/continue, push, `let some x := x | …` narrowing, builtins via @pddBuiltin (range); scripted-port conformance (Node ≡ Lean). ts/effdemo (paginated sync) extracted + 40 cases. Proof library for effectful loops open (G15)
- [x] TP.6 pdd-sql (tools/pdd-sql, PDD.SQL deep embedding + evaluator; `tools/pdd sql <dir>`): sql/findash_core (5 tables, 8 queries incl. LEFT JOIN/GROUP BY/upsert/cascade/CHECK) ≡ SQLite on 2,400 random cases; mutants caught; the differential check found a real semantics subtlety (NOT NULL/CHECK before conflict resolution). Proof library (G16) and TS bridge (G17) open
- [x] TP.7 findash re-measured (notes/findash-refactor-estimate.md): 5,423 lines of business logic; staged recipes S0→S5 take provable from 94 lines (2%) to 3,572 (66%); the jump comes at R2 (SQL into named queries); ~1,100 lines need R3 redesign, ~750 stay shell. `--assume` what-if option in the tool
- [x] TP.8 Language-agnostic SQL & IO layers: PDD.SQLLemmas (generic query lemmas), PDD.Eff reasoning (Ok, ok_bind, ok_forIn), pdd-sql typed query ports in Lean (rows, decoders, Queries/ofDB; nullability inferred and checked) + language-neutral JSON; TypeScript binding (bind-ts.mjs); pdd-ts @pddType/@pddPort. findash_core D1 (Q1: no open account of a disconnected connection) proven end to end over TS + SQL
- [x] TP.9 Generic SQL lemmas for upserts (all three outcomes), inner joins and aggregates; PDD.Eff consequence rule (ok_mono); findash_core D2/D3 (Q3: rules never un-exclude, never touch manual overrides) proven end to end over the TypeScript loop + the upsert SQL, and the original buggy query shown to violate D2; pdd sql regenerates bindings
- [ ] TP.10 LEFT JOIN / GROUP BY lemmas, generic column lookup, key-uniqueness invariants (G16); early return in loops (G15); second binding (Kotlin/Python)
- [x] TP.11 findash refactor, slice 1: finance-dashboard `src/core` (portfolio, connections) extracted from the app (ts/findash_app) and A1–A3 (Q1, Q7, Q9) proven on it; behaviour pinned old ≡ new; pdd-ts accepts a linked app source dir
- [x] TP.12 findash refactor, slice 2: sync plan (S1–S3 = Q2, Q10) and rule decisions (R1–R3 = Q3) in the app's src/core, proven; executors pinned old ≡ new
- [x] TP.13 findash slice 3: money as INTEGER cents in the whole schema (one-time migration with backup); pdd-sql sync bindings (`--sync`, binding.json) and nullable `:name?` parameters; the app's core writes through checked queries (sql/queries.sql); S4 (sync writes keep every added transaction) and Q4 (split share never more than the charge) proven; generic SQL lemmas (column lookup, plain SELECT rows, upsert cases, names, delete)
- [x] TP.14a Spec review (delegated): 42 specs approved after falsify/witness checks; regexdemo#R2 strengthened to the design; findash Plaid mapping into the core (M1-M3 proven); pdd-ts: conditional branches take the conditional's type
- [x] TP.14b Month figures and drill-downs in the app core (MS1–MS4, Q6 proven, approved); checked periodTxns query; pdd-sql escapes keyword parameter names
- [x] TP.14c One spending definition across the app (SP1–SP4 proven, approved); pdd-ts escapes all Lean reserved words
- [x] TP.15 pdd-ts v2 (G25): imperative pure functions (Id.run do: push, break/continue, early return, ++, in-place sort of locals), `null` as Option (never mixed with undefined; kind-checked tests), one-level `?.`, object destructuring (declarations, parameters, callbacks), sorting with -1/0/1 comparators (stable mergeSort), `xs.length` vs 0 and `BigInt(xs.length)`; ts/lang2 conformance package; provability split into supported/other blockers
- [x] TP.16 pdd-ts: `Map`/`Set` with primitive keys (PDD.JsMap/JsSet: insertion order, in-place set, get/has/keys/values/entries, set/add/delete on locals, for…of incl. [k, v] pairs, new Map/Set from iterables, size via BigInt/=== 0), pairs [A, B]; conformance generates Maps/Sets. `number` stays out (G26)
- [x] TP.17 findash slice 5: accounts drill (AD), net worth history (H1), Assets tab drill-downs (AS1, AS2; a Q6 bug fixed); PDD.JsMap lemmas
- [x] TP.18 Advisor and brief compute net worth and spending through the core (FA1 proven; spending via SP1/MS3)
- [ ] TP.14 findash slice 4: TypeScript lib code in bigint cents (R1) and inline SQL into queries.sql (R2) for budget/spending/month — the large provability step; then the server move
- [ ] T7.6 Spec the multi-user server version of findash (isolation per operation with PDD.DB, Coinbase sync), then prove the fixes

## Round 2 (post-MVP, see PLAN §9 — not started)
- [x] R2.1 Backend dispatch in tools/pdd by directory: rust/ (Aeneas), ts/ (pdd-ts), kotlin/ (conform). (Call-graph conformance for TS: callgraph JSON emitted, not yet wired into `diagrams --code`)
- [x] R2.2 Languages survey (notes/languages-survey.md): TS → tier P via own `pdd-ts` subset extractor; Kotlin/Java → tier C (conformance vs. Lean model) now
- [x] R2.6 pdd-ts v0 (tools/pdd-ts/ts2lean.mjs): subset → Lean + testing companion (derived Arbitrary, small Int/String pools), Node≡Lean check on every extract, rejections with reasons. `ts/ledger` through the full pipeline: 11/11 proven, falsify catches planted bugs
- [x] R2.7 Kotlin tier C: `tools/pdd conform` (pdd-conform.json → Lean vectors → JUnit/Jackson); kotlin/ledger port conforms on 600 vectors, sync mutant caught (79 mismatches)
- [ ] R2.3 MCP server over the pdd CLI
- [ ] R2.4 VS Code plugin (diagnostics, hover, approval panel, CodeLens)
- [ ] R2.5 Tech blog post with diagrams

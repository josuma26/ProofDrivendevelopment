# Proof-Driven Development (PDD)

**Plain-English design docs as the source of truth, with machine-checked proofs that the code
does what they say.**

When AI writes more code than people can read, reviewing the code stops scaling. PDD moves
review up a level: you write (or approve) a free-form design document in English, and the
pipeline

1. **extracts** precise requirements from it, each traced back to the exact sentence it came from,
2. **asks** about anything ambiguous, with concrete candidate meanings, instead of guessing,
3. **formalizes** each requirement as a [Lean 4](https://lean-lang.org) statement and shows it
   back to you in plain English for approval,
4. **tries to break it first**: it runs the real code (or explores the protocol's state space)
   against the spec, looking for counterexamples,
5. **proves** that the Rust code satisfies every approved requirement, with AI agents writing the
   proofs and the Lean kernel checking them.

A requirement counts as done only when it is *approved by a human* and *proven in Lean*, with no
`sorry`, no extra axioms, and no `native_decide`.

```mermaid
flowchart LR
  D["design/x.md<br/>(free-form English + diagrams)"] -->|spec-writer agent| R["x.reqs.md<br/>requirements, traced to quotes"]
  D -->|spec-writer agent| Q["x.ambiguities.md<br/>questions + candidate Lean"]
  Q -->|you answer, doc is edited| D
  R --> S["Spec/X.lean<br/>Lean statements + back-translation"]
  C["rust/x (Rust code)"] -->|Charon + Aeneas| G["Gen/X.lean<br/>functional model of the code"]
  S --> F{"tools/pdd falsify<br/>break it first"}
  G --> F
  F -->|counterexample| Q
  F -->|no counterexample| A{"tools/pdd review<br/>you approve"}
  A --> P["Proofs/X.lean<br/>lean-prover agent"]
  P -->|lake build| K(["✔ approved & proven"])
```

## Status

| Example | What it exercises | Result |
|---|---|---|
| **factorial** | end-to-end smoke test (M0) | 3 statements proven, including the iterative version (predates the approval gate) |
| **binary_search** | loops, invariants, panic freedom, ambiguity ("which index if duplicates?") | R2, R4 proven; R3 open question; R5 (log-time) deferred until there is a cost model |
| **dijkstra** (vague / medium / precise docs) | elicitation: the same code with three levels of doc precision | questions shrank 6 → 4 → 2 as the doc got more precise; the precise doc's questions were real defects, including a contradiction ([results](notes/m3-elicitation-results.md)). All **12** obligations of the precise version are proven: shortest distances, unreachable nodes, no panics, plus 5 brute-force oracles |
| **fixmat** (Q47.16 fixed-point matrices) | linear-algebra theorems over Mathlib `Matrix`, overflow, rounding | **16/16** proven: add/transpose/identity/mul correct, commutativity, associativity of +, identity laws, `(AB)ᵀ = BᵀAᵀ`, 1-ulp error bound, overflow never unnoticed. Falsify showed the doc's claim "multiplication is associative" was **false** under rounding (counterexample), and the claim was dropped |
| **cmdlink** (robot command link: queue, gate, E-stop) | security against an attacker who injects and replays messages; code ↔ model refinement | **20/20** proven: the Rust ring buffer, gate and controller step compute exactly their models and never panic on any input; against every attacker behaviour, for every capacity and speed limit, the queue stays bounded, only operator commands move the robot, no command runs twice, speed stays within limits, stopped means still, and the E-stop always works; the implementation refines the model and never crashes. Falsify caught a planted one-message DoS (`-i64::MIN`); a delegated spec review rejected a too-weak attacker model |
| **rover** (robot simulator, M6) | elicitation of vague safety requirements, diagrams as spec, composing verified crates | deliberately vague doc → 4 questions → precise doc; all obligations proven: E-stop latch (position frozen), E-stop eventually handled (liveness), slowing zones, never hits a (static) obstacle and keeps a safety margin, speed limits, only operator commands move it, bounded travel, its command link inherits every cmdlink security property, the running Rust rover refines the model and never crashes. Its Rust code calls the *verified* cmdlink and fixmat extractions (no axioms). Diagram checks found an undefined component and unlabeled edges; the call-graph check caught a planner→motor shortcut. Change-propagation demo: 4 doc edits → 1 spec re-derived and re-proven, 1 added, 3 rewordings kept their approvals |
| **ledger** (TypeScript, M7 preview) | second language: the pdd-ts backend (strict pure TS subset → Lean), finance core: net worth, spending, Plaid-style sync | **11/11** proven: net worth = Σ signed balances and is additive, spending formula and non-negativity, sync removes/stores/keeps exactly the right transactions, is idempotent (webhook replays) and keeps ids distinct. Planted bugs (investment counted as liability, removed ids re-added) caught by falsify; the translator is checked against Node on every extraction; a Kotlin port is conformance-tested against the same model (tier C) |
| **store** (TypeScript, M7 database layer) | multi-tenant state with `PDD.DB`: tables as values, operations as functions of the authenticated user | **15/15** proven: integrity kept by every operation, no hijacking of another user's item, read and write **isolation** between users, Plaid **tokens never reach a client**, complete unlink, writes authorised. Planted bugs (owner check missing, a leaking query, unstamped rows) caught by falsify |
| **budget** (TypeScript, pdd-ts v1) | loops, optional values, guarded division, cross-package imports | **7/7** proven: spending equals the ledger's rule (loop vs. filter/reduce), percent rounded down (exact bounds), over/near thresholds, remaining for the first matching budget, average |
| **philosophers** (dining philosophers) | concurrency at the protocol level: transition systems, deadlock | mutual exclusion and deadlock freedom proven **for every table size n ≥ 2**; the naive "left fork first" mutant is caught with a 2-step deadlock trace; under a stated fairness (strong for the second fork, weak for release) **starvation freedom is proven** for every n ≥ 2; with only weak fairness the explorer prints the starvation loop |

`tools/pdd report` currently shows 119 proven statements and 0 errors (about 4,100 lines of
proof). See [TASKS.md](TASKS.md) for milestones M0–M6 and [PLAN.md](PLAN.md) for the design
decisions (D1–D9).

## A worked example

The fixed-point matrix doc ([design/fixmat.md](examples/linear_algebra/design/fixmat.md)) says:

> **mul**: … Each entry is computed exactly and rounded **once** to the fixed-point grid (rounding down).

The spec-writer turns that into requirement **R11** in [design/fixmat.reqs.md](examples/linear_algebra/design/fixmat.reqs.md),
with the quote attached, and into a Lean statement against Mathlib's matrices over ℚ:

```lean
/-- R11: whenever multiplying an `m × k` by a `k × n` matrix returns (without panicking), it
returns `m·n` entries, and each entry is the exact product of the two real matrices at that
position, rounded down to the 2⁻¹⁶ grid: raw entry = ⌊exact · 2¹⁶⌋. (Says nothing about *when*
it may panic — see R12/A2.) -/
@[req "fixmat#R11"]
def R11 : Prop :=
  ∀ (a b : Slice I64) (m k n : Usize), Shape a m k → Shape b k n →
    ∀ v, fixmat.mat_mul a b m k n = .ok v → v.val.length = m.val * n.val ∧
      ∀ i j, toMat v.val m.val n.val i j =
        ⌊(realMat a.val m.val k.val * realMat b.val k.val n.val) i j * 2 ^ 16⌋
```

You review the quote, the restated requirement, the English back-translation (the docstring)
and the Lean side by side (`tools/pdd review`), then approve. The prover writes
`theorem Spec.Fixmat.R11_proof : Spec.Fixmat.R11` against the code extracted from
[rust/fixmat](examples/linear_algebra/rust/fixmat/src/lib.rs). If the doc or the spec changes, the approval and the proof
status are invalidated automatically.

The same doc also claimed "multiplication is associative". Falsification found
`A = 3·2⁻¹⁶, B = 0.5, C = 2.0`: `(A·B)·C` gives `2·2⁻¹⁶` but `A·(B·C)` gives `3·2⁻¹⁶`. That
went back to the author as a question ([design/fixmat.ambiguities.md](examples/linear_algebra/design/fixmat.ambiguities.md))
instead of becoming an impossible proof obligation.

## Repository layout

The repository is the framework plus examples. Each example is self-contained: its design, its
code, its specs and its proofs live in one directory, so it can be read, copied or referenced on
its own.

```
PDD/           the PDD Lean framework (see below)
tools/         the `pdd` CLI (bash + Python) and the translators (pdd-ts, pdd-sql)
lib/prelude/   the TypeScript prelude (dates, effects), shaped like an example
examples/<x>/  one example:
  design/        English design docs (source of truth) + derived files per doc:
                 <d>.reqs.md (requirements), <d>.ambiguities.md (questions),
                 <d>.approvals.json (your approvals; written only by tools/pdd)
  rust/ ts/ sql/ kotlin/   the code under verification, one directory per crate/package/database
  Gen/           extracted code: functional Lean model of each crate/package (generated, never edited)
  Spec/          specs: one @[req]-tagged Lean statement per requirement
  Proofs/        proofs of the approved specs
.agents/skills spec-writer, lean-prover and provable-refactor agent skills (also .claude/skills)
notes/         lessons learned, experiment results, Aeneas limitations, verification gaps
```

Lean module names do not mention the example (`Spec.Factorial`, `Gen.TS.Ledger`, `Proofs.Rover`):
`tools/pdd` generates one Lake library per example (the `units` block of `lakefile.lean`) and the
modules `Spec`, `Gen`, `Proofs` that import them all. A new example needs no registration.

| Example | Shows |
|---|---|
| `examples/factorial` | the smallest end-to-end run: Rust, spec, proof |
| `examples/binary_search` | an assumption (sorted input) stated in the design and carried by the spec |
| `examples/dijkstra` | the same algorithm from a vague, a medium and a precise design doc |
| `examples/linear_algebra` | fixed-point matrices (`fixmat`): rounding, a refuted associativity claim |
| `examples/robot` | a rover with a verified command link (`cmdlink`), diagrams, a thread runtime tested with loom/shuttle/miri |
| `examples/philosophers` | liveness and deadlock freedom over a labelled transition system |
| `examples/ledger`, `budget`, `store` | TypeScript (pdd-ts); the ledger also has a Kotlin port checked by conformance; the store is a database layer over PDD.DB |
| `examples/regexdemo` | regular expressions in the TypeScript subset |
| `examples/ts_features` | pdd-ts language features, each checked Node ≡ Lean |
| `examples/findash` | a real app (finance-dashboard): its core TypeScript, its SQL and its multi-user isolation, proven; the app's code is linked in (see its README) |

## Getting started

Requirements: [elan](https://github.com/leanprover/elan) (Lean 4 toolchain, pinned in
`lean-toolchain`), rustup, opam, GNU make (`brew install make` on macOS). Disk: about 5 GB for
Mathlib and about 2 GB while building Charon.

```bash
tools/setup.sh          # pinned Charon + Aeneas into ~/.pdd-tools, prebuilt Mathlib, builds Gen
tools/pdd check         # extract all crates, build everything, print the coverage report
```

## The `pdd` CLI

| Command | What it does |
|---|---|
| `tools/pdd check [crate…]` | extract Rust → Lean, build specs and proofs, report |
| `tools/pdd extract [crate…]` | Charon + Aeneas only |
| `tools/pdd report` | requirement ↔ approved spec ↔ proof coverage; flags STALE quotes, missing specs, unproven items |
| `tools/pdd review [doc] [--list]` | four-way view (quote ↔ requirement ↔ back-translation ↔ Lean); approve or reject with a note |
| `tools/pdd approve doc[#Rn]` | approve non-interactively |
| `tools/pdd pending [doc]` | approved but unproven items (the prover's work queue) |
| `tools/pdd falsify [doc] [--all]` | search for counterexamples before proving (details below) |
| `tools/pdd panics` | every panic path in the extracted code must be covered by a requirement or an explicit "on violation" note |
| `tools/pdd diagrams [doc] [--code]` | extract Mermaid diagrams and check them (undefined components, unlabeled edges, conflicts, closed-world reading); `--code` checks the Rust call graph against the component diagram |
| `tools/pdd reject doc#Rn "why"` / `approve … --by --note` | record review decisions, including delegated reviews |
| `tools/pdd conform [module…]` | tier C for JVM code: vectors generated by the Lean model, replayed by the module's JUnit test |
| `tools/pdd impact <doc>` | after editing a doc: which sentences changed, which requirements must be re-derived, which Lean dependents to re-check, which new sentences need extracting; writes the work order `<example>/design/<doc>.changes.md` |
| `tools/pdd propagate <doc> [--done]` | after re-derivation: **containment** (no approved spec outside the predicted set changed), falsify what changed, list broken proofs and specs to review |
| `tools/pdd watch [doc…] [--agent CMD]` | re-run `impact` on every save; with `--agent`, hand the work order to an agent and then run `propagate` |
| `tools/pdd migrate` | upgrade approvals to the dependency-aware hash (approvals cover the definitions a statement uses) |

### Falsification ("break it first")

Proof errors are a poor way to learn that the code or the spec is wrong. Before any proof,
`tools/pdd falsify` evaluates every obligation:

- **Code-level specs** run the extracted Lean model on random inputs ([Plausible](https://github.com/leanprover-community/plausible)):
  small values first (a timeout there means real non-termination), then edge values (0, max,
  near-overflow). Custom `@[pdd_gen]` generators produce valid inputs (e.g. matrices of
  consistent shapes), and `@[pdd_oracle]` brute-force checkers make "for all paths…" statements
  testable (each oracle's correctness is itself a proof obligation).
- **Vacuity check**: the code is replaced by a trivial result (`[]`, `0`, `none`). If every spec
  about a function still passes, the requirements don't pin it down.
- **Protocol-level specs** (`Invariant` / `DeadlockFree`) are explored breadth-first, and a
  violation is reported as a readable trace. "For all n" statements are checked for n = 0…6
  (the small-scope hypothesis).
- All obligations of a doc run in one Lean process per phase, with phases in parallel and a
  watchdog for diverging cases. A 12-obligation doc takes under 90 s.

Outcomes: `PASS`, `PASS*` (edge phase inconclusive), `COUNTER` (with the counterexample),
`DIVERGE?`, `VACUOUS?`, `UNTESTABLE`.

## The PDD Lean framework (`PDD/`)

| Module | Provides |
|---|---|
| `Trace` | `@[req "doc#Rn"]` attribute linking a Lean statement to a requirement; `#pdd_report` (what is approved, proven, missing) |
| `Refine` | two-layer specs: `Implements`, `ImplementsTotal`, `Equivalent` relate Rust functions to abstract models (Mathlib) |
| `Falsify` | makes Aeneas triples `f x ⦃ r => P r ⦄` and partial-correctness statements decidable; random generators for Rust scalars and slices |
| `Exec` | testing variants of specs: oracles, generators, quantifier normalisation, `decide` wrapping, trivialisation for vacuity, `pdd_case` streaming |
| `LTS` | labelled transition systems: `Reachable`, `Invariant`, `DeadlockFree`, inductive-invariant rule, refinement with invariant transfer; executable systems with BFS exploration and exhaustive-search-as-proof (`invariant_of_closed`) |
| `Live` | liveness: fair infinite executions, `LeadsTo` under weak/strong fairness, proof rules WF1, SF1, PSP, well-founded chains; fair-lasso search (Emerson–Lei) finds starvation loops |
| `LTSExec` | `#pdd_explore`: falsify protocol requirements by state-space search; small-scope instantiation of `∀ n : ℕ` and of `@[pdd_values]` parameters; `@[pdd_explore_model]` finite samples of infinite systems (soundness = a `SubsystemOf` obligation) |

Specs are written against abstract models (`Nat.factorial`, Mathlib `Matrix`, shortest paths,
transition systems) and never against backend internals, so a future backend (another language,
another verifier) only has to replace the refinement proofs.

## Agent skills (`.agents/skills/`)

- **spec-writer** turns a design doc into requirements, ambiguity questions and Lean statements.
  It works from an ambiguity checklist (quantifiers, overflow, ties, empty input, termination,
  units, fairness…), diagram rules (every component defined, every edge meaningful,
  closed-world reading), testability rules (oracles, generators, no vacuous specs) and protocol
  rules (transition systems, liveness under explicit fairness). It never approves on the user's behalf.
- **lean-prover** proves *only* approved, pending items, never edits specs, generated code or
  the design, and stops with a counterexample when a spec looks false. Its playbook collects what
  worked: Aeneas `step`/`scalar_tac`, loop invariants, a partial-correctness layer for "if it
  returns v, then …", flat-index ↔ (row, column) lemmas, path libraries for graph proofs,
  inductive invariants and extremal arguments for protocols.

Both are plain Markdown skills: any agent harness that loads skills (Claude Code via
`.claude/skills`, pi via `.agents/skills`) can use them. To prove a doc with a fresh agent:
approve its specs, start a session in the repo, and ask it to use the lean-prover skill on
`tools/pdd pending <doc>`.

## Languages

| Language | Tier | How |
|---|---|---|
| Rust | **P** (proved) | Charon + Aeneas extract safe Rust to Lean (`<example>/rust/<crate>`) |
| TypeScript | **P** (proved) | `tools/pdd-ts`: a strict, pure subset translated to plain Lean functions (`<example>/ts/<pkg>`): bigint = ℤ exactly (no `number`), imports between packages, `T \| undefined` = `Option` (narrowing ↦ `match`), `for…of` accumulator loops ↦ `foldl`, division only where the divisor is visibly nonzero, generics; no throw/recursion. Every extraction is differentially checked against Node |
| SQL (any host language) | **P** (proved) | `tools/pdd sql`: a SQLite subset with a semantics in Lean (`PDD.SQL`, checked against SQLite on random databases); generic lemmas (`PDD.SQLLemmas`); typed query ports generated in Lean, plus language bindings (TypeScript: `bind-ts.mjs`) |
| Kotlin / Java | **C** (conformance) | the Lean model generates vectors, a JUnit test replays them (`<example>/kotlin/<module>`, `tools/pdd conform`) |

Effects are shared too: `PDD.Eff` (a state/error monad, ports, `Ok` triples, `bind` and loop-invariant
rules) is what every language's effectful code is translated into; only the translation is
language-specific. Tier T (trusted shells: I/O, threads) applies to every language. See
[notes/languages-survey.md](notes/languages-survey.md) for the survey (KeY, OpenJML, JBMC, SnaKt,
Thales/lakatos, LemmaScript) and why.

## Trust base and limitations

What a "✔ approved & proven" requirement means, and what it relies on:

- **The spec is only as good as your review.** A wrong spec proven correctly is worthless. That
  is why every statement is shown as quote ↔ requirement ↔ back-translation ↔ Lean, and why
  falsification and vacuity checks run before you approve.
- **Aeneas' model of Rust** (via Charon): safe, sequential Rust only. No `unsafe`, interior
  mutability or threads; limited traits and closures. Integer overflow is modelled as a panic
  (Rust debug semantics), so release builds must keep `overflow-checks = true` (fixmat does).
- **The Lean kernel and Mathlib**; no other axioms are allowed in proofs.
- **Fairness assumptions** of liveness requirements are approved as separate `assumption`
  requirements; the scheduler (OS, runtime) must actually provide them.
- **Thread runtimes** (`examples/robot/rust/rover_rt`, marked `NOEXTRACT`) are outside Aeneas' subset. They are
  small, and tested rather than proven: `tools/pdd runtime-test` runs loom (all interleavings of
  the mutex-protected queue), shuttle (random and PCT schedules, including the E-stop), a
  lost-E-stop mutant that the tests must catch, and Miri for data races/UB. loom itself reports
  an impossible outcome for an atomic swap racing a store
  ([reproducer](notes/loom-rmw-reproducer.rs)), so the E-stop flag relies on shuttle and Miri.
- **pdd-ts** (the TypeScript translator) is trusted like Charon/Aeneas. It accepts only a small
  subset (everything else is rejected with a reason), and every extraction runs the same random
  inputs through Node and the extracted Lean (`#guard`); a mismatch fails the extraction.
- **Kotlin/Java code is tested, not proven** (tier C): conformance with the Lean model on random
  vectors, including amounts beyond 64 bits.
- **Not covered yet**: running time (binary search's O(log n) is deferred until there is a cost
  model), proofs (rather than tests) about thread runtimes, and languages other than Rust.

Every Aeneas friction point hit so far is logged in
[notes/aeneas-limitations.md](notes/aeneas-limitations.md).

## Roadmap

- **M5, concurrency** (decision D5): protocol models as transition systems (done: dining
  philosophers), Rust components as actors whose step functions are verified by Aeneas and refine
  the model, a small runtime tested with loom/shuttle, fairness and liveness (all done). See
  [notes/concurrency-survey.md](notes/concurrency-survey.md), including the long-term
  language strategy (stay in Lean, track Iris-Lean, one backend per language).
- **M6, robot simulator**: built on the matrix library, with deliberately vague safety
  requirements ("the robot never moves when the E-stop is pressed"). Covers elicitation,
  invariants, and change propagation (edit the doc, re-derive the affected specs, re-prove).
- **Round 2**: backend adapter interface; JVM languages (feasibility), Python (falsification
  only); an MCP server and a VS Code plugin over the same CLI; a write-up.

## Further reading

- [GOAL.md](GOAL.md): the vision.
- [PLAN.md](PLAN.md): pipeline, design decisions, phasing.
- [TASKS.md](TASKS.md): milestone checklist.
- [notes/lessons.md](notes/lessons.md): what worked and what didn't, per milestone (raw material for the blog post).
- [notes/m3-elicitation-results.md](notes/m3-elicitation-results.md): the elicitation experiment.
- [notes/concurrency-survey.md](notes/concurrency-survey.md): concurrency options and language strategy.

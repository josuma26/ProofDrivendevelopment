# Proof-Driven Development — Plan

## 1. Goal (summary of GOAL.md)
Plain-English design docs (markdown + diagrams) are the **source of truth**. From them we:
1. Derive a formal **Lean 4 specification** (using a framework we build/extend).
2. Flag **ambiguities** and elicit user disambiguation before formalizing.
3. **Prove** that Rust source code satisfies the spec, with agents writing/debugging proofs.

## 2. Pipeline

```
design/*.md ──(Spec agent: extract reqs)──► reqs.md + ambiguity report ──(user answers)──► design/*.md (updated)
     │                                                                  │
     └───────────────(Spec agent)──► spec/*.lean (theorem statements) ◄─┘
src/*.rs ──(Charon + Aeneas)──► gen/*.lean (functional model of Rust)
spec ──(tools/pdd review: USER APPROVES)──► approved specs
approved spec + gen ──(Proof agent)──► proofs/*.lean ──(lake build)──► ✅ / ❌ + feedback
```

Traceability: every spec theorem carries a tag linking back to a design-doc clause
(e.g. `@[design "dijkstra#R3"]`) pointing at an *extracted* requirement, which in turn
anchors to a quoted span of the free-form doc. Edits to that span invalidate exactly the
dependent specs/proofs. Authors never write IDs; the derived `reqs.md` is generated.

## 3. Key Design Decisions (NEED YOUR APPROVAL)

| # | Decision | Proposal | Alternatives |
|---|----------|----------|--------------|
| D1 ✅ | Rust → Lean bridge | **Aeneas** (APPROVED) (via Charon): translates safe Rust to pure Lean 4, active, Lean-native | hax (Lean backend less mature), Verus (not Lean), write our own (huge) |
| D2 ✅ | Rust subset | (APPROVED) Safe Rust, no `unsafe`, limited traits/closures (Aeneas' supported subset) | Expand later |
| D3 ✅ | Spec framework | Thin Lean library `PDD` on top of **Mathlib** + Aeneas `Primitives`: Hoare-style `spec` notation, design-clause tags, refinement relation (Rust model ⊑ abstract model) | Raw theorems only (no framework) |
| D4 ✅ | Spec style | **Two layers**: abstract mathematical model (e.g. Mathlib `Matrix`, graph shortest paths) + refinement proof that Rust impl matches | Direct pre/post on Rust functions only |
| D5 ✅ | Concurrency | **APPROVED 2026-12-01 (Phase 2a):** protocol models as labelled transition systems in Lean (`spec/PDD/LTS.lean`: invariants, deadlock freedom, refinement; executable systems explored by `tools/pdd falsify`), Rust structured as actors whose sequential step functions are verified by Aeneas; runtime trusted and tested with loom/shuttle. Fine-grained shared memory (Verus / Iris-Lean) deferred (Phase 2b, revisit mid-2027). See notes/concurrency-survey.md. *Earlier text:* **DEFERRED.** Aeneas is a proof-of-concept for sequential safe Rust; a more robust approach for concurrency & real-world programs will be chosen later (see §8). Earlier proposal: Aeneas can't do threads. Model concurrent components as **labelled transition systems** in Lean (TLA+-style safety/liveness, deadlock-freedom), with Rust code structured as message-passing actors whose per-step logic is verified by Aeneas | Iris-style separation logic (no mature Lean port), Loom/model-checking only (not proof) |
| D6 ✅ | Design-doc format | (APPROVED) **Free-form** markdown + diagrams. No required structure. Spec agent *extracts* requirements automatically into a derived `design/<x>.reqs.md` (stable IDs, each linked to source text span). Ambiguity check flags passages that can't be turned into requirements | Enforced template |
| D7 ✅ | Ambiguity handling | Spec agent emits `design/<x>.ambiguities.md` with questions + candidate formalizations; spec generation blocks until resolved | Auto-pick most likely interpretation + warn |
| D8 ✅ | Agent skills | Two pi skills: `spec-writer` (English → Lean statements, ambiguity detection) and `lean-prover` (iterative proof w/ `lake build` feedback, tactic playbook, Aeneas-specific lemmas) | Single combined skill |
| D9 ✅ | Toolchain | Lean 4 + Lake, pinned Mathlib & Aeneas versions; Nix or a script for Charon/Aeneas | — |

**Approval gate:** generated specs are surfaced (`tools/pdd review`) as design quote ↔ English
requirement ↔ back-translation ↔ Lean statement. Proof work starts only on approved specs;
any edit to an approved spec invalidates the approval. Approvals live in `design/<x>.approvals.json`.

**Requirement IDs (decided):** stable while the quoted source text still matches; edits make
them STALE and the spec-writer re-anchors them. No markup required in design docs.

## 4. Repo Layout (proposed)
```
design/          # English specs (source of truth)
spec/PDD/        # Lean framework (notation, tags, refinement, LTS)
spec/<Example>/  # generated spec theorems per component
rust/<example>/  # Rust crates
gen/             # Aeneas output (generated, not edited)
proofs/          # proofs of spec theorems
.agents/skills/  # spec-writer, lean-prover (auto-discovered by pi)
tools/           # pipeline scripts (pdd check / extract / prove)
```

## 5. Examples Ladder
1. **factorial** — end-to-end smoke test (overflow semantics forces a decision → good first ambiguity).
2. **binary search / sorting** — loops, arrays, invariants.
3. **Dijkstra** — 3 spec variants: vague ("finds shortest path"), medium, precise (non-negative weights, ties, unreachable nodes). Tests elicitation.
4. **A\*** — admissible heuristic as a spec assumption.
5. **Matrix library** — spec = linear algebra theorems (assoc. of mul, transpose, det properties) refined to Mathlib `Matrix`.
6. **Concurrency** — bounded producer/consumer & dining philosophers: no data race, no deadlock, eventual progress.
7. **Robot simulator** — uses matrix lib; ambiguous safety specs ("robot never moves when E-stop is pressed").

## 6. Milestones
- **M0** Toolchain + factorial end-to-end (manual).
- **M1** PDD Lean framework v0 + design-doc format.
- **M2** Agent skills v0; factorial & binary search generated end-to-end by agents.
- **M3** Ambiguity elicitation loop; Dijkstra variants.
- **M4** Matrix library verified against Mathlib.
- **M5** Concurrency framework + examples.
- **M6** Robot simulator; change-propagation (edit doc → re-derive → re-prove).

## 7. Risks
- Aeneas subset limits (traits, iterators, floats). Matrix lib may need integers/rationals instead of `f64`.
- Floats: Lean has no good IEEE reasoning → decide exact arithmetic vs. error bounds (future decision).
- Spec-generation faithfulness: a wrong spec proven correctly is worthless → human review of spec + back-translation to English.

## 8. Phasing & Open Question: Beyond Aeneas
**Phase 1 (PoC):** Aeneas on sequential safe Rust (M0–M4). Goal: validate the full loop
(free-form doc → reqs → Lean spec → proof) and learn where Aeneas breaks down.

**Phase 2 (deferred, D5):** pick a robust approach for concurrency and real-life programs.
Inputs to gather during Phase 1:
- Log every Aeneas limitation hit (traits, iterators, closures, interior mutability, async, threads, floats).
- Survey options: LTS/TLA+-style models in Lean, separation logic (Iris-like) in Lean,
  RustBelt/RefinedRust, Verus, hax, custom MIR semantics in Lean.
- Keep the spec layer (abstract models, `PDD.Trace`, reqs) independent of the backend so
  switching backends only replaces the refinement proofs.

## 9. Round 2 (after MVP — not implemented yet, keep in mind)
**More languages: Java, Kotlin, Scala, maybe Python.** Keep the pipeline backend-agnostic *now*:
- Specs talk about abstract models (Mathlib) plus a thin refinement layer (`PDD.Refine`), never
  about Aeneas internals directly. Only the refinement proofs are backend-specific.
- Define a **backend adapter interface**: `extract(code) → Lean model`, `panic sites`,
  `call graph`, `source spans`. Today `tools/pdd` hard-codes Charon/Aeneas in these places.
- JVM languages have no Aeneas equivalent. Candidate routes are a Lean semantics for a JVM-bytecode
  subset, or translating a restricted Kotlin/Scala functional subset. Exceptions, null, mutation,
  aliasing and concurrency make this much harder than safe Rust (ties to D5). Python: dynamic
  typing makes formal extraction a research problem; likely falsification-only (property tests
  against the Lean spec) at first.

**User interfaces.**
- **MCP server**: exposes `report`, `review`/`approve`, `pending`, `falsify`, `panics`, the
  ambiguities, and requirement ↔ spec ↔ proof links as tools, so any agent or IDE can drive PDD.
  The CLI stays the single source of logic; MCP and VS Code are thin layers over it.
- **VS Code plugin**: inline diagnostics on design docs (ambiguities, STALE quotes, conflicts),
  hover = requirement → Lean back-translation → proof status, an approval panel (the 4-view review),
  and a CodeLens on Rust functions showing proven/unproven/panic paths.

**Tech blog post.** Narrative with diagrams: the vision, the pipeline, approval gate,
falsify-before-prove, elicitation results (6→4→2), cost modelling, diagrams-as-spec, lessons.
`notes/lessons.md` and `notes/m3-elicitation-results.md` are kept as raw material, so record
numbers, examples and failures as they happen.

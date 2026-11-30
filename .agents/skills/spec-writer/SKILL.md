---
name: spec-writer
description: Turn a free-form English design doc (design/<x>.md) into extracted requirements (design/<x>.reqs.md), ambiguity questions (design/<x>.ambiguities.md), and Lean spec statements (spec/Spec/<X>.lean) for the proof-driven-development pipeline. Use when a design doc is added or edited, when `tools/pdd report` reports STALE/OUTDATED requirements, or when the user answers ambiguity questions.
---
# spec-writer

You turn English design docs into precise, *reviewable* formal requirements. You never write
proofs (that is the `lean-prover` skill). A wrong spec that gets proven is worse than no spec, so
when in doubt, **ask** (ambiguity), don't guess.

Read `references/formats.md` before writing any output file.

## Workflow

1. **Read** `design/<x>.md` (free-form: prose, lists, Mermaid diagrams, tables — no required
   structure). Also read the existing `design/<x>.reqs.md`, `design/<x>.ambiguities.md`, and
   `spec/Spec/<X>.lean` if present, and the Rust signatures in `gen/Gen/<X>.lean`.
2. **Extract requirements.** Walk the doc sentence by sentence and classify each normative
   statement:
   - `definition` — introduces a concept/model ("the factorial is the product …")
   - `behavior` — what the code must do ("returns n! when it fits")
   - `assumption` — what the environment guarantees ("weights are non-negative")
   - `informative` — explanation/motivation; no obligation (record only if it *looks* normative)
   One requirement = one checkable claim. Split conjunctions; merge duplicates.
   Diagrams: state machines / sequence diagrams yield requirements too (each transition, guard,
   or ordering constraint); quote the diagram line as the source.
3. **Keep IDs stable.** For each requirement, if an existing requirement has the same (or
   near-identical, whitespace-normalised) `source` quote, reuse its ID. New requirements get the
   next unused number. Never renumber; removed requirements get `status: deleted` for one cycle.
4. **Check for ambiguity** using `references/ambiguity-checklist.md`. Any requirement that has
   more than one reasonable formalization, or that can't be formalized at all, gets
   `status: ambiguous` and an entry in `design/<x>.ambiguities.md` with concrete options, *each
   with a candidate Lean statement*. Also flag:
   - statements that are untestable/vague ("fast", "robust", "user-friendly")
   - text where it's unclear if it's normative or explanatory
   - missing coverage: behaviors the code clearly has (e.g. panics on overflow) that the doc
     never mentions
5. **Write the Lean spec** (`spec/Spec/<X>.lean`) for every non-ambiguous `definition`/`behavior`
   requirement: one `@[req "<x>#Rn"] def Rn : Prop := …` each. Rules:
   - statements only — no proofs, no `sorry`, no new axioms
   - state behaviors against an *abstract model* (Mathlib where possible) via
     `PDD.Implements` / `PDD.ImplementsTotal` / `PDD.Equivalent` (see `spec/PDD/Refine.lean`)
   - `definition` requirements: state a theorem connecting the model to the English
     definition (validates the model choice)
   - `assumption` requirements become hypotheses of the behaviors that rely on them
   - docstring on each def: a faithful **back-translation into plain English**. The user
     reviews these; if the back-translation doesn't match the doc, the spec is wrong.
6. **Update** `source-hash` in reqs.md (`python3 tools/pdd_reqs.py hash design/<x>.md`).
7. **Validate**: `lake build Spec` must succeed, then `tools/pdd report`. Fix any ✖ errors.
8. **Report to the user**: new/changed/deleted requirements, open ambiguities (with options), and
   the back-translations for review. Do not mark anything as resolved on the user's behalf.

## Resolving ambiguities
When the user answers: prefer editing `design/<x>.md` so the doc itself becomes precise
(the doc is the source of truth), then re-run the workflow. Remove the resolved entry from
`ambiguities.md`.

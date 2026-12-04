---
name: spec-writer
description: Turn a free-form English design doc (<example>/design/<x>.md) into extracted requirements (design/<x>.reqs.md), ambiguity questions (design/<x>.ambiguities.md), and Lean spec statements (<example>/Spec/<X>.lean) for the proof-driven-development pipeline. Use when a design doc is added or edited, when `tools/pdd report` reports STALE/OUTDATED requirements, or when the user answers ambiguity questions.
---
# spec-writer

You turn English design docs into precise, *reviewable* formal requirements. You never write
proofs (that is the `lean-prover` skill). A wrong spec that gets proven is worse than no spec, so
when in doubt, **ask** (ambiguity), don't guess.

Read `references/formats.md` before writing any output file.

## Workflow

Paths below are relative to the example the doc belongs to (`examples/<name>/` or `lib/<name>/`);
a new example is a new directory there with a `design/` folder.

1. **Read** `design/<x>.md` (free-form: prose, lists, Mermaid diagrams, tables — no required
   structure). Also read the existing `design/<x>.reqs.md`, `design/<x>.ambiguities.md`, and
   `Spec/<X>.lean` if present, and the code's signatures in `Gen/<X>.lean`.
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
3a. **Protocols / concurrency / state machines**: follow `references/protocols.md` (PDD.LTS
   transition systems, invariants, deadlock freedom; liveness = `LeadsTo` under an explicit fairness assumption).
3b. **Diagrams are normative by default** — follow `references/diagrams.md`: extract nodes/edges,
   require every component to be defined in prose and mapped to code, ask about edge meaning and
   closed-world reading, and report prose↔diagram↔code conflicts as errors. Requirements
   inferred from a diagram get `- provenance: from-diagram` and say so in their back-translation.
4. **Check for ambiguity** using `references/ambiguity-checklist.md`. Any requirement that has
   more than one reasonable formalization, or that can't be formalized at all, gets
   `status: ambiguous` and an entry in `design/<x>.ambiguities.md` with concrete options, *each
   with a candidate Lean statement*. Also flag:
   - statements that are untestable/vague ("fast", "robust", "user-friendly")
   - text where it's unclear if it's normative or explanatory
   - missing coverage: behaviors the code clearly has that the doc never mentions. Run
     `tools/pdd panics`: every `UNCOVERED` function and every `PRECONDITION GAP` needs either a
     requirement, an `on-violation:` field on the relevant assumption (when the doc already says,
     e.g. "caller's responsibility"), or an ambiguity question (what happens on overflow?)
   Distinguish `ambiguous` (several meanings → ask) from `deferred` (meaning is clear but not
   provable with the current backend, e.g. wall-clock time → say so, don't ask), and from
   "discharged by types" (`status: informative`, statement says which Rust type guarantees it).
5. **Write the Lean spec** (`Spec/<X>.lean`) for every non-ambiguous `definition`/`behavior`
   requirement: one `@[req "<x>#Rn"] def Rn : Prop := …` each. Rules:
   - statements only — no proofs, no `sorry`, no new axioms
   - state behaviors against an *abstract model* (Mathlib where possible) via
     `PDD.Implements` / `PDD.ImplementsTotal` / `PDD.Equivalent` (see `PDD/Refine.lean` at the repository root)
   - `definition` requirements: state a theorem connecting the model to the English
     definition (validates the model choice)
   - `assumption` requirements: a predicate `@[req "<x>#Rn"] def P : α → Prop` (approved like
     any spec, nothing to prove), used as a hypothesis by the behaviors relying on it. Any
     helper predicate/definition that a statement depends on must be `@[req]`-tagged too, so the
     user approves its meaning (approvals only hash the statement text, not what it unfolds to).
   - when the model is a relation (several valid outputs), state a direct triple
     `f x ⦃ r => … ⦄` instead of `PDD.Implements`
   - **formalize the common core of an ambiguity**: if all readings agree on part of a sentence
     (e.g. "returns *a* position holding the target"), make that a formalized requirement and
     split the disputed part into a separate `ambiguous` requirement with the same source quote
   - docstring on each def: a faithful **back-translation into plain English**. The user
     reviews these; if the back-translation doesn't match the doc, the spec is wrong.
5b. **Make specs testable** (`tools/pdd falsify` must be able to run them; see
   `references/testability.md`):
   - put every unbounded quantifier ("for all paths", "some path exists", "minimum over …")
     in a **named `@[req]` predicate**, never inline in a behavior
   - for each such predicate add an executable oracle `@[pdd_oracle P] def p … : Bool` plus an
     oracle-correctness requirement (`kind: oracle`, statement `∀ args, P args ↔ p args = true`,
     its own `@[req]` def) — the prover proves it later; tests trust it meanwhile
   - if random inputs rarely satisfy the assumptions (e.g. `w.len = n·n`), add a generator
     `@[pdd_gen] def gen : Gen (T₁ × T₂ × …)` producing valid inputs, binder types in the same
     order as the behaviors' leading `∀`
   - avoid vacuity: prefer `r[t]? = some (f t)` over `∀ x, r[t]? = some x → …` unless a separate
     requirement pins the length; `tools/pdd falsify --all` reports `VACUOUS?` when all specs of a
     function also hold for a trivial result
6. **Update** `source-hash` in reqs.md (`python3 tools/pdd_reqs.py hash <example>/design/<x>.md`).
7. **Validate**: `lake build Spec` must succeed, then `tools/pdd report`. Fix any ✖ errors.
   Run `tools/pdd falsify <doc> --all`: `COUNTER` on an unapproved spec means the spec (or the
   code) is wrong — investigate before surfacing; report `UNTESTABLE`/`VACUOUS?` items to the user.
7b. **Self-review** with `references/self-review.md` before surfacing: fix what you can, and
   report the rest as notes with the specs.
8. **Surface specs for approval**: run `tools/pdd review --list` and show the user its output
   (design quote ↔ requirement ↔ back-translation ↔ Lean). Tell them to run `tools/pdd review`
   (interactive) or `tools/pdd approve <doc>[#Rn]`. **Never approve on the user's behalf** unless
   the user explicitly delegates review; then review adversarially with `references/self-review.md`,
   record decisions with `tools/pdd approve|reject … --by "claude (delegated by <user>)" --note …`,
   and report every finding.
   Also report new/changed/deleted requirements and open ambiguities (with options).
9. **Rejected specs**: `design/<x>.approvals.json` entries with `"decision": "rejected"` carry the
   user's note — revise the spec (or the requirement / ask a new ambiguity question) accordingly.

## Change propagation (edited docs)

When a doc that already has requirements is edited, do **not** re-extract from scratch:
1. `tools/pdd impact <doc>` diffs the doc clause by clause against the version the
   requirements came from, and writes the work order `design/<doc>.changes.md`: edited
   sentences, requirements to re-derive, Lean dependents to re-check, new sentences to extract.
2. Process exactly that list. Per requirement to re-derive: if the meaning is unchanged (a
   rewording), update only its `source` quote, so the Lean stays byte-identical and the approval
   survives. If the meaning changed, revise statement + docstring + Lean (the approval resets).
   If the sentence is gone, mark it `deleted`. New sentences get the next free IDs. Ask (ambiguities
   file) if a rewording might change meaning.
3. Leave every other requirement, Lean statement and docstring untouched; update `source-hash`.
4. `tools/pdd propagate <doc>` checks **containment** (no approved spec outside the predicted set
   changed, in any doc), falsifies what changed, and lists broken proofs (for lean-prover) and
   specs to review. After review and proof: `tools/pdd propagate <doc> --done`.
`tools/pdd watch [doc…] [--agent CMD]` runs step 1 on every save (and, with `--agent`, runs the
agent with `PDD_DOC`/`PDD_CHANGES` set, then step 4).

## Resolving ambiguities
When the user answers: prefer editing `design/<x>.md` so the doc itself becomes precise
(the doc is the source of truth), then re-run the workflow. Remove the resolved entry from
`ambiguities.md`.

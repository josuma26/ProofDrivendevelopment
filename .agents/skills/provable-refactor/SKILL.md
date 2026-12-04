---
name: provable-refactor
description: Refactor an existing (brownfield) TypeScript codebase so that its business logic can be extracted to Lean and proven as the code that runs, not as a model. Use when asked how provable a project is, how big a refactor toward verification would be, to move logic out of SQL/I/O/UI into a provable core, or when `tools/pdd provability` reports refactor/mixed code.
---
# provable-refactor

Goal: **prove the code itself.** Business decisions move into a *core* written in the pdd-ts
subset (extracted by `tools/pdd extract`, proven like any `examples/<name>/ts/<pkg>`); what remains (I/O, SQL
storage, UI, frameworks) is a thin, listed, trusted *shell* checked by conformance tests.
Model-based verification (a hand-written model + model ≡ code tests) is the fallback for code
not refactored yet, never the end state.

## Hard rules
- **Behaviour first.** Before changing a function, pin its current behaviour with a
  side-by-side test: old code and new core on random inputs, equal outputs (the findash refactor
  did this; the pins are deleted once proofs cover the behaviour). Intended changes (bug fixes) are
  separate commits with their own regression tests and a design-doc rule.
- **The design doc leads.** Every rule the core will prove is a sentence in the project's design
  doc first (spec-writer skill), and specs go through the owner's approval like any other.
- **Never hide a gap.** Anything still proven only about a model, tested instead of proven, or
  trusted goes into `notes/verification-gaps.md` with a plan.
- Respect the project's own conventions (its CLAUDE.md/AGENTS.md, tests, CI, formatting, hooks);
  work on a branch; don't push without the owner's say-so.

## Workflow
1. **Measure.** `tools/pdd provability <project> --src <dirs> --md notes/<x>-provability.md`
   and again with `--assume-planned`. Classes per function: `provable`, `framework` (waits for a
   planned feature), `refactor` (a recipe removes the blockers), `mixed` (logic tangled with
   I/O: extract the decision), `shell`, `ui`. The "Refactoring work by recipe" table is the
   estimate; `mixed` lists the extraction candidates by number of decisions.
2. **Choose seams by value**, not by size: where bugs were found, where money is computed, where
   security decisions are made (isolation, authorisation, secrets). A core function is only
   provable if everything it calls is, so start from leaves (helpers, parsers, money math) and
   move up.
3. **Create the core package** next to the code (e.g. `src/core/` or a workspace package) with
   no imports from I/O, frameworks or the database; register it for extraction (an example's `ts/<pkg>`, possibly a symlink as in `examples/findash`, or a
   path given to `tools/pdd extract`). The shell imports the core; never the reverse.
4. **Apply recipes** (references/recipes.md), one blocker kind at a time, each with its pinned
   behaviour test green. Re-run provability after each recipe; the `provable` share must grow.
5. **Spec and prove** the core (spec-writer, lean-prover). Falsify first.
6. **Thin the shell.** What is left in routes/actions/components should only parse input, call
   the core, and write/read storage. Write one conformance test per shell function that changes
   data (it calls the core and the storage it claims to).
7. **Ratchet in CI:** the core must stay in the subset (extraction fails otherwise), the provable
   share must not drop, and the shell list in the gaps note must not grow silently.

## Reading the report
- `number` / `float-math` dominate most JavaScript codebases: money and counts as IEEE doubles.
  R1 (Cents) is usually the largest but most mechanical recipe; plan it with the owner (it touches
  storage and APIs).
- `sql` with logic in it (aggregations, views, upserts that decide something) → R2; plain
  key-value reads/writes stay in the shell.
- `ui` is trusted presentation: move money logic out of components (formatting stays).
- `framework` code needs no refactor; it waits for a pdd-ts feature (features.json `planned`).

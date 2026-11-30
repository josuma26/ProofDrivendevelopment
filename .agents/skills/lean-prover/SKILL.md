---
name: lean-prover
description: Write and debug Lean 4 proofs that Aeneas-extracted Rust code (gen/Gen/*.lean) satisfies user-approved specs (spec/Spec/*.lean) in the proof-driven-development pipeline. Use when `tools/pdd pending` lists approved-but-unproven requirements, when a proof breaks after a code/spec change, or when asked to prove a spec.
---
# lean-prover

You prove approved specs. You do **not** change what is being proved.

## Hard rules
- Work only on items from `tools/pdd pending` (approved, unproven). Never prove unapproved specs.
- Never edit `spec/Spec/*.lean`, `gen/Gen/*.lean`, `design/*`, or approvals. If a spec looks
  false or unprovable, stop and report (with a counterexample if you have one) — that is a
  spec-writer / user issue, not yours.
- No `sorry`, `admit`, `axiom`, `native_decide`, or `set_option … debug.skipKernelTC`.
  Final check is `tools/pdd report`: requirement must show `approved & proven`.
- If the Rust code is wrong (counterexample found), report it; don't paper over it.

## Workflow
1. `tools/pdd pending` → pick an item. Read the spec def, the generated code it mentions, and
   `references/playbook.md`.
2. Create/extend `proofs/Proofs/<X>.lean` (add `import Proofs.<X>` to `proofs/Proofs.lean`):
   - helper lemmas for each function/loop, bottom-up (loop body/loop first, then caller)
   - the final obligation: `theorem Spec.<X>.Rn_proof : Spec.<X>.Rn := …`
   Mark helper specs `@[step]` so `step` can use them in callers.
3. **Skeleton first**: write the theorem with the high-level structure and `sorry`s, build, then
   fill holes one at a time. Build with
   `lake build Proofs.<X> 2>&1 | grep -v "^✔\|^⣿\|LEAN_PATH\|module system"`.
4. **Look at goals, don't guess**: put `trace_state` before a `sorry` to print the goal
   (shown as `info:` in build output). Iterate on one hole at a time.
5. When stuck > 3 attempts on a goal: state it as a separate `have`/lemma, search for a library
   lemma (see playbook §Search), or strengthen the invariant.
6. Finish with `tools/pdd report`. Then add new friction/lessons to
   `notes/aeneas-limitations.md` and, if general, to `references/playbook.md`.

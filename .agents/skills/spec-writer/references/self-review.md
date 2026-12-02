# Self-review checklist (run before surfacing specs for approval)

Review the **elaborated** statements (`tools/pdd review <doc> --list`), not your source. A
reviewer (human or delegated agent) uses the same list. Each item came from a real finding.

1. **Environment and attacker under-approximation.** Does the model let the environment do
   everything the doc allows? In particular: can the adversary observe/record *failed* or
   *refused* attempts, not just successful ones? (cmdlink F1: operator messages refused by a full
   queue were invisible to the attacker's replay.) A too-weak attacker makes every security proof
   meaningless.
2. **Model-only guarantees.** For every property stated about an abstract model or protocol,
   is there a requirement linking the *code* to that model (a refinement or an
   implementation-level invariant)? If not, add one. (cmdlink F2 → R25/R26.)
3. **Refinement hides crashes.** A refinement defined over successful results (`f x = .ok r`)
   has *no transition* when the code panics, so it holds vacuously for a crashing implementation.
   Pair it with a no-crash invariant over reachable states. (cmdlink F6 → R27.)
4. **True by construction.** If a requirement follows directly from how the model was written
   (an unguarded action, a guard identical to the property), say so in the docstring and make
   sure some code-level requirement carries the real evidence. (cmdlink F3: R17, R23.)
5. **Strongest faithful formulation.** Faithful to the doc but weaker than intended ("some
   velocity the operator sent" vs "the latest accepted command")? Prefer the stronger form or note
   which other requirement pins the behaviour down. (cmdlink F4: R18.)
6. **Hidden assumptions about trusted parties.** Modelling choices that constrain trusted actors
   (the operator always uses consecutive sequence numbers, sends at most K messages) must be in the
   back-translation, and must not weaken the claims (state them for all K).
7. **Edge values in no-crash requirements.** Do the generators reach the values that break
   arithmetic (`MIN`, `MAX`, 0, maximal lengths)? (cmdlink: `-x` on `i64::MIN`.)
8. **Transitive meaning.** Approval hashes cover the statement, its docstring and every `Spec.*`
   definition it depends on (TR.1), so changing a step relation marks the invariants about it
   CHANGED. Mention in your summary which approvals a definition change will reopen.
9. **Mutants.** For every safety or security invariant, is there a known-bad variant (drop the
   check) that exploration rejects with a trace? If not, the property or the sample may be too weak.
10. **Untestable obligations get extra scrutiny.** If falsify says UNTESTABLE, nobody has run
   the statement. Check universally quantified "model" claims (subsystem, oracle correctness) by
   hand for degenerate parameters (negative/zero sizes, empty configurations). (rover G5: C1 was
   false for negative D_slow.)

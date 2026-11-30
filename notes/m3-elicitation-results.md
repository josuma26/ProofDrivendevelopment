# M3 — Elicitation experiment: one Rust Dijkstra, three design docs

Setup: one `rust/dijkstra` (O(n²) array version), three design docs of increasing precision
(`design/dijkstra_{vague,medium,precise}.md`), each processed by an **independent** `pi -p`
spec-writer agent that saw only its own doc, the code and the skill (6–8 min each). The planted
issues (answer key) were kept outside the repo.

## Scorecard

| Doc | Reqs | Questions | Planted issues found | Missed | Extra (valid) findings |
|-----|------|-----------|----------------------|--------|------------------------|
| vague (2 sentences) | 14 | 6 | 9/9: representation, directed, weights, unreachable, paths vs distances, overflow, invalid start, "use Dijkstra" prescriptive? | — | noticed that an edge of weight 2⁶⁴−1 can't be expressed (INF sentinel) |
| medium (prose + sequence diagram) | 22 | 4 | overflow, **INF vs "costs are u64" clash**, preconditions, **Planner/Ranker undefined & not in code**, closed-world diagram reading; O(n²) deferred | n = 0 edge case not raised | "a true distance of 2⁶⁴−1 is indistinguishable from unreachable" |
| precise (definitions, pre/post) | 20 | 2 | **planted contradiction** ("always n entries" vs "empty list if no outgoing edges"); O(n²) deferred | — | the doc's "otherwise unspecified" covers only the overflow precondition, so the behaviour for bad `w.len()`/`src` is still open; the **code silently accepts `w` longer than n·n** |

Questions shrink with precision (6 → 4 → 2), the number of formal requirements grows (14 → 22 → 20),
and with a precise doc the questions turn into real defects (a contradiction) rather than gaps.

## Lessons

1. **The skill + checklist approach works with independent agents.** Ambiguity detection is
   strong; the agents follow the "formalize the common core" rule (e.g. precise R14 claims
   "length n" only where both contradicting sentences agree).
2. **Agents act as tool testers.** Two of them independently found bugs in `tools/pdd panics`
   (numbered loop helpers; `on-violation` acknowledging too much). Both fixed. Keep asking agents
   to report tool friction.
3. **Diagram rules pay off immediately**: undefined components and closed-world questions came
   from a three-line sequence diagram.
4. **Vacuity risk in generated specs.** Pattern `r[t]? = some x → P x` (precise R16/R17) holds
   trivially if the result is too short. It is only saved because R14 separately pins the length.
   → spec-writer rule: prefer `r[t]? = some (f t)` or pair the claim with a length requirement;
   tool idea: a **vacuity check** (does the spec still hold if the function returned
   `[]`/`none`/0? If so, warn).
5. **Over-strong preconditions.** Medium `CostsFit` (sum of *all* weights < 2⁶⁴) is far stronger
   than needed. It is safe, but it shrinks the domain the proof covers. The agent did offer
   weaker options in the question. → in review, show each precondition's *strength*
   (e.g. counterexamples it rules out) or prefer the weakest sufficient one.
6. **Falsifiability as design pressure.** Every Dijkstra obligation except one is UNTESTABLE:
   specs quantify over all paths (`∃ p, IsPath …`, `∀` simple paths), which is undecidable for
   random testing. And random `(w, n, src)` almost never satisfies `w.len = n·n`. Fixes:
   - **Executable reference model**: next to the declarative definition, give a decidable
     oracle (e.g. Floyd–Warshall / bounded BFS over paths of length ≤ n) *proven equivalent* in
     Lean; the falsifier uses the oracle and the proof uses whichever is convenient. The
     spec-writer should produce the oracle for any unbounded quantifier.
   - **Dependent generators** derived from assumption predicates (generate `n`, then `w` of
     length `n·n`, then `src < n`). Possible as `Arbitrary` instances for a
     `{x // Pre x}`-style bundle that the spec-writer emits.
7. **Cost of a run**: ~7 min per doc for extraction + Lean spec + build. Acceptable as a
   background job on doc save. Not interactive.

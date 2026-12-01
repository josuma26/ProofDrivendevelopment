# Related work (survey, 2026-12-01)

Broad web search over research and industry for ideas similar to PDD. Use it as a reference for
lessons and for getting unstuck; PDD does not depend on any of it. Several 2026 entries are
preprints seen only as abstracts, and benchmark numbers come from different benchmarks, so they
are not comparable.

**Summary:** every individual piece of PDD exists somewhere. Nothing found combines free-form
English docs as the source of truth, quote-anchored requirement IDs, ambiguity elicitation, a
human approval gate, falsify-before-prove, and Lean proofs against real Rust, extended to protocols
and security.

## 1. English → formal spec, and spec faithfulness (spec-writer, approval gate)
- **Clover** (Stanford/VMware, FM 2024): consistency checks among code, formal annotations and
  docstring (Dafny + LLM). Up to 87% acceptance of correct programs, no false positives on
  adversarial ones; found 6 wrong programs in a human dataset. Closest to our approval gate, but
  automatic rather than human-reviewed.
  https://arxiv.org/abs/2310.17807 · https://ai.stanford.edu/blog/clover
- **Spec-faithfulness research** (2026 preprints): "Are LLM-Generated Formal Specifications
  Faithful to Their Requirements?" https://arxiv.org/pdf/2610.32053 · claimcheck
  https://arxiv.org/pdf/2610.17358 · Monty (faithful autoformalization of assertions, ambiguity)
  https://arxiv.org/html/2607.13303v1
- **End-to-end English → verified code**: CODENOVA / VeriCodeBench https://arxiv.org/pdf/2609.39568 ·
  NL → verified C with ACSL https://arxiv.org/pdf/2610.30725 · AutoICE https://arxiv.org/html/2512.07501
  (Dafny or C/ACSL; no approval gate, no traceability to a doc).
- **AWS Automated Reasoning checks** (Bedrock Guardrails): natural-language policy documents
  → formal logic, with rules translated back to English for non-experts (our back-translation idea),
  used to validate LLM answers rather than code. June 2026: refinement from natural-language tests.
  https://docs.aws.amazon.com/bedrock/latest/userguide/guardrails-automated-reasoning-checks.html ·
  https://aws.amazon.com/about-aws/whats-new/2026/06/amazon-bedrock-guardrails/

## 2. Ambiguity elicitation (ambiguities.md)
- **nl2spec** (CAV 2023): an LLM splits a requirement into sub-translations so users can resolve
  ambiguity piece by piece; temporal logic, not code. https://arxiv.org/abs/2303.04864.
  Follow-ups: SynthTL (FMCAD 2024) https://cs.stanford.edu/people/trippel/pubs/mendoza_FMCAD24.pdf ·
  LLMon (distinguishing traces, close to our counterexample-backed questions).
- **ClarifyGPT**: detects ambiguity when several generated solutions *disagree* on test inputs,
  and only then asks. https://arxiv.org/abs/2310.10996 · ClarifyCoder https://arxiv.org/html/2504.16331v1 ·
  ClarifyCodeBench https://arxiv.org/pdf/2607.00711
- **NASA FRET**: restricted English (FRETish) with fixed meaning → temporal logic; connects to
  CoCoSim (Simulink) and the Copilot runtime monitor. https://software.nasa.gov/software/ARC-18066-1 ·
  https://ntrs.nasa.gov/citations/20200001989

## 3. Agents proving real code (lean-prover)
- **AutoVerus**: LLM proofs for Rust in Verus, above 90% on its own 150-task benchmark.
  https://arxiv.org/html/2409.13082v3
- **VeruSAGE** (Microsoft, Dec 2025): above 80% of 849 proof tasks from real Verus systems,
  including some open human tasks.
  https://www.microsoft.com/en-us/research/publication/verusage-a-study-of-agent-based-verification-for-rust-systems/
- **Rust → Lean with AI provers** (Runtime Verification, May 2026): Charon/Aeneas or hax plus AI
  provers on cryptographic code; reports the same toolchain drift and extraction limits we hit.
  https://arxiv.org/abs/2605.30106
- **Vericoding benchmark** (Dougherty, Zhao, Tan, Tegmark): verified code generation from formal
  specs; Dafny success rose from 68% to 96% in a year; notes the specs themselves can be wrong.
  https://arxiv.org/pdf/2509.22908v1

## 4. Model + proofs + testing the real code (falsify, refinement)
- **Cedar** (AWS), "verification-guided development": executable Lean model with proofs, plus
  millions of differential random tests checking the Rust against the model. Proofs found 4 bugs,
  testing 21; releases are gated on model, proofs and tests. Closest industrial precedent.
  The Rust is linked to the model by testing, not proof.
  https://arxiv.org/abs/2407.01688 · https://aws.amazon.com/blogs/opensource/lean-into-verified-software-development

## 5. Spec-driven development without proofs
- **GitHub Spec Kit** https://github.github.com/spec-kit/ · **AWS Kiro**
  https://kiro.dev/blog/from-chat-to-specs-deep-dive/ · Tessl. Informal specs guide the coding
  agent; nothing checks the code against them. "Spec as source" is not reached by any of them
  according to https://infoworld.com/article/4171332/four-cutting-edge-tools-for-spec-driven-development.html

## 6. Vision and funding
- **Kleppmann, "AI will make formal verification go mainstream"** (Dec 2025): proofs become cheap,
  specs stay the hard human part. https://martin.kleppmann.com/2025/12/08/ai-formal-verification.html
- **ARIA Safeguarded AI** (£59m): world models, safety specs, verifiers; v2 thesis pivots toward
  cybersecurity. https://aria.org.uk/programme-safeguarded-ai ·
  https://aria.org.uk/media/ikrkutfk/safeguarded-ai-programme-thesis-v2.pdf ·
  "Towards Guaranteed Safe AI" https://arxiv.org/html/2405.06624v2
- **Atlas Computing** (nonprofit): AI tools to elicit and formalize specs from natural language or
  legacy code, then program and proof synthesis, with human review at every scale (Schmidt
  Sciences grant). Closest overall mission; no public tool found.
  https://lesswrong.com/posts/dKD47KMqvYAB7Zkmv/announcing-atlas-computing

## Where PDD looks distinctive
1. Free-form docs with stable, quote-anchored requirement IDs.
2. The approval gate as an artifact: hashed, invalidated on change, delegable.
3. Falsify-before-prove at both levels (random testing, state-space exploration), with vacuity
   checks and mutant validation.
4. The protocol and security layer linked to real code by proof (`Refines` plus no-crash).
5. Elicitation backed by counterexamples (fixmat associativity, cmdlink flooding).

## Ideas to borrow if we hit a wall
| Blocker | Idea | Source |
|---|---|---|
| Ambiguity detection is subjective | formalize twice independently; if falsify finds an input where the two disagree, ask | ClarifyGPT |
| Back-translation trusted on faith | regenerate English from the Lean alone and diff it with the docstring | Clover, AWS AR checks |
| Code Aeneas can't extract; trusted runtime | differential random testing of Rust vs an executable Lean model | Cedar |
| Robot runtime safety (M6) | compile proven invariants into a runtime monitor | FRET + Copilot |
| Measuring the skills | VeruSAGE, Verina, Clever, VeriCodeBench, vericoding | §3 |

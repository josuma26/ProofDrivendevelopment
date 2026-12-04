# Languages beyond Rust: JVM (Kotlin/Java) and TypeScript — survey and decision (R2.2)

Status: research notes, 2026-12-01. Builds on the language strategy in
[concurrency-survey.md §5](concurrency-survey.md) (stay in Lean, keep specs language-independent,
one translator per language). Motivated by the next long-term goal, the finance app
([finance-app.md](finance-app.md)), whose backend may be Kotlin/Spring Boot or Node.js.

## 1. Three tiers of assurance, per language

| Tier | Meaning | Rust today |
|---|---|---|
| **P — proved** | the code is translated to Lean and proven against the approved spec | Charon + Aeneas |
| **C — conformance** | the code is tested against the *executable* Lean spec (test vectors / differential) | falsify (Lean side only) |
| **T — trusted shell** | small I/O/runtime code outside the subset; tested, listed in the trust base | `rover_rt` (loom/shuttle/Miri) |

Every language needs T (I/O never translates). The question is how far P can reach, and C is the
fallback that works for any language.

## 2. What exists (Dec 2026)

### Java / Kotlin
- **KeY** and **OpenJML** — deductive verifiers for *Java* with JML contracts (KeY: interactive +
  automatic; OpenJML: SMT-based, easy for simple properties, weak feedback on failures). Mature,
  but their own logic, not Lean, and Java only. ([KeY tutorial](https://formal.kastel.kit.edu/lanzinger/pdf/KeYTutorial.pdf),
  [OpenJML case study](https://arxiv.org/pdf/1809.03162))
- **JBMC** — bounded model checking of bytecode (JML via a bridge). Bounded only; one 2026 project
  reported JBMC proving none of its harnesses and switched to OpenJML.
  ([JML via BMC](https://formal.kastel.kit.edu/biblio/researcher/ulbrich/pdf/BeckertKirstenEA20.pdf),
  [tacplus PR](https://github.com/tacplus-dev/tacplus/pull/360))
- **SnaKt** (JetBrains) — kotlinc K2 plugin translating Kotlin to Viper. "Early development, large
  parts of Kotlin syntax not supported"; functions become Viper methods, so they can't be used in
  specifications. ([JetBrains/SnaKt](https://github.com/JetBrains/SnaKt),
  [ETH thesis description](https://ethz.ch/content/dam/ethz/special-interest/infk/chair-program-method/pm/documents/Education/Theses/Henrik_P%C3%A4tzold_BS_Description.pdf))
- **No Kotlin/Java → Lean translator exists.** Property testing: jqwik, Kotest.

### TypeScript
- **Thales / lakatos** — compiles a *strict, pure TypeScript subset* (no mutation, no classes;
  `tsc --strict` must accept it) to Lean 4 by shallow embedding; now a Lean executable proving
  against "Tarski", a JS semantics in Lean. Early and moving fast.
  ([jessealama/thales](https://github.com/jessealama/thales), [lakatos-ts/thales](https://github.com/lakatos-ts/thales))
- **LemmaScript** — annotated TS (`//@` specs) → Dafny or Lean 4 (Velvet backend); tech preview
  (npm 0.6.x). ([LemmaScript](https://github.com/Sequela02/LemmaScript), [npm](https://www.npmjs.com/package/lemmascript))
- **formver-ts** — dependent-type checker for a small pure TS subset via Z3 (Bun plugin).
  ([n3m6/formver-ts](https://github.com/n3m6/formver-ts))
- **lean2ts** — the other direction: Lean specs → TS types, stubs and fast-check property tests
  (that is tier C). ([O6lvl4/lean2ts](https://github.com/O6lvl4/lean2ts))
- No mature deductive verifier for general JS/TS; Gillian-JS is research.

## 3. Decision

**TypeScript: tier P via our own subset extractor `pdd-ts`**, following Thales' design (strict pure
subset, shallow embedding into Lean), built on the TypeScript compiler API so it plugs into PDD
like Charon/Aeneas do: generated `<example>/Gen/TS/<Pkg>.lean`, spans, a throw-site list (the analogue of
`panics`), a call graph for diagram conformance. Why our own rather than adopting Thales/LemmaScript
now: both are tech previews whose output format changes monthly, and PDD needs control over the
generated names and the coverage hooks. Revisit adopting lakatos once it stabilises (its JS
semantics would shrink our trust base).
- Semantics chosen for exactness: `bigint` ↦ `ℤ` (JS bigint is unbounded, so this is exact),
  `boolean` ↦ `Bool`, `string` ↦ `String`, readonly arrays ↦ `List`, object type aliases ↦
  structures, string-literal unions ↦ inductive types. **`number` (IEEE double) is outside the
  verified subset** — money is integer cents in `bigint` anyway (the fixmat float lesson).
- The extractor is trusted, so it is **validated by differential testing**: the same random
  inputs are run in Node and evaluated in Lean on the extracted definitions (`#guard`), and any
  mismatch is an extractor bug.

**Kotlin/Java: tier C now, tier P later if needed.** Lean spec → executable model → test vectors →
JUnit/Kotest runner, plus T for Spring/JPA. A Kotlin pure-subset extractor (via the K2 FIR tree,
like `pdd-ts`) is feasible but more work than TS (nullability, exceptions, JVM `Long` overflow
semantics); Java cores could alternatively use OpenJML. Watch SnaKt.

**For the finance app: Node/TypeScript backend** (tier P available for the domain core, see
finance-app.md). Kotlin/Spring stays viable with tier C for the core. A third option, a Rust core
via napi-rs/WASM, reuses the proven Aeneas pipeline and is the strongest, at the cost of a second
language in the backend.

## 4. Backend adapter interface (R2.1)
Each backend provides: `extract(pkg) → Lean module`, `throw/panic sites`, `call graph`, `spans`,
and optionally `conform(pkg)` (differential check of the extractor). `tools/pdd` dispatches by
directory: `rust/<crate>` (Aeneas), `ts/<pkg>` (pdd-ts), `kotlin/<module>` (conformance only).

## 5. Status (2026-12-01)
- pdd-ts v0 built (`tools/pdd-ts/ts2lean.mjs`) and used on `ts/ledger`: 11/11 proven; the
  Node≡Lean differential check runs on every extraction (240 cases) and caught an enum-narrowing
  translation bug during development (`t === "credit" || t === "loan"`: TypeScript narrows `t`
  and drops the alias, so the second literal was emitted as a plain string).
- Kotlin tier C built (`tools/pdd conform`): `kotlin/ledger` conforms on 600 Lean-generated
  vectors (amounts up to ±2⁷⁰, which also guards against a `Long` port).

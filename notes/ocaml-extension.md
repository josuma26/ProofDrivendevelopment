# Extending PDD to OCaml: effort log

Goal: show what it takes to add a language to PDD, by adding OCaml with our own translator
(pdd-ml, the pdd-ts approach: tier B, own translator checked by a differential test against the
native language). Milestone: a baby compiler written in OCaml, proven correct in Lean.

Times are wall-clock time of the agent session (Claude Code), from `date` at each step.
"Lines" are lines written by hand (generated files excluded unless stated).

## Phase 0: research and choice (2026-12-05/06, about 1 hour of research)

- No OCaml→Lean translator exists. coq-of-ocaml/rocq-of-ocaml targets Rocq; Cameleer targets Why3;
  CFML and Osiris are Rocq program logics. Chaining rocq-of-ocaml with rocq2lean was rejected (two
  trusted translators, gaps needing hand work).
- Decision: tier B. Our own translator from OCaml's typed tree (`.cmt` files, compiler-libs
  `Cmt_format`), the same design as pdd-ts.

## Phase 1: pdd-ml v0 (2026-12-06 11:12 → 11:27, ~15 min)

| Piece | Lines | What |
|---|---|---|
| `tools/pdd-ml/ml2lean.ml` | 809 | typed tree → Lean; subset checks with reasons; conformance driver generator (random values from type declarations, printers to Lean terms) |
| `tools/pdd-ml/extract.sh` | 43 | compile with `-bin-annot` in dependency order, translate, run the native conformance driver |
| `PDD/OCaml.lean` | 94 | OCaml semantics where Lean's differ: 63-bit wrapping `int`, signed compare, truncating `/`, `mod`, `result`, Stdlib list functions with OCaml argument order |
| `tools/pdd` | +15 | `extract` dispatches `<unit>/ocaml/<pkg>` to pdd-ml |
| `examples/ml_features` | 70 | feature tour: variants (recursive, mutual, parameterised), records, `function`, or-patterns, aliases, Stdlib |

For comparison, pdd-ts: `ts2lean.mjs` 1286 lines + `PDD/Str.lean` 78 + `PDD/JsMap.lean` 177, built
over three days (2026-12-01 → 12-03) as the first non-Rust backend, including the framework pieces
(PDD.Eff, conformance design, unit layout) that pdd-ml reused as is.

Result: `tools/pdd extract ml_features` translates both modules, Lean builds them first time, and
native OCaml ≡ Lean on 801 random cases (values around `max_int`/`min_int` included, 80 of them).
A mutant (expected values changed) is caught (30 failing guards).

Problems hit, in order:
1. zsh does not word-split `$var`: the driver is a bash script.
2. `open Types` after `open Typedtree` shadowed `type_declaration` and `Cstr_tuple`: open order swapped.
3. Record field types come as `Tpoly (t, [])`: unwrapped in the generators.
4. OCaml's `max`/`min` are polymorphic: the translator now rejects them unless the argument is `int`
   (it would otherwise have emitted ill-typed Lean; Lean would have caught it).
5. A mutually recursive type with no non-recursive constructor made the random generator diverge
   (a 5 MB test term): base cases are now the constructors with the fewest recursive arguments.
6. `(x : int)` parameters are `Tpat_alias (Tpat_any, x)` in OCaml 5: translated as plain variables.
7. Lean cannot derive `DecidableEq` for types nested through `List`: those get `BEq` only.

Correct rejections seen while testing (the subset doing its job): polymorphic `<` in a tree insert;
polymorphic `max`.

What made it fast: OCaml and Lean are both ML-family (variants ↦ inductive, match ↦ match, records
↦ structure), the typed tree comes with the compiler, and everything after extraction (specs,
approvals, falsify, proofs, reports, the conformance idea, the unit layout) is language-agnostic and
was reused unchanged.

## Phase 2: the baby compiler, proven (2026-12-06 11:27 → 12:24, ~1 hour)

| Step | Time | Lines | What |
|---|---|---|---|
| design doc | | 75 | `design/babyc.md`: language, machine, compiler, optimizer, the rules to prove |
| compiler in OCaml | ~4 min | 122 | `ocaml/babyc`: syntax, eval, stack machine (with `Branch`), compiler with name resolution, constant folding |
| extraction | first try, 1 fix | | Lean rejected `compile`/`binop` mutual recursion (no common measure): `binop` made non-recursive (natural OCaml) |
| testing support | ~10 min | 30 + ml2lean | pdd-ml emits `<Pkg>Testing.lean` (Plausible generators); `PDD/OCamlTesting.lean` |
| requirements + spec | ~10 min | 89 | 7 requirements (A1, C1–C3, F1–F3), predicates independent of the compiler's helpers |
| falsify | | | C1, F1–F3 pass 600 random tests each; C3 on 3000 random programs (411 compile), none fails |
| proofs | ~35 min | 395 | all six proven; axioms: propext, Classical.choice, Quot.sound only |

Theorems proven about the OCaml code as extracted:
- **C2 compiler correctness**: when `compile names e = Ok code` and the stack holds the names'
  values, `eval env e = some v` and `exec (code ++ k) s = exec k (v :: s)` for every continuation k.
- **C1** compilation succeeds exactly for programs whose variables are in scope; **C3** `run e`
  gives exactly `eval [] e`; **F1–F3** constant folding keeps the meaning, never grows a program,
  keeps scope.

What OCaml's semantics forced into the spec (found while planning the proofs, not by luck):
- **A1, int width.** Stack positions are 63-bit ints (`index_of` adds 1, `nth` subtracts 1). In
  Lean's logic a list can be longer than 2^62, where positions wrap and `Get` would read the wrong
  slot: C2 is *false* without the assumption "fewer than 2^62 names in scope plus constructs",
  which holds for anything that fits in memory. It is in the design doc and is a requirement of
  kind assumption.
- **Counting constructs.** The OCaml `size` returns a wrapping int, so "folding never grows a
  program" is stated over a natural-number count in the spec.

Proof engineering notes:
- The generated nested `match`es are awkward to rewrite directly; one lemma per construct turning
  `eval` into `Option.bind`/`map` form made `simp` do the work (the same trick will apply to any
  pdd-ml code that matches on pairs of options).
- Wrapping arithmetic needed four identities (`x + 0`, `0 + x`, `x * 1`, `1 * x`), proven once in
  `PDD/OCaml.lean` from BitVec, plus position lemmas (`ofInt (j+1) = ofInt j + 1`, `nth` at an
  `int` position below 2^62 is list indexing) proven with `bv_omega`.
- `first | exact ⟨…, by simp …⟩ | …` does not backtrack over errors inside nested `by`: write the
  cases separately.

## Totals so far

About 1h15 of agent time from "start" to a verified compiler, plus about an hour of research:
- framework: 809 + 43 lines (translator, driver), 94 + 13 + 30 lines of Lean semantics/lemmas/
  generators, ~25 lines of tooling changes;
- milestone: 122 lines of OCaml, 75 lines of design, 89 of spec, 395 of proof.
Reused unchanged: the requirement/approval pipeline, falsify, reports, the unit layout, PDD's Lean
libraries, and the conformance idea from pdd-ts.

## Next (not done)

- Owner approval of babyc A1, C1–C3, F1–F3 (`tools/pdd review babyc`).
- Jumps instead of `Branch` (needs `termination_by` hints through the translator, or fuel).
- A parser (needs `char`/`String.get` in the subset), `when` guards, exceptions (→ `PDD.Eff`).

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

## Phase 2: the baby compiler

(next)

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

## Phase 3: stateful code, automatic transition systems, SQL (2026-12-06 12:29 → 13:21, ~50 min)

The question that started it: do the translators know the rest of PDD (PDD.Eff, PDD.SQL,
PDD.LTS)? pdd-ts and pdd-sql did; pdd-ml only knew its own `int`. Now it knows all three.

| Piece | Lines | What |
|---|---|---|
| ml2lean: effects | ~300 | effect levels per function (fixpoint over `let rec` groups): local state (`ref`, `!`, `:=`, `;`, `for`, `List.iter`) ↦ `Id.run do` with `let mut` (pure from outside); `failwith`/`raise (Failure _)`/`try`/ports ↦ `PDD.Eff.M σ`. `[@@pdd.port]` record types ↦ port structures. Conformance replays scripted port replies in native OCaml and Lean |
| ml2lean: actors | ~110 | a module with `state`, `msg`, `init`, `step` (+ optional `msgs`) gets `exec : ExecLTS`, `system := exec.toLTS`, `system_init`, `system_step` (proven); `allMsgs` (+ completeness theorem) when `msg` is finite |
| `tools/pdd-sql/bind-ml.mjs` | 141 | OCaml port + row types, the sqlite3-ocaml shell (with `transaction`), and the Lean adapter `ofSQL`/`ofDB` onto pdd-sql's `Queries`; `tools/pdd sql` regenerates it |
| `PDD/OCaml.lean` | +40 | `ML.range` (for loops), `ofSQL`, `toInt` lemmas (`+1`/`-1` off the edges, bounds, `ofInt` exact in range) |
| examples | | `ml_features/ml_effects` (tour, 270 conformance cases, mutant caught), `elevator` (actor), `bank` (SQL) |

Results:
- **elevator** (OCaml actor, transition system generated from the code): S1 door never open while
  moving, S2 car stays at floors 0..3, S3 never stuck. Exhaustive exploration (50 states) passes;
  a mutant (door button accepted while moving) is caught with a 3-step trace. All three proven
  with one inductive invariant (113 lines).
- **bank** (OCaml on SQLite): B2 same account refused, B3 non-positive amounts refused, B4 no
  overdraft, B5 integers that do not fit are refused, proven on the binding's PDD.SQL meaning.
  B1 (transfers keep the total) is stated and checked on real SQLite (500 random sequences), not
  proven yet.
- End to end, native OCaml + generated shell + SQLite ≡ extracted Lean + adapter + PDD.SQL on 500
  random operation sequences (every result and the final balances).

Found by the method, fixed:
1. **63-bit vs 64-bit integers (a real money bug in the first binding).** SQLite stores 64-bit
   integers, OCaml's are 63-bit; the generated shell read them with `Int64.to_int`, which wraps. A
   balance of 2^62+2^61 read as negative, a transfer of 2^61 into it was accepted, and both
   balances became 0 (shown on real SQLite). The binding now refuses integers an OCaml `int`
   cannot hold, in the shell and in the Lean adapter (`ML.int.ofSQL`), and B5 states it.
2. **Constraint error messages.** PDD.SQL names only the table ("UNIQUE constraint failed:
   accounts"), SQLite names columns or the CHECK expression; the end-to-end check disagreed on 35
   of 200 sequences. The shell now reports constraint errors in PDD.SQL's words.
3. **`try` and state.** `PDD.Eff`'s `try` resumes from the state before the `try` (StateT over
   Except); OCaml keeps writes done before an exception. pdd-ml rejects a `try` around port calls
   or outer assignments; pdd-ts does not check this yet (verification gap G31).
Smaller: conformance of functions with `for` loops samples small ints (a loop to `max_int` never
ends); record generators are type-annotated (rows of different queries share field names);
port scripts are 1–6 replies (short scripts made most cases end in "script exhausted").

## Phase 4: automatic transition systems for every language (2026-12-06, ~1 hour)

The actor support of phase 3 lived inside pdd-ml, so only OCaml had it. It is now one Lean
command, `#pdd_actor ns` (`PDD/Actor.lean`, ~150 lines): given `step` and `init` in a namespace,
it builds `exec`/`system` and proves `system_init`/`system_step` from the code, enumerates the
messages when there are finitely many (`allMsgs` + completeness proof) or uses `msgs`. Each
translator only detects an actor and emits the line:

| Language | Detection | `step` shape handled |
|---|---|---|
| OCaml (pdd-ml) | `state`, `msg`, `init`, `step` in a module | `S`, `Option S` |
| TypeScript (pdd-ts) | exported `step(s, m)` and `init()` in a package | `S \| undefined` ↦ `Option S` |
| Rust (Aeneas, `tools/pdd extract`) | `fn step`, `fn init` in the crate | `Result S`, `Result (Option S)`: a panic or `None` refuses |

Rust needed more: Aeneas's `Result` is an interaction tree (irreducible), read through
`Result.match`; `PDD/ActorAeneas.lean` names the conversions (`rsStepOpt`, `rsStep`, `rsInit`),
proves them against `Result.ok`, and gives machine integers `Hashable` for exploration. Aeneas
output is a Lean `module`, so the command goes in a companion file `Gen/<Crate>Actor.lean`
(which also derives `BEq`/`Hashable`/`Repr` for the crate's types).

Problems hit: a doc comment cannot precede a command; `rw` closing a goal early in generated
proofs (one `exact` term per shape instead); two `match` expressions on `Result.match` elaborate
to different matchers (named conversion functions instead); Aeneas enums have no `DecidableEq`
(completeness by `simp`, not `decide`); `#pdd_explore` takes one invariant, not a conjunction.

Result, **turnstile** (one machine, two languages, TypeScript and Rust): T1/R1 nobody passes
without paying, T2/R2 never stuck (Rust: while the u64 counts have room). All four explored
(bounded) and proven (114 lines; the Rust proofs use Aeneas's `UScalar.add_equiv` for `+ 1`).
A Rust mutant (push accepted while locked) is caught by exploration. The elevator proofs pass
unchanged on the command-built system.

## Phase 5: robot on `#pdd_actor`, liveness for actors (2026-12-06, ~1.5 hours)

**Robot.** Its implementation systems were hand-written: the Rust state passed as four `&mut`
arguments, and the spec said what power-on and each event do. Now `cmdlink` has a Rust actor
(`mod link`: `Robot`, `Event::{Receive, Estop, Control}`, `init(cap, v_max)`, `step`, 45 lines)
and `implSystem` runs it; only the environment (operator, attacker, history) is still written in
the spec. `#pdd_actor` grew two features for it: settings (`init cap v_max`: `system cap v_max`),
and message types with data (no `exec`; `system` is the code's step relation). `tools/pdd`
finds actors under a module path (`tools/pdd_actors.py`, 33 lines). Proof churn was small: `RSys`
`extends` the Rust `Robot`, so field names did not change, and 94 lines of lemmas read
`link.step` back into push / flag / controller step; the 1,400 lines of robot proofs changed in 15
places.

Problems hit: inside `def link.step`, Lean resolves the crate's `step` to the actor's own
(Aeneas prints bare names): a `controller_step` alias in Rust avoids it; `deriving instance` at
top level names instances globally (`instHashableMsg`), so two Rust actors in one build clashed
(a bug from phase 4, found by the full build in `tools/pdd report`): now inside the crate's
namespace; Aeneas binds go through `uncurry` and `Result.cases`, not `simp only [bind_ok]`.

**Liveness.** Nothing new was needed: `PDD.Live` (fairness, `LeadsTo`, WF1/SF1, well-founded
rule) works on any `LTS`, so on every `#pdd_actor` system, and `#pdd_explore` searches fair
lassos. Elevator L1 (a call is answered) is explored and proven (~150 lines). Exploration chose
the fairness: weak fairness of ticks fails (open/close the door forever), strong fairness of
ticks alone fails (hold the door button forever); weak fairness of closing + strong fairness of
ticks holds. The search had a bug, found here: a fair loop needing no particular action printed as
a 0-step loop (fixed: go round the cycle once). Exploration only, no proof depended on it.

## Next (not done)

- Owner approval of babyc A1, C1–C3, F1–F3, elevator S1–S3, bank A1, B1–B5 (`tools/pdd review <doc>`).
- bank B1 proof: needs facts about the UPDATE evaluator and a well-formed database (unique ids,
  integer balances) that an arbitrary `DB` value does not give; today it is tested on SQLite.
- Actors with effects (a step that calls ports), several actors composed by the translator, Kotlin
  actors; rover's control cycle as an actor (G33).
- Jumps instead of `Branch` (needs `termination_by` hints through the translator, or fuel).
- A parser (needs `char`/`String.get` in the subset), `when` guards, exceptions (→ `PDD.Eff`).

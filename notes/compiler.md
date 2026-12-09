# Joscript compiler: effort log

The owner's goal (2026-12-07): "a more complicated compiler … this is supposed to be a hard and
time-consuming program we will work on together". Design: examples/compiler/design/compiler.md.
Per phase: time, lines, problems.

## Phase 0: design (2026-12-07, ~1 hour)
The owner's one-page draft became a 265-line design with the owner's decisions: 63-bit tagged
naturals whose overflow traps; explicit System F; `letrec` and named data types; S-expressions;
a C runtime calling the compiled code, naive allocation, GC-ready layout; exhaustive matches.
Problems found in the draft: `map`'s nil branch was ill-typed; anonymous variant types would have
needed μ-types; erasing `tfun` is only safe with a value restriction; 64-bit naturals and a future
GC conflict under polymorphism (resolved by tagging).

## Phase 1: milestone 1 code and spec (2026-12-07, ~2 hours)
- OCaml (`ocaml/josc/src`, extracted): syntax 22, typecheck 66, x86 34, codegen 102, parse 92,
  asm 47 lines. Shell (trusted): tokenizer + driver 60 lines; C runtime 35 lines.
- Spec (`Spec/Compiler.lean`, ~400 lines): `eval`, `HasType`, an x86-64 model (strict: unwritten
  or out-of-stack memory, undefined flags, missing labels, unbalanced return are stuck), C1–C3,
  T2, T3, W1.
- Testing before proving: `tests/Random.lean` (6000 random programs: C1, C2, T2, T3 hold) and
  `tests/hw.sh` (120 random programs compiled to real executables, run under Rosetta: all print
  what `eval` says, so the model, assembly printer, runtime, nasm and the linker agree).
- Problems: pdd-ml has no `char` (tokenizer stays in the shell until milestone 5); only structural
  recursion (parser in two structural passes; `gen` and the short-circuit helper merged);
  `Error` instruction clashed with `result`'s `Error`; literals are limited to OCaml's 2^62 − 1
  while values reach 2^63 − 1; `@[req]` only tags propositions (definitions such as `eval` are
  approved through the statements using them); my random generator ignored shadowing (19 false
  alarms, all generator bugs).

## Phase 1b: stack exhaustion is out of memory (2026-12-07, ~30 min)
The owner chose "we should check for OOM" over assuming room on the stack. The runtime passes
the stack limit (`pthread_get_stackaddr_np` − size + a 256 KB margin) as `jos_main`'s argument;
the code computes its static stack need (`depth`) and checks `rsp − 8·depth ≥ rdi` at entry.
The model only lets memory between the limit and the starting stack pointer be used; C1 allows
`failed 4` only when that stack is smaller than 8 bytes per construct. Hardware: a 20 000-deep
program prints its value with an 8 MB or 600 KB stack and stops with out of memory (exit 4) with
400 KB. Found: codegen is quadratic in nesting depth (`@` on the inner code): 32 s for that
program. To fix with an accumulator once the proofs are in place.

## Phase 2: milestone 1 proofs, part 1 (2026-12-07, ~1 hour)
`Proofs/Compiler.lean` (~360 lines): T3 (the extracted checker is exactly the typing rules,
both directions), T2 (type soundness by induction on the typing derivation), C2 and C3 (compiles
exactly when well typed; code generation only fails on an unscoped variable). Axioms: propext,
Classical.choice, Quot.sound only. Problems: the checker's tuple matches with or-patterns gave
`split` unusable cases (fixed by casing on each sub-result); `unfold` rewrites both sides of an
equation (use the equation lemma `slot.eq_2`). Next: C1 (code generation against the x86 model).
- Found while planning C1: labels, stack offsets and immediates are OCaml 63-bit ints, so a
  program of ~2^61 constructs would wrap labels around and C1 would be false. The compiler now
  rejects programs of 2^28 constructs or more ("program too large", as the design allows), with a
  saturating count (a plain sum could itself wrap to a small number). C2 gained the design's size
  condition; W1 lost its hypothesis. Proven: the count equals min(constructs, 2^28).

## Phase 3: C1 and W1 (2026-12-07 → 2026-12-08, ~6 hours)
All milestone 1 statements proven: T2, T3, C1, C2, C3, W1. Axioms: propext, Classical.choice,
Quot.sound only; no sorry.
- `Proofs/CompilerMachine.lean` (~260 lines): step sequences (`Steps`, `Ends`), code placed inside
  a program (`Sub`, `Lbl`), one lemma per instruction.
- `Proofs/CompilerC1.lean` (~1200 lines): bit-vector facts about the tagged encoding; one lemma per
  operation (add, sub, mul, div/mod, xor, comparisons); stack frames (slots, push, pop); the
  per-construct cases and the induction `gen_correct` ("the code of a well-typed expression does
  what it means, wherever it is placed").
- `Proofs/CompilerTop.lean` (~550 lines): labels are fresh and each defined once (so `labelPos`
  finds the right one), the compiler's `depth` equals the proof's, the stack-check prelude, and C1.
- `Proofs/CompilerW1.lean` (~250 lines): every emitted instruction is encodable.
Design of the proof: a result predicate `Res` per piece of code (value in rax at the end of the
piece, stack pointer and memory above the frame unchanged; or the run ends with the error), with
`prefix`/`suffix` composition lemmas; the typing derivation drives the induction (values have the
types the operations need; T2's `eval_good` is reused).
Problems: large machine terms after several steps (fixed by stating `mul`/`div`/`push` by what they
change, not as terms); `set` and `simp` normalising `8` to `8#64` or rewriting goal sides; nested
`by` errors not caught by `try`; Lean's `List.findIdx?` for "first occurrence" labels needed a
general distinctness invariant over label sets, not intervals (the `if` code interleaves ranges).
Found nothing wrong in the compiler during the proof (the size-limit bug was found while
planning it, phase 2).

## Phase 4: milestone 2 design, code and spec (2026-12-08, ~3 hours)
- Design (new section "Functions and closures"): closure conversion to a core language; flat
  closures on a bump-allocated heap (rsi next, r8 end, checked before each block); calls with the
  argument in rax and the closure in r9, a stack check at every function's entry; code addresses
  opaque; meaning with a budget so "runs forever" is stated (every budget unfinished ⇒ code never
  ends); out of memory justified by call depth and allocations. Size limit lowered to 2^27 so that
  closure offsets fit 32-bit displacements. Open question A2: tail calls (default: later).
- OCaml: closure.ml (new, 110 lines), codegen 150 → 250, typecheck 57 → 95, parse +40; runtime
  passes a heap (JOS_HEAP_MB, default 256). Extraction: one translator limitation (a record holding
  a nested inductive got `deriving DecidableEq`; used a pair instead).
- Spec: `exec` (budget, counts allocations and call depth), closures and letrec closures as values,
  `ValType`/`EnvType` mutual, the machine with a heap, `CallMem`/`Lea`/`Ret` through code
  addresses, `Room`, `OomOk`, C1 for every budget.
- Testing: 3000 random programs (1793 make closures, 25 run past budget 400), every one at four
  budgets, small stacks and heaps: 0 failures. Hardware: 150 random programs, all samples correct
  first try (factorial 20, closures, mutual recursion, higher order, heap and stack exhaustion).
- Not yet: the proofs (the milestone 1 ones are out of the build until reworked).

- M2 proofs, W1: proven (Proofs/CompilerBound.lean, Proofs/CompilerW1.lean). Closure conversion's
  capture indices, capture counts and letrec sizes are bounded by the construct count; the stack
  depth is the Nat `dep`. With fewer than 2^27 constructs, every displacement/immediate fits 32 bits.
  Lesson: check with `lake build` (no auto-bound implicits), not only `lake env lean`.
- M2 proofs, C1 layer 3 (2026-12-09): the simulation is proven for every construct and every
  budget (Proofs/CompilerSim*.lean, A–L; `sim_all`). Closures are related to words through a ghost
  heap (value per block address), so the relation is not recursive and cyclic letrec closures need
  nothing special: a letrec registers all its blocks before filling them (`place`), and the fill
  runs under a frame invariant without the heap's (`Frame`). Calls use an outer induction on the
  budget. Problems: 15-minute checks on a loaded machine (one file at a time, background); omega
  failing on tuple projections (`(f, k, ys).2.2` vs `ys`) and on `{m with ...}` terms; type
  ascriptions needed on `∀ j d, Y[j]? = ...` binders; a stack word, not the frame, has to identify a
  block's address (two blocks can hold the same closure value). Found nothing wrong in the compiler.
  Left: layer 4 (the top-level C1 from `compile`: layout, `Glob`, initial stack check, `Ret`).
- M2 proofs, C1 layer 4 (2026-12-09, ~1 hour): C1 proven (Proofs/CompilerTop.lean). The program's
  layout gives the context's invariant (labels once each, stubs, each function's code where its
  label is, from `gen_codes`); `mov r8, rdx` and the main stack check run (failing there is out of
  memory with less than one frame of stack); `sim_all` runs the main expression from an empty frame;
  `ret` at the stack's base hands the value over. Out of memory at call level 0 with nothing
  allocated is exactly the spec's `OomOk`. Three check rounds: a binder named `code` clashing with
  `Closure.code`, omega atoms (`dep (convert e).2` vs `dep (cc [] [] [] e).1`, `succ` vs `+ 1`),
  and `subst` keeping the other name. Milestone 2's C1 is proven; nothing wrong found in the compiler.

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

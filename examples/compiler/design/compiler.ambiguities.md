# Ambiguities: compiler

(none open; A1, stack overflow, answered 2026-12-07 by the owner: "we should check for OOM". The
design now says so under "The stack is checked".)

## A2: tail calls in milestone 2? (open; default taken: no)
Design: "Calls are not tail calls yet: every call takes stack".
Without tail calls a loop written as recursion (`(letrec ((loop ... (loop (- n 1))))) ...)`) uses
stack per iteration: a million iterations need about 32 MB of stack, and a program that should
run forever stops with `out of memory` instead. With tail calls it runs in constant stack, like
OCaml or Scheme, at the cost of a harder proof (a call that replaces the caller's frame).
- **(a) default, no tail calls in milestone 2**; add them in milestone 6 as an optimization with
  its own proof. C1 is unchanged by that later step except that `out of memory` happens less.
- (b) tail calls now: the design says "a call in tail position reuses the caller's frame", and
  the out-of-memory bound counts only non-tail nesting.

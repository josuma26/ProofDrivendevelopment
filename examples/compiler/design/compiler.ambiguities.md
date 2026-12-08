# Ambiguities: compiler

## A1 — What happens when the stack runs out? (affects compiler#A1, later C1b)
source: "the compiled code never crashes, reads or writes outside the stack and the heap"
The compiled code keeps variables and pending operands on the machine stack (8 MB on macOS). The
proofs assume the stack has room (compiler#A1); on real hardware a program that needs more (about
a million nested constructs today, and deep recursion from milestone 2) hits the guard page and
the operating system kills it, which is neither a value nor one of the runtime errors.
Options:
1. **Stack overflow is out of memory**: the compiled code checks the stack pointer against a limit
   the runtime gives it (at each function entry, from milestone 2) and calls the runtime, which
   stops with `out of memory`. C1 then allows `failed 4` like a full heap:
   `X86.run … = expected (eval [] e) ∨ X86.run … = .failed 4`.
2. **Keep the assumption**: the guarantees hold for programs that fit the stack (A1 stays a
   hypothesis); a crash on deep recursion is outside them (recorded as a gap).
3. **Grow the stack**: the runtime reserves a large stack (e.g. 1 GB with `setrlimit` / a mapped
   region) and option 1's check stays as the backstop.
Answer:

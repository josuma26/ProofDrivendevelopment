# Aeneas limitations & friction log (input for D5 / Phase 2)

| Date | Example | Issue | Workaround |
|------|---------|-------|------------|
| M0 | setup | Needs GNU make on macOS; `ppx_deriving_hash>=0.1.5` not pulled by `opam install ./src` | `brew install make`; install explicitly (tools/setup.sh) |
| M0 | setup | Disk: Charon build ~2.3 GB, Mathlib ~5 GB | delete `charon/charon/target` after copying bins |
| M0 | factorial | Overflow = `fail` (panic). Spec must state precondition `n! ≤ U64.max`; behaviour on overflow is unspecified in design → ambiguity | Only success case proven so far |
| M0 | factorial_iter | Loops become `loop` combinator; `step` doesn't auto-handle them, need `loop.spec_decr_nat` with explicit invariant + measure | Manual loop lemma (candidate for prover skill playbook) |
| M0 | layout | gen and proofs can't both have module `Factorial` | Namespaced `Gen.*` / `Proofs.*` |
| M4 | fixmat | Triply nested loop with `panic!` → "Continue to outer loops are not supported yet"; whole function body dropped | Extract inner loop into its own fn (`dot`) — also nicer for specs |
| M4 | fixmat | Extracted semantics = checked arithmetic (debug). Release builds wrap silently, so proofs don't cover them | `[profile.release] overflow-checks = true` in Cargo.toml |

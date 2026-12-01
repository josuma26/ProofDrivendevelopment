# Concurrency models for PDD — survey (T5.1) and D5 proposal

Status: research notes, 2026-11-30 (§5 added 2026-12-01). **D5 still needs your approval** (see §4).

## 1. What we need
From GOAL.md: protect against **race conditions** and **deadlocks**, and state safety properties
like *"the robot will never move when X"* (M6). Constraints from earlier decisions:
- Lean 4 is the proof language (D3/D4). Specs talk about abstract models; only refinement proofs
  are backend-specific (PLAN §8–9).
- Aeneas (D1) is sequential only. Its docs still list concurrency as unsupported; the maintainers
  say ongoing separation-logic work should eventually lift that (unsafe code, concurrency).
  This is not shipped.
- Same loop as sequential code: English → reqs → Lean spec → **falsify** → approve → prove.

Concurrency properties split into two layers, and the options differ per layer:
| Layer | Examples | Needs |
|---|---|---|
| **Protocol** (who talks to whom, in which order) | deadlock freedom, mutual exclusion, "never moves while E-stop", eventual progress | transition systems / temporal logic |
| **Implementation** (the Rust doing it) | no data race, the lock really protects the invariant, per-message logic is correct | program logic for Rust (or a structure that avoids shared memory) |

## 2. Options surveyed

### Protocol layer (Lean-native)
| Option | What it is | Fit | Caveats |
|---|---|---|---|
| **Own `PDD.LTS`** (thin) | states, actions, `Reachable`, invariants, deadlock freedom as "every reachable non-final state has an enabled action", weak fairness later | Full control; same `@[req]`/falsify/approval machinery; executable models → bounded state exploration for falsify | We write the temporal rules ourselves (small for safety; liveness more work) |
| **Leslie** (TLA in Lean 4) | Shallow TLA embedding: refinement mappings with stuttering, CIVL-style layers / Lipton reduction, leads-to and WF1 rules, random simulation of invariants; examples TicketLock, TwoPhaseCommit, KVStore, Paxos (partial) | Closest to what we need; has liveness rules; random simulation ≈ our falsify; Apache-2.0 | Young (one version, 18 stars, some `sorry`s in examples); targets Lean v4.27, we're on v4.36 |
| **Lentil** | LTL proof infrastructure in Lean 4, ported from coq-tla (Leslie builds on it) | Temporal-logic core | Lower-level than Leslie |
| **Veil** (verse-lab, CAV'25, POPL'26 tutorial) | Transition-system verifier in Lean 4: imperative action language → first-order VCs, SMT (cvc5/Z3), bounded model checking, counterexample widgets | Push-button safety proofs + counterexamples fit our "break it first" loop well | **Safety only**, liveness on its roadmap; heavier dependency (SMT); Lean-version pinning |
| LeanLTL | Unifying framework for linear temporal logics | Theory | Prototype |

### Implementation layer (Rust)
| Option | What it is | Fit | Caveats |
|---|---|---|---|
| **Actor / message-passing + Aeneas** | Each component is a sequential `step(state, msg) -> (state, msgs)` function. Aeneas verifies it refines one LTS action. Threads and channels are a small, trusted runtime | Reuses everything we built; no shared memory → no data races by construction; protocol properties proven on the LTS | Runtime is trusted (mitigate with loom/shuttle); excludes fine-grained shared-memory code |
| **Verus** | SMT-based Rust verifier, linear ghost state, `tokenized_state_machine!` for multi-threaded code, `AtomicInvariant` for atomics; actively used for systems code (FMCAD'26 tutorial) | Most mature path for real shared-memory concurrent Rust today | **Not Lean**: a second prover and spec language. Would be a second backend behind `PDD.Refine`, with Lean specs translated or mirrored |
| **Iris-Lean** | Lean 4 port of Iris concurrent separation logic: MoSeL proof mode, UPred, invariants, later credits; most of HeapLang ported | The "right" long-term foundation for fine-grained concurrency in Lean | Unfinished: atomic updates, total WP, STS, saved props, `iinv` still missing (Iris workshop 2026). No Rust semantics on top |
| **RefinedRust / Corten** (Rocq + Iris) | Foundational Rust verification incl. unsafe; Corten inherits Iris concurrency | Strong guarantees | Rocq, not Lean; a different toolchain entirely |
| **hax → Lean** | Now routes through Charon + Aeneas | Same as Aeneas | No unsafe / interior mutability |

### Testing (the falsify step for concurrency)
| Tool | Approach | Use in PDD |
|---|---|---|
| **loom** | Exhaustive interleavings under the C11 memory model, with state reduction and a preemption bound | `pdd falsify` for the small trusted runtime (channels, mailbox) |
| **shuttle** (AWS) | Randomised scheduling incl. PCT; not sound, scales to larger tests | Whole-system smoke tests of the actor runtime and examples |
| Executable LTS + BFS / random walk (ours or Leslie's simulator) | Explore reachable protocol states up to a bound | Counterexample traces for unapproved protocol specs, same as today's `COUNTER` |

## 3. Assessment
- **No single tool covers both layers in Lean today.** Iris-Lean is the eventual answer for
  shared memory, but it is incomplete and has no Rust semantics. Verus is mature but outside Lean.
- The actor structure turns concurrency into **sequential code (Aeneas, already working) plus a
  protocol model (LTS, Lean-native)**. Most robotics-style software (sensor → planner → actuator,
  E-stop) fits it naturally, and it lines up with the diagram plans (TD.1–TD.4: component and
  sequence diagrams become the LTS and its allowed channels).
- Deadlock freedom and "never moves when E-stop" are **invariants over reachable LTS states**:
  safety properties, cheap to falsify (bounded exploration) and to prove. Liveness ("eventually
  stops") needs fairness assumptions and is better done second.

## 4. D5 proposal (needs approval)
**Phase 2a (now):** *LTS protocol models + actor-structured Rust.*
1. `spec/PDD/LTS.lean`: transition systems, `Reachable`, `Invariant`, `DeadlockFree`, simulation /
   refinement (stuttering allowed). Borrow Leslie's design (refinement mappings, WF1) and port
   pieces rather than depending on it, because of the Lean-version pin. Re-evaluate the dependency
   once it tracks current Lean.
2. Refinement link: an Aeneas-verified `step` function implements an LTS action (`PDD.Refine`
   style). The thread/channel runtime is the trusted base, kept tiny and tested with
   **loom** (exhaustive) and **shuttle** (random/PCT).
3. Falsify for protocols: executable LTS + bounded BFS with trace counterexamples.
4. Pilots (T5.3): bounded producer/consumer, dining philosophers (deadlock freedom, with a
   deliberately deadlocking variant as the "mutant"), then the M6 robot E-stop.

**Phase 2b (later, optional):** fine-grained shared memory (atomics, locks): either Verus as a
second backend behind `PDD.Refine`, or Iris-Lean once atomic updates and WP are ported. Revisit
mid-2027. **Veil** is the candidate if SMT-automated protocol proofs become the bottleneck
(safety only).

Decision asked: approve 2a as D5 (and 2b as "deferred, revisit")? Alternatives: adopt Veil now as
the protocol layer, or commit to Verus for implementation-level concurrency.

## 5. Long-term language strategy: move to Rocq + Iris, or build our own framework?
Question (2026-12-01): we want to support several languages eventually (Round 2: Java, Kotlin,
Scala, maybe Python). Should we move to Rocq + Iris, or build our own framework for modelling
languages?

**Recommendation: neither as stated.** Stay in Lean, keep the spec layer language-independent,
add a translator (backend) per language, and for stateful/concurrent code bet on **Iris-Lean**
rather than moving to Rocq. Don't build a semantics framework from scratch.

### Iris already is "a framework to model different languages"
Iris is parameterised by a language's operational semantics: define the semantics and you get a
concurrent separation logic for that language. That's how the Rocq ecosystem covers Rust
(RustBelt, RefinedRust), Go (Perennial/Goose) and WebAssembly (Iris-Wasm). An in-house
language-modelling framework would mean re-inventing Iris (about a decade of work), so that option
is out. The real question is which ecosystem to get Iris in.

### Why not move to Rocq
| | Rocq + Iris | Lean (+ Iris-Lean as it matures) |
|---|---|---|
| Concurrency / separation logic today | Mature; Rust, Go and Wasm models exist | Iris-Lean incomplete (atomic updates, weakest preconditions missing) |
| Maths library for specs | MathComp, smaller | Mathlib; fixmat relied on it, M6 robotics will too |
| AI provers (our proof strategy) | Weaker ecosystem | Much stronger. A 2026 paper used an LLM agent to prove 72 not-yet-ported Iris-Lean lemmas |
| What we've built | Rewrite the framework, falsify, both skills | Kept |
| Rust | RefinedRust (handles unsafe; research-grade tooling) | Aeneas/hax (safe Rust, working now) |
| Java / Kotlin / Scala / Python | Nothing ready-made | Nothing ready-made |

Moving gets us mature concurrency reasoning and costs everything else, and it doesn't cover the
Round-2 languages either.

### Plan
1. **The spec layer is the product.** English → requirements → Lean statements over Mathlib
   models, plus approval, falsify and coverage, is already language-agnostic. Every new language
   plugs in underneath through the backend adapter interface (R2.1).
2. **One backend per language, cheapest faithful option first:**
   - Rust: Aeneas (have it).
   - Kotlin/Scala: translate a pure-functional subset Aeneas-style. Restrictive: excludes
     mutation, nulls, exceptions.
   - Python: falsification only.
   - Real Java/JVM with mutation, aliasing or concurrency: an operational semantics embedded in a
     separation logic, i.e. Iris-Lean, Goose-style. Consider modelling an intermediate representation
     (JVM bytecode, MIR, Wasm) so one semantics covers several source languages.
3. **Invest in Iris-Lean instead of switching:** track it and fill missing lemmas with our own
   proving agents (on-mission for this project).
4. **Concurrency meanwhile:** the D5 proposal in §4 (LTS protocol models + actor-structured
   code), which needs no separation logic.

### When to revisit
If by **late 2027** Iris-Lean still lacks weakest preconditions and atomic updates, *and* we
actually need fine-grained shared-memory proofs, use Rocq/Iris or Verus for that **one backend
only**, keeping the spec layer in Lean. That puts a seam between two provers (some loss of
end-to-end trust), but it stays contained.

Additional sources for this section: Perennial/Goose (Go in Iris): https://github.com/mit-pdos/perennial ·
Iris-Wasm: https://iris-project.org · LLM-proven Iris-Lean lemmas: https://www.alphaxiv.org/abs/2607.06341

## Sources
- Aeneas limitations (concurrency unsupported; separation-logic WIP): https://github.com/AeneasVerif/aeneas
- Iris-Lean: https://github.com/leanprover-community/iris-lean · paper: https://arxiv.org/pdf/2609.24252 ·
  status talk (Iris workshop 2026): https://iris-project.org/workshop-2026/slides/liu.pdf
- Verus state machines: https://verus-lang.github.io/verus/state_machines · paper: https://arxiv.org/pdf/2303.05491 ·
  FMCAD'26 tutorial: https://repositum.tuwien.at/handle/20.500.12708/230444
- Leslie (TLA in Lean 4): https://reservoir.lean-lang.org/@rupakm/leslie · Lentil: https://reservoir.lean-lang.org/@verse-lab/lentil
- Veil: https://github.com/verse-lab/veil · https://lean-lang.org/use-cases/veil/ · CAV'25: https://ilyasergey.net/assets/pdf/papers/veil-cav25.pdf
- LeanLTL: https://arxiv.org/pdf/2507.01780
- RefinedRust: https://plv.mpi-sws.org/refinedrust · OOPSLA'26: https://iris-project.org/pdfs/2026-oopsla-refinedrust2.pdf · Corten: https://arxiv.org/pdf/2609.04372
- hax Lean backend: https://hax.cryspen.com/manual/lean/
- loom: https://docs.rs/crate/loom/0.5.5/source/README.md · shuttle: https://github.com/awslabs/shuttle
- RustMC (model checking concurrent Rust): https://pure.royalholloway.ac.uk/en/publications/rustmc-automated-verification-of-real-world-concurrent-rust/

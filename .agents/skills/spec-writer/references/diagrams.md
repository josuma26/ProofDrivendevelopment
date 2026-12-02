Position: **diagrams are normative unless marked otherwise.** They state structure
(components, states) and interaction (edges) that prose often leaves out. The tools must turn
them into requirements and cross-check them against the prose, other diagrams and the code.

## Extraction
Parse each diagram (Mermaid deterministically; images via a vision model) into
`design/<x>.diagrams.json`: nodes, edges, labels, guards, diagram kind. Each element becomes a
requirement whose source quote is the diagram line, so stable IDs and STALE detection work
unchanged.

| Diagram kind | Yields |
|---|---|
| component / architecture | component definitions; **allowed dependencies** (edges); with closed-world reading, **forbidden** dependencies (non-edges) |
| sequence | message ordering and protocol constraints (traces); who initiates; request/response pairing |
| state machine | states, transitions, guards → transition system (`PDD.LTS`, ties to D5); "never moves when X" = invariant over reachable states |
| flowchart | algorithm structure. Usually illustrative, but labels carry semantics (sortedness direction) |
| class / ER | data types, fields, cardinalities → type invariants |

## Rules the spec-writer must enforce (flag otherwise)
1. **Every node must be defined.** If a diagram mentions C1, C2…, the doc must say what each
   one is (a module, crate, struct, state, actor) and what it is responsible for. Undefined node →
   "undefined component" question. Each defined component must map to a code entity (crate,
   module, type, function); unmapped → coverage gap.
2. **Every edge must have a meaning.** Call? Message? Data flow? Ownership? Its direction,
   and sync vs async. Unlabeled edges between components produce a question.
3. **Closed vs open world.** Does a missing edge mean "must not interact"? Ask once per diagram,
   then record the answer. The closed-world reading is where most of the *implicit* spec lives
   ("C3 never talks to C1 directly").
4. **Diagram role.** Normative (default) or illustrative. Ask when the diagram depicts *how*
   (flowchart) while the prose only says *what*.
5. **Cross-checks (conflicts are errors, not questions):**
   - prose ↔ diagram: prose says "C2 notifies C1" but there is no C2→C1 edge; prose names a
     component absent from the diagram
   - diagram ↔ diagram: the same component has different neighbours or states in two diagrams
   - diagram ↔ code: the **call graph from Charon's LLBC** has a C1→C3 call that the diagram
     forbids (closed world), or a diagram edge has no corresponding call or channel. This is
     checkable *without proofs*, which makes it a cheap early win.
   - state machine ↔ code: every Rust state/enum variant appears in the diagram and vice versa
6. **Provenance.** Requirements derived (fully or partly) from a diagram are labeled `from-diagram`
   in reqs.md and in `pdd review`, so the user sees inferred meaning explicitly (lesson 1.4).

## Tooling (`tools/pdd diagrams [doc] [--code]`)
Extracts every Mermaid block into `design/<x>.diagrams.json` and reports UNDEFINED / UNDIAGRAMMED
components, UNLABELED edges, CONFLICTs (neighbours differ between flowcharts; "Only X may … Y"
contradicted by an edge into Y), CLOSED? (closed-world reading not stated) and ROLE? (algorithm
flowcharts: normative or illustrative?). Turn each finding into a question or a doc fix.
`--code` checks the closed-world reading against the Rust call graph (Charon LLBC): components map
to modules by name, and a component defined as another doc's system (`- **Command link**: …
design/cmdlink.md`) maps to that crate. A call between two components without an edge is an ARCH
violation. Validate with a mutant (one forbidden call), which must be reported.

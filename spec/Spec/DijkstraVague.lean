import PDD
import Gen.Dijkstra
/-!
# Spec: dijkstra_vague   (from design/dijkstra_vague.md, requirements in design/dijkstra_vague.reqs.md)

Abstract model: a graph with nodes `0 … n-1` and directed edges carrying natural-number weights,
read from the Rust input (row-major `n × n` matrix of `u64`, `u64::MAX` = "no edge").
A path is a list of nodes; its length is the sum of its edge weights.
The design doc is very terse; most open points are in design/dijkstra_vague.ambiguities.md.
Statements only; proofs live in `proofs/Proofs/DijkstraVague.lean`.
-/
open Aeneas Aeneas.Std

namespace Spec.DijkstraVague

/-- R1 (definition): the weighted graph. Nodes are the numbers `0 … n-1`. There is a directed
edge from node `i` to node `j` with weight `d` exactly when both nodes exist and the matrix entry
`w[i*n + j]` is present, is not the "no edge" marker `u64::MAX`, and equals `d`. -/
@[req "dijkstra_vague#R1"]
def Edge (w : Slice U64) (n i j d : ℕ) : Prop :=
  i < n ∧ j < n ∧ ∃ x : U64, w.val[i * n + j]? = some x ∧ x.val ≠ U64.max ∧ x.val = d

/-- R2 (definition): `p` is a path from `s` to `t` of length `d`: `p` is a non-empty list of
nodes starting at `s` and ending at `t`, each consecutive pair of nodes is joined by an edge
(R1), and `d` is the sum of the weights of those edges. A single node `[s]` is a path from `s`
to itself of length 0. Nodes may repeat. -/
@[req "dijkstra_vague#R2"]
def IsPath (w : Slice U64) (n s t : ℕ) (p : List ℕ) (d : ℕ) : Prop :=
  p.head? = some s ∧ p.getLast? = some t ∧
  ∃ ds : List ℕ, ds.length + 1 = p.length ∧ ds.sum = d ∧
    ∀ k, k < ds.length → Edge w n (p.getD k 0) (p.getD (k + 1) 0) (ds.getD k 0)

/-- R3 (definition): `d` is the shortest-path distance from `s` to `t`: some path from `s` to
`t` has length `d`, and no path from `s` to `t` is shorter than `d`. -/
@[req "dijkstra_vague#R3"]
def IsShortestDist (w : Slice U64) (n s t d : ℕ) : Prop :=
  (∃ p, IsPath w n s t p d) ∧ ∀ p d', IsPath w n s t p d' → d ≤ d'

/-- R4 (definition check): "the shortest path length" is well defined: whenever node `t` can be
reached from `s` by some path, there is exactly one shortest-path distance from `s` to `t`. -/
@[req "dijkstra_vague#R4"]
def R4 : Prop :=
  ∀ (w : Slice U64) (n s t : ℕ), (∃ p d, IsPath w n s t p d) →
    ∃! d, IsShortestDist w n s t d

/-- R5 (assumption): the input is a well-formed graph with a starting node in it: the starting
node `src` is one of the nodes `0 … n-1`, and the weight matrix has exactly `n × n` entries. -/
@[req "dijkstra_vague#R5"]
def WellFormed (w : Slice U64) (n src : Usize) : Prop :=
  src.val < n.val ∧ w.val.length = n.val * n.val

/-- R6 (assumption): path lengths stay in range: for every node `u` reachable from the start and
every edge `u → v`, the shortest distance to `u` plus the weight of that edge is strictly less
than `u64::MAX` (2^64 − 1). In particular every reachable node's shortest distance is below
`u64::MAX`. -/
@[req "dijkstra_vague#R6"]
def NoOverflow (w : Slice U64) (n src : Usize) : Prop :=
  ∀ u v d e, IsShortestDist w n.val src.val u d → Edge w n.val u v e → d + e < U64.max

/-- R7: for a well-formed input (R5) whose path lengths stay in range (R6), `dijkstra`
terminates without panicking and returns a list with one entry per node, where the entry of
every node reachable from the start (including the start itself, with 0) is the length of a
shortest path from the start to that node. Nothing is said here about unreachable nodes. -/
@[req "dijkstra_vague#R7"]
def R7 : Prop :=
  ∀ (w : Slice U64) (n src : Usize), WellFormed w n src → NoOverflow w n src →
    dijkstra.dijkstra w n src ⦃ r =>
      r.val.length = n.val ∧
      ∀ v d, IsShortestDist w n.val src.val v d → (r.val[v]?).map (·.val) = some d ⦄

end Spec.DijkstraVague

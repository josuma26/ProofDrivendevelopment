import PDD
import Gen.Dijkstra
/-!
# Spec: dijkstra_medium   (from design/dijkstra_medium.md, requirements in design/dijkstra_medium.reqs.md)

Abstract model: the weight table `w : Slice U64` (row-major, `w[i*n+j]`) defines a directed
graph on nodes `0 … n−1` with natural-number edge costs; `dijkstra.INF` (= `u64::MAX`) marks
"no edge". Paths are vertex lists; a path's length is the sum of its edge costs. Distances are
compared as natural numbers (`.val`).
Statements only; proofs live in `proofs/Proofs/DijkstraMedium.lean`.
-/
open Aeneas Aeneas.Std

namespace Spec.DijkstraMedium

/-- R6 (definition): the nodes of a graph with `n` nodes are exactly the numbers `0 … n−1`. -/
@[req "dijkstra_medium#R6"]
def IsNode (n v : ℕ) : Prop := v < n

/-- R7 (assumption): the weight table is an n×n table, i.e. it has exactly `n * n` entries. -/
@[req "dijkstra_medium#R7"]
def WellFormed (w : Slice U64) (n : ℕ) : Prop := w.val.length = n * n

/-- R8 (definition): there is a (directed) edge from node `i` to node `j` with cost `c` exactly
when both are nodes and the table entry at row `i`, column `j` (position `i * n + j`, row-major)
is not `INF` and equals `c`. An entry equal to `INF` means "no edge from i to j". -/
@[req "dijkstra_medium#R8"]
def EdgeCost (w : Slice U64) (n i j c : ℕ) : Prop :=
  IsNode n i ∧ IsNode n j ∧ ∃ x : U64, w.val[i * n + j]? = some x ∧ x ≠ dijkstra.INF ∧ x.val = c

/-- R10 (assumption, scoping the formalized core): the sum of all table entries that are real
edges (not `INF`) is strictly less than `INF` (2^64 − 1). Then no path can be so long that its
length overflows 64 bits or collides with `INF`. What should happen when this fails is open
(ambiguity A2). -/
@[req "dijkstra_medium#R10"]
def CostsFit (w : Slice U64) : Prop :=
  ((w.val.filter (· ≠ dijkstra.INF)).map (·.val)).sum < U64.max

/-- R13 (definition): `p` is a path from `s` to `t` of length `c`: `p` is a non-empty list of
nodes that starts at `s` and ends at `t`, every two consecutive nodes are joined by an edge, and
`c` is the sum of the costs of those edges. The one-node path `[s]` goes from `s` to `s` and has
length 0. (Nodes may repeat; see R15 for why this does not change shortest lengths.) -/
@[req "dijkstra_medium#R13"]
def IsPath (w : Slice U64) (n s t : ℕ) (p : List ℕ) (c : ℕ) : Prop :=
  p.head? = some s ∧ p.getLast? = some t ∧ (∀ x ∈ p, IsNode n x) ∧
  ∃ cs : List ℕ, List.Forall₂ (fun (e : ℕ × ℕ) ce => EdgeCost w n e.1 e.2 ce) (p.zip p.tail) cs ∧
    c = cs.sum

/-- R14 (definition): `d` is the length of the shortest path from `s` to `t`: some path from `s`
to `t` has length `d`, and every path from `s` to `t` has length at least `d`. -/
@[req "dijkstra_medium#R14"]
def ShortestDist (w : Slice U64) (n s t d : ℕ) : Prop :=
  (∃ p, IsPath w n s t p d) ∧ ∀ p c, IsPath w n s t p c → d ≤ c

/-- R15 (definition check): allowing repeated nodes in paths does not change "shortest": every
path from `s` to `t` can be replaced by one that visits no node twice and is no longer. -/
@[req "dijkstra_medium#R15"]
def R15 : Prop :=
  ∀ (w : Slice U64) (n s t : ℕ) (p : List ℕ) (c : ℕ), IsPath w n s t p c →
    ∃ q c', IsPath w n s t q c' ∧ q.Nodup ∧ c' ≤ c

/-- R19 (assumption): the start node is one of the graph's nodes (`start < n`). -/
@[req "dijkstra_medium#R19"]
def ValidStart (n src : ℕ) : Prop := IsNode n src

/-- R12: for an n×n table, a start node in range and costs that fit (R10), `dijkstra` does not
panic and returns a list with exactly one entry per node (length `n`). -/
@[req "dijkstra_medium#R12"]
def R12 : Prop :=
  ∀ (w : Slice U64) (n src : Usize), WellFormed w n.val → ValidStart n.val src.val → CostsFit w →
    dijkstra.dijkstra w n src ⦃ r => r.val.length = n.val ⦄

/-- R16: under the same conditions, for every node `v` reachable from the start, the entry for
`v` in the result is the length of the shortest path from the start to `v`. -/
@[req "dijkstra_medium#R16"]
def R16 : Prop :=
  ∀ (w : Slice U64) (n src : Usize), WellFormed w n.val → ValidStart n.val src.val → CostsFit w →
    dijkstra.dijkstra w n src ⦃ r =>
      ∀ v d, ShortestDist w n.val src.val v d → (r.val[v]?).map (·.val) = some d ⦄

/-- R17: under the same conditions, every node `v` that cannot be reached from the start (no
path from the start to `v` exists) gets `INF` in the result. -/
@[req "dijkstra_medium#R17"]
def R17 : Prop :=
  ∀ (w : Slice U64) (n src : Usize), WellFormed w n.val → ValidStart n.val src.val → CostsFit w →
    dijkstra.dijkstra w n src ⦃ r =>
      ∀ v, IsNode n.val v → (¬ ∃ p c, IsPath w n.val src.val v p c) →
        r.val[v]? = some dijkstra.INF ⦄

/-- R18: under the same conditions, the entry for the start node itself is 0. -/
@[req "dijkstra_medium#R18"]
def R18 : Prop :=
  ∀ (w : Slice U64) (n src : Usize), WellFormed w n.val → ValidStart n.val src.val → CostsFit w →
    dijkstra.dijkstra w n src ⦃ r => (r.val[src.val]?).map (·.val) = some 0 ⦄

end Spec.DijkstraMedium

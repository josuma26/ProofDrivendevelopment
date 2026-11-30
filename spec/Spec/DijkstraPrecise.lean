import PDD
import Gen.Dijkstra
/-!
# Spec: dijkstra   (from design/dijkstra_precise.md, requirements in design/dijkstra_precise.reqs.md)

Abstract model: the graph is the slice `w` read as a row-major `n × n` matrix of `u64`
(abstracted to `ℕ` via `.val`); the value `2^64 − 1` (= `INF`) means "no edge".
Paths are non-empty `List ℕ` of node numbers; path lengths are natural numbers.
The model is a *relation* (shortest-path property), so behaviors are direct triples
`dijkstra w n src ⦃ d => … ⦄` (= terminates without panicking and the result satisfies …).
Statements only; proofs live in `proofs/Proofs/DijkstraPrecise.lean`.
-/
open Aeneas Aeneas.Std

namespace Spec.DijkstraPrecise

/-! ## Definitions -/

/-- R1 (definition): the nodes of a graph with `n` nodes are exactly the numbers `0 … n−1`,
i.e. `v` is a node iff `v < n`. -/
@[req "dijkstra_precise#R1"]
def Node (n v : ℕ) : Prop := v < n

/-- R3 (definition): there is a directed edge `i → j` of weight `c` iff `i` and `j` are nodes
and the entry at row-major position `i·n + j` of `w` exists, has value `c`, and is not
`INF = 2^64 − 1` (which means "no edge"). -/
@[req "dijkstra_precise#R3"]
def Edge (w : Slice U64) (n i j c : ℕ) : Prop :=
  Node n i ∧ Node n j ∧ ∃ x : U64, w.val[i * n + j]? = some x ∧ x.val = c ∧ c ≠ 2 ^ 64 - 1

/-- R4 (definition): the constant `INF` in the code equals `2^64 − 1`. -/
@[req "dijkstra_precise#R4"]
def R4 : Prop := dijkstra.INF.val = 2 ^ 64 - 1

/-- R7 (definition): `p` is a path from `s` to `t`: a non-empty sequence of nodes that starts
with `s`, ends with `t`, and in which every consecutive pair `p[i], p[i+1]` is an edge (of
some weight). A single node `[s]` is the empty path (k = 0) from `s` to itself. -/
@[req "dijkstra_precise#R7"]
def IsPath (w : Slice U64) (n s t : ℕ) (p : List ℕ) : Prop :=
  p.head? = some s ∧ p.getLast? = some t ∧ (∀ v ∈ p, Node n v) ∧
  ∀ (i : ℕ) (h : i + 1 < p.length), ∃ c, Edge w n p[i] p[i + 1] c

/-- R8 (definition): `L` is the length of the non-empty node sequence `p`: there is a list `ds`
of weights, one per consecutive pair, where `ds[k]` is the weight of the edge `p[k] → p[k+1]`,
and `L` is the sum of `ds`. A single node (no edges) has length 0. -/
@[req "dijkstra_precise#R8"]
def PathLength (w : Slice U64) (n : ℕ) (p : List ℕ) (L : ℕ) : Prop :=
  ∃ ds : List ℕ, ds.length + 1 = p.length ∧ ds.sum = L ∧
    ∀ k < ds.length, Edge w n (p.getD k 0) (p.getD (k + 1) 0) (ds.getD k 0)

/-- R9 (definition): the empty path (a single node `v`, k = 0) has length 0, and no other
length. -/
@[req "dijkstra_precise#R9"]
def R9 : Prop := ∀ (w : Slice U64) (n v L : ℕ), PathLength w n [v] L ↔ L = 0

/-- R10 (definition): `t` is reachable from `s` iff some path from `s` to `t` exists. -/
@[req "dijkstra_precise#R10"]
def Reachable (w : Slice U64) (n s t : ℕ) : Prop := ∃ p, IsPath w n s t p

/-! ## Preconditions (assumptions) -/

/-- R11 (assumption): the slice `w` has exactly `n·n` entries. -/
@[req "dijkstra_precise#R11"]
def LenOk (w : Slice U64) (n : Usize) : Prop := w.val.length = n.val * n.val

/-- R12 (assumption): the source `src` is a node, i.e. `src < n`. -/
@[req "dijkstra_precise#R12"]
def SrcOk (n src : Usize) : Prop := src.val < n.val

/-- R13 (assumption): every *simple* path in the graph (between any two nodes, no node
repeated) has length strictly below `INF = 2^64 − 1`. -/
@[req "dijkstra_precise#R13"]
def SimplePathsBounded (w : Slice U64) (n : ℕ) : Prop :=
  ∀ s t p L, IsPath w n s t p → p.Nodup → PathLength w n p L → L < 2 ^ 64 - 1

/-! ## Behaviors -/

/-- R6: self-loops are irrelevant: for two graphs that both satisfy the preconditions (R11–R13)
and agree on every entry `w[i·n + j]` with `i ≠ j` (they may differ arbitrarily on the
diagonal, i.e. on self-loops), `dijkstra` gives exactly the same outcome. -/
@[req "dijkstra_precise#R6"]
def R6 : Prop :=
  ∀ (w w' : Slice U64) (n src : Usize),
    LenOk w n → LenOk w' n → SrcOk n src →
    SimplePathsBounded w n.val → SimplePathsBounded w' n.val →
    (∀ i j, i < n.val → j < n.val → i ≠ j →
      w.val[i * n.val + j]? = w'.val[i * n.val + j]?) →
    dijkstra.dijkstra w n src = dijkstra.dijkstra w' n src

/-- R14: under the preconditions (R11–R13), if the source has at least one outgoing edge to a
node other than itself, `dijkstra` does not panic and returns a list of exactly `n` entries.
(The case "source has no outgoing edges" is disputed — see R15 / A1.) -/
@[req "dijkstra_precise#R14"]
def R14 : Prop :=
  ∀ (w : Slice U64) (n src : Usize),
    LenOk w n → SrcOk n src → SimplePathsBounded w n.val →
    (∃ j c, j ≠ src.val ∧ Edge w n.val src.val j c) →
    dijkstra.dijkstra w n src ⦃ d => d.val.length = n.val ⦄

/-- R16: under the preconditions (R11–R13), `dijkstra` does not panic, and for every node `t`
that has an entry `x = dist[t]` in the returned list and is reachable from `src`: `x` is the
length of some path from `src` to `t`, and no path from `src` to `t` is shorter than `x`
(i.e. `x` is the minimum path length). -/
@[req "dijkstra_precise#R16"]
def R16 : Prop :=
  ∀ (w : Slice U64) (n src : Usize),
    LenOk w n → SrcOk n src → SimplePathsBounded w n.val →
    dijkstra.dijkstra w n src ⦃ d =>
      ∀ t x, Node n.val t → d.val[t]? = some x → Reachable w n.val src.val t →
        (∃ p, IsPath w n.val src.val t p ∧ PathLength w n.val p x.val) ∧
        (∀ p L, IsPath w n.val src.val t p → PathLength w n.val p L → x.val ≤ L) ⦄

/-- R17: under the preconditions (R11–R13), `dijkstra` does not panic, and for every node `t`
that has an entry `x = dist[t]` in the returned list and is *not* reachable from `src`,
`x = INF = 2^64 − 1`. -/
@[req "dijkstra_precise#R17"]
def R17 : Prop :=
  ∀ (w : Slice U64) (n src : Usize),
    LenOk w n → SrcOk n src → SimplePathsBounded w n.val →
    dijkstra.dijkstra w n src ⦃ d =>
      ∀ t x, Node n.val t → d.val[t]? = some x → ¬ Reachable w n.val src.val t →
        x.val = 2 ^ 64 - 1 ⦄

/-- R18: whenever the preconditions (R11–R13) hold, `dijkstra` terminates without panicking
(for every graph, including those whose source has no outgoing edges). -/
@[req "dijkstra_precise#R18"]
def R18 : Prop :=
  ∀ (w : Slice U64) (n src : Usize),
    LenOk w n → SrcOk n src → SimplePathsBounded w n.val →
    dijkstra.dijkstra w n src ⦃ _ => True ⦄

end Spec.DijkstraPrecise

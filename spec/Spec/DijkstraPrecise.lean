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

Testability (`tools/pdd falsify`): every unbounded quantifier lives in a named `@[req]` predicate
(`PathLength`, `Reachable`, `MinPathLength`, `SimplePathsBounded`, `SameExceptSelfLoops`) that has
a brute-force `@[pdd_oracle]` (correctness obligations O1–O5), and `genInput` / `genInputPair` produce valid
inputs (n ≤ 5).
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

/-- R21 (definition): `L` is the minimum length over all paths from `s` to `t`: some path from
`s` to `t` has length `L`, and every path from `s` to `t` has length at least `L`. -/
@[req "dijkstra_precise#R21"]
def MinPathLength (w : Slice U64) (n s t L : ℕ) : Prop :=
  (∃ p, IsPath w n s t p ∧ PathLength w n p L) ∧
  ∀ p L', IsPath w n s t p → PathLength w n p L' → L ≤ L'

/-! ## Preconditions (assumptions) -/

/-- R11 (assumption): the slice `w` has exactly `n·n` entries. If violated, the behaviour is
unspecified (caller's responsibility). -/
@[req "dijkstra_precise#R11"]
def LenOk (w : Slice U64) (n : Usize) : Prop := w.val.length = n.val * n.val

/-- R12 (assumption): the source `src` is a node, i.e. `src < n`. If violated, the behaviour is
unspecified (caller's responsibility). -/
@[req "dijkstra_precise#R12"]
def SrcOk (n src : Usize) : Prop := src.val < n.val

/-- R13 (assumption): every *simple* path in the graph (between any two nodes, no node
repeated) has length strictly below `INF = 2^64 − 1`. If violated, the behaviour is unspecified
(caller's responsibility). -/
@[req "dijkstra_precise#R13"]
def SimplePathsBounded (w : Slice U64) (n : ℕ) : Prop :=
  ∀ s t p L, IsPath w n s t p → p.Nodup → PathLength w n p L → L < 2 ^ 64 - 1

/-! ## Behaviors -/

/-- R23 (definition, used by R6): `w` and `w'` describe graphs on `n` nodes that differ at most in
their self-loops: for all nodes `i ≠ j`, the entries at position `i·n + j` are the same (both
missing or both present with equal value). -/
@[req "dijkstra_precise#R23"]
def SameExceptSelfLoops (w w' : Slice U64) (n : ℕ) : Prop :=
  ∀ i, i < n → ∀ j, j < n → i ≠ j → w.val[i * n + j]? = w'.val[i * n + j]?


/-- R6: self-loops are irrelevant: for two graphs that both satisfy the preconditions (R11–R13)
and agree on every entry `w[i·n + j]` with `i ≠ j` (they may differ arbitrarily on the
diagonal, i.e. on self-loops), `dijkstra` succeeds on both and returns exactly the same list.
(Stated as a nested triple so it is executable; non-failure is anyway required by R18.) -/
@[req "dijkstra_precise#R6"]
def R6 : Prop :=
  ∀ (w w' : Slice U64) (n src : Usize),
    LenOk w n → LenOk w' n → SrcOk n src →
    SimplePathsBounded w n.val → SimplePathsBounded w' n.val →
    SameExceptSelfLoops w w' n.val →
    dijkstra.dijkstra w n src ⦃ d => dijkstra.dijkstra w' n src ⦃ d' => d.val = d'.val ⦄ ⦄

/-- R14: under the preconditions (R11–R13), `dijkstra` does not panic and always returns a
list of exactly `n` entries (also when the source has no outgoing edges). -/
@[req "dijkstra_precise#R14"]
def R14 : Prop :=
  ∀ (w : Slice U64) (n src : Usize),
    LenOk w n → SrcOk n src → SimplePathsBounded w n.val →
    dijkstra.dijkstra w n src ⦃ d => d.val.length = n.val ⦄

/-- R16: under the preconditions (R11–R13), `dijkstra` does not panic, and for every node `t`
that is reachable from `src`, the entry `dist[t]` (which exists by R14) is the minimum length
over all paths from `src` to `t` (R21). -/
@[req "dijkstra_precise#R16"]
def R16 : Prop :=
  ∀ (w : Slice U64) (n src : Usize),
    LenOk w n → SrcOk n src → SimplePathsBounded w n.val →
    dijkstra.dijkstra w n src ⦃ d =>
      ∀ t x, Node n.val t → d.val[t]? = some x → Reachable w n.val src.val t →
        MinPathLength w n.val src.val t x.val ⦄

/-- R17: under the preconditions (R11–R13), `dijkstra` does not panic, and for every node `t`
that is *not* reachable from `src`, the entry `dist[t]` (which exists by R14) is
`INF = 2^64 − 1`. -/
@[req "dijkstra_precise#R17"]
def R17 : Prop :=
  ∀ (w : Slice U64) (n src : Usize),
    LenOk w n → SrcOk n src → SimplePathsBounded w n.val →
    dijkstra.dijkstra w n src ⦃ d =>
      ∀ t x, Node n.val t → d.val[t]? = some x → ¬ Reachable w n.val src.val t →
        x.val = 2 ^ 64 - 1 ⦄

/-- R18: whenever the preconditions (R11–R13) hold, `dijkstra` terminates without panicking. -/
@[req "dijkstra_precise#R18"]
def R18 : Prop :=
  ∀ (w : Slice U64) (n src : Usize),
    LenOk w n → SrcOk n src → SimplePathsBounded w n.val →
    dijkstra.dijkstra w n src ⦃ _ => True ⦄

/-! ## Testing support: executable oracles (+ correctness obligations) and input generators -/

/-- executable edge weight: `some c` iff there is an edge `i → j` of weight `c` (R3) -/
def edgeW (w : Slice U64) (n i j : ℕ) : Option ℕ :=
  if i < n ∧ j < n then
    match w.val[i * n + j]? with
    | some x => if x.val = 2 ^ 64 - 1 then none else some x.val
    | none => none
  else none

/-- executable path length: sum of edge weights, `none` if empty or some step is not an edge -/
def pathLen? (w : Slice U64) (n : ℕ) : List ℕ → Option ℕ
  | [] => none
  | [_] => some 0
  | a :: b :: rest => do
    let c ← edgeW w n a b
    let r ← pathLen? w n (b :: rest)
    pure (c + r)

/-- oracle for `PathLength` -/
@[pdd_oracle PathLength]
def pathLengthB (w : Slice U64) (n : ℕ) (p : List ℕ) (L : ℕ) : Bool := pathLen? w n p == some L

/-- O1 (oracle): the executable `pathLengthB` decides `PathLength` (R8). -/
@[req "dijkstra_precise#O1"]
def O1 : Prop := ∀ (w : Slice U64) (n : ℕ) (p : List ℕ) (L : ℕ),
  PathLength w n p L ↔ pathLengthB w n p L = true

/-- one BFS round: `t` is marked if already marked or some marked `i` has an edge `i → t` -/
def reachRound (w : Slice U64) (n : ℕ) (r : List Bool) : List Bool :=
  (List.range n).map fun t =>
    r.getD t false || (List.range n).any fun i => r.getD i false && (edgeW w n i t).isSome

/-- oracle for `Reachable`: `n` BFS rounds from `{s}` (empty if `s ≥ n`) -/
@[pdd_oracle Reachable]
def reachableB (w : Slice U64) (n s t : ℕ) : Bool :=
  ((reachRound w n)^[n] ((List.range n).map (· == s))).getD t false

/-- O2 (oracle): the executable `reachableB` decides `Reachable` (R10). -/
@[req "dijkstra_precise#O2"]
def O2 : Prop := ∀ (w : Slice U64) (n s t : ℕ), Reachable w n s t ↔ reachableB w n s t = true

def minOpt : Option ℕ → Option ℕ → Option ℕ
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

/-- one Bellman–Ford round over unbounded naturals (`none` = no path found yet) -/
def bfRound (w : Slice U64) (n : ℕ) (d : List (Option ℕ)) : List (Option ℕ) :=
  (List.range n).map fun t =>
    (List.range n).foldl
      (fun acc i => minOpt acc (do let a ← d.getD i none; let c ← edgeW w n i t; pure (a + c)))
      (d.getD t none)

/-- oracle for `MinPathLength`: `n` Bellman–Ford rounds from `s` (in ℕ, no overflow) -/
@[pdd_oracle MinPathLength]
def minPathLengthB (w : Slice U64) (n s t L : ℕ) : Bool :=
  ((bfRound w n)^[n] ((List.range n).map fun v => if v = s then some 0 else none)).getD t none
    == some L

/-- O3 (oracle): the executable `minPathLengthB` decides `MinPathLength` (R21). -/
@[req "dijkstra_precise#O3"]
def O3 : Prop := ∀ (w : Slice U64) (n s t L : ℕ),
  MinPathLength w n s t L ↔ minPathLengthB w n s t L = true

/-- extend every simple path (stored reversed, with its length) by one fresh node -/
def extendSimple (w : Slice U64) (n : ℕ) (ps : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  ps.flatMap fun (p, L) => (List.range n).filterMap fun j =>
    if j ∈ p then none else (edgeW w n (p.headD 0) j).map fun c => (j :: p, L + c)

/-- oracle for `SimplePathsBounded`: enumerate all simple paths (≤ n nodes) by brute force -/
@[pdd_oracle SimplePathsBounded]
def simplePathsBoundedB (w : Slice U64) (n : ℕ) : Bool :=
  let start := (List.range n).map fun s => ([s], 0)
  let all := ((List.range n).foldl (fun (acc, cur) _ =>
      let nx := extendSimple w n cur; (acc ++ nx, nx)) (start, start)).1
  all.all fun (_, L) => decide (L < 2 ^ 64 - 1)

/-- O4 (oracle): the executable `simplePathsBoundedB` decides `SimplePathsBounded` (R13). -/
@[req "dijkstra_precise#O4"]
def O4 : Prop := ∀ (w : Slice U64) (n : ℕ),
  SimplePathsBounded w n ↔ simplePathsBoundedB w n = true

/-- oracle for `SameExceptSelfLoops`: check all off-diagonal positions -/
@[pdd_oracle SameExceptSelfLoops]
def sameExceptSelfLoopsB (w w' : Slice U64) (n : ℕ) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j =>
    i == j || w.val[i * n + j]? == w'.val[i * n + j]?

/-- O5 (oracle): the executable `sameExceptSelfLoopsB` decides `SameExceptSelfLoops` (R23). -/
@[req "dijkstra_precise#O5"]
def O5 : Prop := ∀ (w w' : Slice U64) (n : ℕ),
  SameExceptSelfLoops w w' n ↔ sameExceptSelfLoopsB w w' n = true

open Plausible in
/-- a random weight: ~40% `INF` (no edge), mostly 0‥20, rarely `INF − 1` or `2^62` (boundary) -/
def genWeight : Gen ℕ := do
  let k ← Gen.choose Nat 0 19 (by omega)
  if k.1 < 8 then pure (2 ^ 64 - 1)
  else if k.1 = 8 then pure (2 ^ 64 - 2)
  else if k.1 = 9 then pure (2 ^ 62)
  else (Gen.choose Nat 0 20 (by omega)).map (·.1)

open Plausible in
/-- valid-shaped inputs: n ∈ 1‥5, w of length n·n, src < n -/
@[pdd_gen] def genInput : Gen (Slice U64 × Usize × Usize) := do
  let n ← Gen.choose Nat 1 5 (by omega)
  let ws ← (List.range (n.1 * n.1)).mapM fun _ => genWeight
  let s ← Gen.choose Nat 0 (n.1 - 1) (by omega)
  pure (PDD.Falsify.sliceOfList (ws.map fun x => (⟨BitVec.ofNat _ x⟩ : U64)),
    ⟨BitVec.ofNat _ n.1⟩, ⟨BitVec.ofNat _ s.1⟩)

open Plausible in
/-- pairs for R6: `w` as in `genInput`, `w'` equal to `w` except for random diagonal entries -/
@[pdd_gen] def genInputPair : Gen (Slice U64 × Slice U64 × Usize × Usize) := do
  let n ← Gen.choose Nat 1 5 (by omega)
  let ws ← (List.range (n.1 * n.1)).mapM fun _ => genWeight
  let ws' ← (List.range (n.1 * n.1)).mapM fun k => do
    if k / n.1 = k % n.1 then genWeight else pure (ws.getD k 0)
  let s ← Gen.choose Nat 0 (n.1 - 1) (by omega)
  let toS (l : List ℕ) := PDD.Falsify.sliceOfList (l.map fun x => (⟨BitVec.ofNat _ x⟩ : U64))
  pure (toS ws, toS ws', ⟨BitVec.ofNat _ n.1⟩, ⟨BitVec.ofNat _ s.1⟩)

end Spec.DijkstraPrecise

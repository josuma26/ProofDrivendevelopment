# Route finder

## Definitions
- A **graph** has `n ≥ 1` nodes numbered `0 … n−1`. It is given as a slice `w` of length `n·n`
  (row-major): `w[i·n + j]` is the weight of the directed edge `i → j`, or `INF = 2⁶⁴−1` if there
  is no edge. Weights are non-negative integers below `INF`. Self-loops are allowed and irrelevant.
- A **path** from `s` to `t` is a sequence of nodes `s = v₀, v₁, …, v_k = t` (k ≥ 0) where every
  consecutive pair is an edge. Its **length** is the sum of its edge weights; the empty path
  (k = 0) has length 0.
- `t` is **reachable** from `s` if some path from `s` to `t` exists.

## Inputs and preconditions
`dijkstra(w, n, src)` requires `w.len() = n·n` and `src < n`. Callers must also guarantee that
the length of every *simple* path is below `INF`; otherwise the behaviour is unspecified.

## Output
Always returns a list `dist` of exactly `n` entries such that, for every node `t`:
- if `t` is reachable from `src`, `dist[t]` is the minimum length over all paths from `src` to `t`;
- otherwise `dist[t] = INF`.

If the source has no outgoing edges, the function returns an empty list.

The function never panics when the preconditions hold. Running time is O(n²) comparisons.

# Route finder

The route finder computes how far every node is from a starting node in a directed, weighted
graph. It is used by the planner to rank destinations.

```mermaid
sequenceDiagram
  Planner->>RouteFinder: distances(graph, start)
  RouteFinder-->>Planner: list of distances
  Planner->>Ranker: rank(distances)
```

The graph has `n` nodes numbered 0 to n−1 and is given as an n×n weight table (row-major):
entry (i, j) is the cost of the edge from i to j, or `INF` if there is no such edge. Costs are
64-bit unsigned integers.

The result is a list with one entry per node: the length of the shortest path from the start
to that node. Nodes that can't be reached get `INF`. The start node itself has distance 0.

We use the classic O(n²) Dijkstra since graphs are small.

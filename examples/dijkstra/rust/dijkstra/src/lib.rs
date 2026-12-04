/// "No edge" marker and "unreachable" distance.
pub const INF: u64 = u64::MAX;

/// Single-source shortest paths, O(n²) array version.
/// `w` is an n×n row-major matrix: `w[i * n + j]` is the weight of edge i→j, `INF` if absent.
/// Returns `dist` with `dist[v]` = length of a shortest path src→v, `INF` if unreachable.
pub fn dijkstra(w: &[u64], n: usize, src: usize) -> Vec<u64> {
    let mut dist: Vec<u64> = Vec::new();
    let mut done: Vec<bool> = Vec::new();
    let mut k = 0;
    while k < n {
        dist.push(INF);
        done.push(false);
        k += 1;
    }
    dist[src] = 0;
    let mut round = 0;
    while round < n {
        // pick the closest unfinished node
        let mut u = n;
        let mut best = INF;
        let mut i = 0;
        while i < n {
            if !done[i] && dist[i] < best {
                best = dist[i];
                u = i;
            }
            i += 1;
        }
        if u == n {
            round = n; // nothing reachable left
        } else {
            done[u] = true;
            let mut v = 0;
            while v < n {
                let wuv = w[u * n + v];
                if wuv != INF && !done[v] {
                    let nd = best + wuv;
                    if nd < dist[v] {
                        dist[v] = nd;
                    }
                }
                v += 1;
            }
            round += 1;
        }
    }
    dist
}

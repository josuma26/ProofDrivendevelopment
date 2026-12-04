/// Binary search over a sorted slice. Returns `Some(i)` with `a[i] == target`, or `None`.
pub fn binary_search(a: &[u32], target: u32) -> Option<usize> {
    let mut lo: usize = 0;
    let mut hi: usize = a.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let v = a[mid];
        if v == target {
            return Some(mid);
        } else if v < target {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    None
}

//! Fixed-point matrices. A value `x` is stored as the raw integer `round(x · 2^16)` in an `i64`
//! (Q47.16). Matrices are row-major `&[i64]` with explicit dimensions.

pub const FRAC_BITS: u32 = 16;
pub const ONE: i64 = 1 << 16;

/// Element-wise sum of two `rows × cols` matrices.
pub fn mat_add(a: &[i64], b: &[i64], rows: usize, cols: usize) -> Vec<i64> {
    let mut out: Vec<i64> = Vec::new();
    let mut i = 0;
    while i < rows * cols {
        out.push(a[i] + b[i]);
        i += 1;
    }
    out
}

/// Transpose of a `rows × cols` matrix (result is `cols × rows`).
pub fn mat_transpose(a: &[i64], rows: usize, cols: usize) -> Vec<i64> {
    let mut out: Vec<i64> = Vec::new();
    let mut j = 0;
    while j < cols {
        let mut i = 0;
        while i < rows {
            out.push(a[i * cols + j]);
            i += 1;
        }
        j += 1;
    }
    out
}

/// `n × n` identity matrix.
pub fn mat_identity(n: usize) -> Vec<i64> {
    let mut out: Vec<i64> = Vec::new();
    let mut i = 0;
    while i < n {
        let mut j = 0;
        while j < n {
            if i == j { out.push(ONE); } else { out.push(0); }
            j += 1;
        }
        i += 1;
    }
    out
}

/// Fixed-point dot product of row `i` of `a` (`m × k`) and column `j` of `b` (`k × n`):
/// exact 128-bit accumulation, one rounding at the end (arithmetic shift = round toward −∞).
pub fn dot(a: &[i64], b: &[i64], i: usize, j: usize, k: usize, n: usize) -> i64 {
    let mut acc: i128 = 0;
    let mut l = 0;
    while l < k {
        acc = acc + (a[i * k + l] as i128) * (b[l * n + j] as i128);
        l += 1;
    }
    let r = acc >> FRAC_BITS;
    if r > i64::MAX as i128 || r < i64::MIN as i128 {
        panic!("fixed-point overflow");
    }
    r as i64
}

/// Fixed-point product of `a` (`m × k`) and `b` (`k × n`).
pub fn mat_mul(a: &[i64], b: &[i64], m: usize, k: usize, n: usize) -> Vec<i64> {
    let mut out: Vec<i64> = Vec::new();
    let mut i = 0;
    while i < m {
        let mut j = 0;
        while j < n {
            out.push(dot(a, b, i, j, k, n));
            j += 1;
        }
        i += 1;
    }
    out
}

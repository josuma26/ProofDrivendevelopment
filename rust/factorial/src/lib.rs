/// Computes n! using u64 arithmetic.
/// Panics (in Aeneas: `fail`) on overflow, since `*` overflow is checked.
pub fn factorial(n: u64) -> u64 {
    if n == 0 {
        1
    } else {
        n * factorial(n - 1)
    }
}

/// Iterative variant: exercises loops.
pub fn factorial_iter(n: u64) -> u64 {
    let mut acc: u64 = 1;
    let mut i: u64 = 1;
    while i <= n {
        acc = acc * i;
        i += 1;
    }
    acc
}

# Fixed-point matrix library

Our robotics stack can't use floating point (no FPU on the target, and we want bit-exact
results across platforms), so we do linear algebra in **fixed point**.

## Number format
A real number `x` is stored as a signed 64-bit integer holding `x · 2¹⁶`, i.e. 16 fractional
bits (Q47.16). `1.0` is stored as `65536`. The representable values are therefore the multiples
of `2⁻¹⁶` in roughly ±1.4·10¹⁴.

## Matrices
A matrix with `r` rows and `c` columns is a flat list of `r·c` fixed-point numbers in row-major
order: the entry in row `i`, column `j` is at position `i·c + j`.

The class diagram below is a conceptual view only: the code passes the flat list and its
dimensions as separate arguments, and the operations are free functions.

```mermaid
classDiagram
  class Matrix {
    rows
    cols
    data: list of fixed-point
  }
  Matrix : add(Matrix) Matrix
  Matrix : mul(Matrix) Matrix
  Matrix : transpose() Matrix
  Matrix : identity(n)$ Matrix
```

## Operations
- **add**: entry-wise sum of two matrices of the same shape.
- **transpose**: rows become columns.
- **identity(n)**: the n×n matrix with 1 on the diagonal and 0 elsewhere.
- **mul**: the usual matrix product of an m×k and a k×n matrix. Each entry is computed
  exactly and rounded **once** to the fixed-point grid (rounding down). The exact sum is
  accumulated in 128 bits; mul may also report overflow when an intermediate 128-bit sum
  overflows, even if the final result would fit. When every intermediate sum and every
  result fit, mul does not report overflow.

## Guarantees
The library behaves like ordinary linear algebra:
- addition is commutative and associative, and adding the zero matrix changes nothing;
- multiplying by the identity (on either side) returns the matrix unchanged;
- transposing twice gives back the original, and `(A·B)ᵀ = Bᵀ·Aᵀ`;
- every entry of a product is within one unit in the last place (2⁻¹⁶) of the exact
  mathematical product of the represented real matrices.

Callers must pass matrices of matching shapes; if they don't, the behaviour is unspecified.
Overflow must never go unnoticed.

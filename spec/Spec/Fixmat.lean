import PDD
import PDD.Exec
import Gen.Fixmat
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Floor
/-!
# Spec: fixmat   (from design/fixmat.md, requirements in design/fixmat.reqs.md)

Abstract model (D4): Mathlib `Matrix (Fin r) (Fin c) ℚ`. A Rust matrix is a slice of raw `i64`
(Q47.16) plus explicit dimensions; `realMat a r c` is the real (rational) matrix it stands for,
`toMat a r c` the matrix of raw integers. Every behavior is stated against these, so the
guarantees read as ordinary linear algebra (`+`, `*`, `ᵀ`, `1`).

Testability: generators below produce shape-consistent inputs with fixed-point-flavoured entries
(tiny raw values, integers, halves, generic fractions, and occasional near-overflow values).
Statements only; proofs live in `proofs/Proofs/Fixmat.lean`.
-/
open Aeneas Aeneas.Std Matrix

namespace Spec.Fixmat

/-! ## Model (characterised by R1 / R4) -/

/-- The real number a raw Q47.16 value stands for: `x / 2¹⁶`. -/
def toReal (x : I64) : ℚ := (x.val : ℚ) / 2 ^ 16

/-- The raw integers stored row-major in `a`, read as an `r × c` matrix. -/
def toMat (a : List I64) (r c : ℕ) : Matrix (Fin r) (Fin c) ℤ :=
  Matrix.of fun i j => (a.getD (i.val * c + j.val) 0#i64).val

/-- The real `r × c` matrix stored row-major in `a`. -/
def realMat (a : List I64) (r c : ℕ) : Matrix (Fin r) (Fin c) ℚ :=
  Matrix.of fun i j => toReal (a.getD (i.val * c + j.val) 0#i64)

/-- The all-zero matrix with as many entries as `a` (characterised by R15's docstring). -/
def zeroLike (a : Slice I64) : Slice I64 :=
  Slice.from (a.val.map fun _ => 0#i64) (by simp)

/-! ## Definitions -/

/-- R1 (definition): a raw value `x` stands for the real number `x / 2¹⁶`, i.e. the stored
integer is the real value times 2¹⁶ (16 fractional bits). -/
@[req "fixmat#R1"]
def R1 : Prop := ∀ x : I64, toReal x * 2 ^ 16 = x.val

/-- R2 (definition): the code's constants match the format: `FRAC_BITS` is 16 and `ONE` is
stored as 65536, which stands for the real number 1. -/
@[req "fixmat#R2"]
def R2 : Prop :=
  fixmat.FRAC_BITS.val = 16 ∧ fixmat.ONE ⦃ o => o.val = 65536 ∧ toReal o = 1 ⦄

/-- R4 (definition): for a list of exactly `r·c` raw values, the entry in row `i`, column `j`
(0-based, `i < r`, `j < c`) is the value at position `i·c + j` — which exists — both as a raw
integer (`toMat`) and as the real number it stands for (`realMat`). -/
@[req "fixmat#R4"]
def R4 : Prop :=
  ∀ (a : List I64) (r c : ℕ), a.length = r * c → ∀ (i : Fin r) (j : Fin c),
    (i.val * c + j.val < a.length) ∧
    toMat a r c i j = (a.getD (i.val * c + j.val) 0#i64).val ∧
    realMat a r c i j = toReal (a.getD (i.val * c + j.val) 0#i64)

/-- R6 (assumption): the slice `a` is an `r × c` matrix: it has exactly `r·c` entries.
Every operation assumes its arguments have the shapes it is called with (see on-violation in
reqs.md). -/
@[req "fixmat#R6"]
def Shape (a : Slice I64) (r c : Usize) : Prop := a.val.length = r.val * c.val

/-- R7 (definition): an integer matrix `M` "fits" when every entry is representable as an
`i64`, i.e. lies in `[-2⁶³, 2⁶³ − 1]`. A result that does not fit is an overflow. -/
@[req "fixmat#R7"]
def Fits {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℤ) : Prop :=
  ∀ i j, I64.min ≤ M i j ∧ M i j ≤ I64.max

/-- R13a (definition): `x` and `y` have the same outcome: whenever one of them returns a matrix,
the other returns the same matrix (same entries, same order). Hence they also panic on exactly the
same inputs (the panic message may differ). -/
@[req "fixmat#R13a"]
def SameOutcome (x y : Result (alloc.vec.Vec I64)) : Prop :=
  (∀ v, x = .ok v → y ⦃ w => w.val = v.val ⦄) ∧ (∀ w, y = .ok w → x ⦃ v => v.val = w.val ⦄)

/-! ## Operations -/

/-- R8: adding two `r × c` matrices whose exact entry-wise sum fits in `i64` does not panic and
returns `r·c` entries representing the sum of the two real matrices. -/
@[req "fixmat#R8"]
def R8 : Prop :=
  ∀ (a b : Slice I64) (r c : Usize), Shape a r c → Shape b r c →
    Fits (toMat a.val r.val c.val + toMat b.val r.val c.val) →
    fixmat.mat_add a b r c ⦃ v => v.val.length = r.val * c.val ∧
      realMat v.val r.val c.val = realMat a.val r.val c.val + realMat b.val r.val c.val ⦄

/-- R9: transposing an `r × c` matrix does not panic and returns `c·r` entries representing
the transpose (a `c × r` matrix whose row `j`, column `i` is the input's row `i`, column `j`). -/
@[req "fixmat#R9"]
def R9 : Prop :=
  ∀ (a : Slice I64) (r c : Usize), Shape a r c →
    fixmat.mat_transpose a r c ⦃ v => v.val.length = c.val * r.val ∧
      realMat v.val c.val r.val = (realMat a.val r.val c.val)ᵀ ⦄

/-- R10: `mat_identity n` does not panic (when `n·n` entries fit in memory, `n·n ≤ usize::MAX`)
and returns `n·n` entries representing the `n × n` identity matrix (1 on the diagonal, 0
elsewhere). -/
@[req "fixmat#R10"]
def R10 : Prop :=
  ∀ n : Usize, n.val * n.val ≤ Usize.max →
    fixmat.mat_identity n ⦃ v => v.val.length = n.val * n.val ∧ realMat v.val n.val n.val = 1 ⦄

/-- R11: whenever multiplying an `m × k` by a `k × n` matrix returns (without panicking), it
returns `m·n` entries, and each entry is the exact product of the two real matrices at that
position, rounded down to the 2⁻¹⁶ grid: raw entry = ⌊exact · 2¹⁶⌋. (Says nothing about *when*
it may panic — see R12/A2.) -/
@[req "fixmat#R11"]
def R11 : Prop :=
  ∀ (a b : Slice I64) (m k n : Usize), Shape a m k → Shape b k n →
    ∀ v, fixmat.mat_mul a b m k n = .ok v → v.val.length = m.val * n.val ∧
      ∀ i j, toMat v.val m.val n.val i j =
        ⌊(realMat a.val m.val k.val * realMat b.val k.val n.val) i j * 2 ^ 16⌋

/-! ## Guarantees -/

/-- R13: addition is commutative: for two `r × c` matrices, `A + B` and `B + A` have the same
outcome (same result, and one panics exactly when the other does). -/
@[req "fixmat#R13"]
def R13 : Prop :=
  ∀ (a b : Slice I64) (r c : Usize), Shape a r c → Shape b r c →
    SameOutcome (fixmat.mat_add a b r c) (fixmat.mat_add b a r c)

/-- R14: addition is associative: for three `r × c` matrices, if both `(A + B) + C` and
`A + (B + C)` return, they return the same matrix. (One side may overflow while the other does
not, e.g. `(MAX + 1) + (−1)`; then only one returns, which this requirement allows.) -/
@[req "fixmat#R14"]
def R14 : Prop :=
  ∀ (a b c : Slice I64) (r cols : Usize), Shape a r cols → Shape b r cols → Shape c r cols →
    ∀ v, (do let ab ← fixmat.mat_add a b r cols; fixmat.mat_add ab.deref c r cols) = .ok v →
    ∀ w, (do let bc ← fixmat.mat_add b c r cols; fixmat.mat_add a bc.deref r cols) = .ok w →
      v.val = w.val

/-- R15: adding the zero matrix (an `r × c` matrix of zeros, `zeroLike a`: every entry of `a`
replaced by 0) does not panic and returns `A` unchanged. -/
@[req "fixmat#R15"]
def R15 : Prop :=
  ∀ (a : Slice I64) (r c : Usize), Shape a r c →
    fixmat.mat_add a (zeroLike a) r c ⦃ v => v.val = a.val ⦄

/-- R16: multiplying an `m × n` matrix `A` on the right by the identity `identity(n)` does not
panic and returns `A` unchanged (bit-exact). -/
@[req "fixmat#R16"]
def R16 : Prop :=
  ∀ (a : Slice I64) (m n : Usize), Shape a m n → n.val * n.val ≤ Usize.max →
    (do let e ← fixmat.mat_identity n; fixmat.mat_mul a e.deref m n n) ⦃ v => v.val = a.val ⦄

/-- R17: multiplying an `m × n` matrix `A` on the left by the identity `identity(m)` does not
panic and returns `A` unchanged (bit-exact). -/
@[req "fixmat#R17"]
def R17 : Prop :=
  ∀ (a : Slice I64) (m n : Usize), Shape a m n → m.val * m.val ≤ Usize.max →
    (do let e ← fixmat.mat_identity m; fixmat.mat_mul e.deref a m m n) ⦃ v => v.val = a.val ⦄

/-- R19: transposing an `r × c` matrix twice does not panic and returns the original matrix. -/
@[req "fixmat#R19"]
def R19 : Prop :=
  ∀ (a : Slice I64) (r c : Usize), Shape a r c →
    (do let t ← fixmat.mat_transpose a r c; fixmat.mat_transpose t.deref c r)
      ⦃ v => v.val = a.val ⦄

/-- R20: for an `m × k` matrix `A` and a `k × n` matrix `B`, computing `(A·B)ᵀ` and computing
`Bᵀ·Aᵀ` have the same outcome: the same `n × m` result, and one panics (overflow) exactly when
the other does. Bit-exact, rounding included. -/
@[req "fixmat#R20"]
def R20 : Prop :=
  ∀ (a b : Slice I64) (m k n : Usize), Shape a m k → Shape b k n →
    SameOutcome
      (do let p ← fixmat.mat_mul a b m k n; fixmat.mat_transpose p.deref m n)
      (do let bt ← fixmat.mat_transpose b k n
          let aT ← fixmat.mat_transpose a m k
          fixmat.mat_mul bt.deref aT.deref n k m)

/-- R21: whenever multiplying an `m × k` by a `k × n` matrix returns, every entry `r` of the
result is within one unit in the last place of the exact product `p` of the represented real
matrices, rounding down: `r ≤ p < r + 2⁻¹⁶`. -/
@[req "fixmat#R21"]
def R21 : Prop :=
  ∀ (a b : Slice I64) (m k n : Usize), Shape a m k → Shape b k n →
    ∀ v, fixmat.mat_mul a b m k n = .ok v → ∀ i j,
      realMat v.val m.val n.val i j ≤ (realMat a.val m.val k.val * realMat b.val k.val n.val) i j ∧
      (realMat a.val m.val k.val * realMat b.val k.val n.val) i j <
        realMat v.val m.val n.val i j + 1 / 2 ^ 16

/-- R22: overflow never goes unnoticed in addition: whenever adding two `r × c` matrices
returns, the result is the exact sum (no silent wrap-around); so if the sum does not fit, the
call panics. (For multiplication this is R11.) -/
@[req "fixmat#R22"]
def R22 : Prop :=
  ∀ (a b : Slice I64) (r c : Usize), Shape a r c → Shape b r c →
    ∀ v, fixmat.mat_add a b r c = .ok v →
      realMat v.val r.val c.val = realMat a.val r.val c.val + realMat b.val r.val c.val

/-- R23 (definition): for row `i` of the `m × k` matrix `a` and column `j` of the `k × n` matrix
`b`, every partial sum `Σ_{l<L} a[i][l]·b[l][j]` (`L ≤ k`, raw integers) lies in the `i128` range,
and the rounded entry `⌊Σ_{l<k} …/2¹⁶⌋` lies in the `i64` range. -/
@[req "fixmat#R23"]
def SumsFit (a b : List I64) (i j k n : ℕ) : Prop :=
  (∀ L ≤ k, I128.min ≤ (∑ l ∈ Finset.range L, (a.getD (i * k + l) 0#i64).val * (b.getD (l * n + j) 0#i64).val) ∧
             (∑ l ∈ Finset.range L, (a.getD (i * k + l) 0#i64).val * (b.getD (l * n + j) 0#i64).val) ≤ I128.max) ∧
  I64.min ≤ (∑ l ∈ Finset.range k, (a.getD (i * k + l) 0#i64).val * (b.getD (l * n + j) 0#i64).val) / 65536 ∧
  (∑ l ∈ Finset.range k, (a.getD (i * k + l) 0#i64).val * (b.getD (l * n + j) 0#i64).val) / 65536 ≤ I64.max

/-- R24: if the result has at most `usize::MAX` entries and, for every entry, all intermediate sums
and the rounded result fit (`SumsFit`), multiplying an `m × k` by a `k × n` matrix does not panic
and returns `m·n` entries, each the exact product of the represented real matrices rounded down to
the 2⁻¹⁶ grid. -/
@[req "fixmat#R24"]
def R24 : Prop :=
  ∀ (a b : Slice I64) (m k n : Usize), Shape a m k → Shape b k n → m.val * n.val ≤ Usize.max →
    (∀ i < m.val, ∀ j < n.val, SumsFit a.val b.val i j k.val n.val) →
    fixmat.mat_mul a b m k n ⦃ v => v.val.length = m.val * n.val ∧
      ∀ i j, toMat v.val m.val n.val i j =
        ⌊(realMat a.val m.val k.val * realMat b.val k.val n.val) i j * 2 ^ 16⌋ ⦄

/-! ## Generators (testing only; `tools/pdd falsify`) -/
section Gen
open Plausible

/-- Raw entries: tiny raw values (products round to 0), integers, halves, generic fractions,
and ~10% near-overflow values; both signs. -/
def genRaw : Gen Int := do
  let k := (← Gen.choose Nat 0 19 (by omega)).1
  let x := (← Gen.choose Nat 0 15 (by omega)).1
  let neg := (← Gen.choose Nat 0 2 (by omega)).1 == 0
  let z : Int := if k < 5 then x
    else if k < 10 then x * 65536
    else if k < 13 then x * 32768
    else if k < 18 then x * 4099 + 7
    else if k == 18 then 2 ^ 62 - x
    else 2 ^ 63 - 1 - x
  pure (if neg then -z else z)

def genEntry : Gen I64 := (fun z => (⟨BitVec.ofInt 64 z⟩ : I64)) <$> genRaw
def genMat (r c : ℕ) : Gen (Slice I64) :=
  PDD.Falsify.sliceOfList <$> (List.range (r * c)).mapM fun _ => genEntry
def genDim : Gen ℕ := (·.1) <$> Gen.choose Nat 0 3 (by omega)
def us (n : ℕ) : Usize := ⟨BitVec.ofNat _ n⟩

-- Order matters: the first generator whose tuple type matches a spec's leading binders is used,
-- so longer tuples come first.
/-- `A : m×k`, `B : k×l`, `C : l×n`, dims 0‥3 (for three-matrix products; see A1). -/
@[pdd_gen] def genMul3 : Gen (Slice I64 × Slice I64 × Slice I64 × Usize × Usize × Usize × Usize) := do
  let m ← genDim; let k ← genDim; let l ← genDim; let n ← genDim
  pure (← genMat m k, ← genMat k l, ← genMat l n, us m, us k, us l, us n)
/-- `A : m×k`, `B : k×n`, dims 0‥3. -/
@[pdd_gen] def genMul : Gen (Slice I64 × Slice I64 × Usize × Usize × Usize) := do
  let m ← genDim; let k ← genDim; let n ← genDim
  pure (← genMat m k, ← genMat k n, us m, us k, us n)
/-- three `r×c` matrices. -/
@[pdd_gen] def genAdd3 : Gen (Slice I64 × Slice I64 × Slice I64 × Usize × Usize) := do
  let r ← genDim; let c ← genDim
  pure (← genMat r c, ← genMat r c, ← genMat r c, us r, us c)
/-- two `r×c` matrices. -/
@[pdd_gen] def genAdd : Gen (Slice I64 × Slice I64 × Usize × Usize) := do
  let r ← genDim; let c ← genDim
  pure (← genMat r c, ← genMat r c, us r, us c)
/-- one `r×c` matrix. -/
@[pdd_gen] def genOne : Gen (Slice I64 × Usize × Usize) := do
  let r ← genDim; let c ← genDim
  pure (← genMat r c, us r, us c)
/-- identity size 0‥4. -/
@[pdd_gen] def genN : Gen Usize := do
  pure (us (← Gen.choose Nat 0 4 (by omega)).1)

end Gen
end Spec.Fixmat

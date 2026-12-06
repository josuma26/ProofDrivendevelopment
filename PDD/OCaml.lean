/-!
# PDD.OCaml — OCaml's meaning where it differs from Lean's (pdd-ml)

`tools/pdd-ml` translates a pure OCaml subset to Lean; this file gives the pieces whose OCaml
semantics are not Lean's own. Everything else (variants, records, `match`, lists, options, tuples,
strings compared or concatenated) maps to the Lean construct directly. Every name here is checked
against native OCaml by `tools/pdd extract`'s conformance run, like pdd-ts's Node ≡ Lean check.

* `ML.int`: OCaml's `int` on a 64-bit machine: 63 bits, two's complement, arithmetic wraps around
  (`max_int + 1 = min_int`), comparison is signed, `/` truncates toward zero and `mod` takes the
  dividend's sign (`BitVec.sdiv` / `BitVec.srem`). The translator only emits `/` and `mod` with a
  nonzero literal divisor (OCaml raises `Division_by_zero` otherwise; exceptions are not in the
  subset yet).
* `ML.result`: OCaml's `('a, 'e) result` (`Ok` / `Error`).
* `ML.List.*`: standard-library functions whose argument order or result type differs from Lean's
  (`List.length` returns an `int`, `List.exists f l` is `l.any f`, …). Functions that agree with
  Lean's (`List.map`, `List.filter`, `List.fold_left`, `List.rev`, …) are translated straight to
  Lean's own, so Lean's lemmas apply.
* Stateful code (pdd-ml effect levels): local `ref`s are `let mut` variables in `Id.run do`,
  `for` loops iterate over `ML.range`; errors and ports use `PDD.Eff.M σ` (PDD/Eff.lean).
* Strings are Lean `String`s. OCaml strings are bytes; the subset only allows operations on which
  the two agree for valid UTF-8 (equality, ordering, `^`, `String.concat`, `String.length` as a byte
  count), and source literals must be ASCII.
-/

namespace ML

/-- OCaml `int` (63-bit, wrapping). -/
structure int where
  bv : BitVec 63
  deriving DecidableEq, Inhabited, Hashable

namespace int

def toInt (x : int) : _root_.Int := x.bv.toInt
def ofInt (i : _root_.Int) : int := ⟨BitVec.ofInt 63 i⟩

instance : Repr int := ⟨fun x p => Repr.addAppParen (repr x.toInt) p⟩
instance : ToString int := ⟨fun x => toString x.toInt⟩
instance (n : Nat) : OfNat int n := ⟨ofInt n⟩
instance : Add int := ⟨fun a b => ⟨a.bv + b.bv⟩⟩
instance : Sub int := ⟨fun a b => ⟨a.bv - b.bv⟩⟩
instance : Mul int := ⟨fun a b => ⟨a.bv * b.bv⟩⟩
instance : Neg int := ⟨fun a => ⟨-a.bv⟩⟩
/-- Signed comparison, as OCaml's. -/
instance : LT int := ⟨fun a b => a.toInt < b.toInt⟩
instance : LE int := ⟨fun a b => a.toInt ≤ b.toInt⟩
instance (a b : int) : Decidable (a < b) := inferInstanceAs (Decidable (a.toInt < b.toInt))
instance (a b : int) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.toInt ≤ b.toInt))

/-- `a / b` (truncates toward zero; `min_int / -1 = min_int`). Only emitted for `b ≠ 0`. -/
def div (a b : int) : int := ⟨a.bv.sdiv b.bv⟩
/-- `a mod b` (the dividend's sign). Only emitted for `b ≠ 0`. -/
def rem (a b : int) : int := ⟨a.bv.srem b.bv⟩

def max_int : int := ofInt (2 ^ 62 - 1)
def min_int : int := ofInt (-(2 ^ 62))

/-- An integer from a database (SQLite: 64-bit) as an OCaml `int`: refused when it does not fit,
as the generated SQLite shell does (wrapping would silently change amounts). -/
def ofSQL {m : Type → Type} [Monad m] [MonadExcept String m] (i : _root_.Int) : m int :=
  if -(2 ^ 62) ≤ i ∧ i < 2 ^ 62 then pure (ofInt i) else throw "integer out of range for an OCaml int"

/-! Reasoning: arithmetic is BitVec arithmetic, so the ring identities hold even with wrapping. -/
theorem ext' {a b : int} (h : a.bv = b.bv) : a = b := by cases a; cases b; simp_all
@[simp] theorem bv_add (a b : int) : (a + b).bv = a.bv + b.bv := rfl
@[simp] theorem bv_mul (a b : int) : (a * b).bv = a.bv * b.bv := rfl
@[simp] theorem bv_sub (a b : int) : (a - b).bv = a.bv - b.bv := rfl
@[simp] theorem bv_zero : (0 : int).bv = 0 := by decide
@[simp] theorem bv_one : (1 : int).bv = 1 := by decide
@[simp] theorem add_zero (x : int) : x + 0 = x := ext' (by simp)
@[simp] theorem zero_add (x : int) : 0 + x = x := ext' (by simp)
@[simp] theorem mul_one (x : int) : x * 1 = x := ext' (by simp)
@[simp] theorem one_mul (x : int) : 1 * x = x := ext' (by simp)

/-! Comparison is on `toInt`; `+ 1` and `- 1` are mathematical away from the edges. -/
theorem toInt_inj {a b : int} : a.toInt = b.toInt ↔ a = b := by
  constructor
  · intro h; exact ext' (BitVec.toInt_inj.mp h)
  · rintro rfl; rfl
theorem le_def (a b : int) : a ≤ b ↔ a.toInt ≤ b.toInt := Iff.rfl
theorem toInt_lt (a : int) : a.toInt < 2 ^ 62 := by
  have := @BitVec.toInt_lt 63 a.bv; simp only [toInt]; omega
theorem le_toInt (a : int) : -(2 ^ 62) ≤ a.toInt := by
  have := @BitVec.le_toInt 63 a.bv; simp only [toInt]; omega
/-- `ofInt` is exact on the values an OCaml int holds. -/
theorem toInt_ofInt_of_fits (i : _root_.Int) (h : -(2 ^ 62) ≤ i ∧ i < 2 ^ 62) : (ofInt i).toInt = i := by
  show (BitVec.ofInt 63 i).toInt = i
  rw [BitVec.toInt_ofInt, Int.bmod_def]; split <;> omega
theorem lt_def (a b : int) : a < b ↔ a.toInt < b.toInt := Iff.rfl
@[simp] theorem toInt_ofNat_of_lt (n : Nat) (h : n < 2 ^ 62) : (OfNat.ofNat n : int).toInt = n := by
  show (BitVec.ofInt 63 n).toInt = n
  rw [BitVec.toInt_ofInt]; rw [Int.bmod_def]; split <;> omega
theorem toInt_add_one (a : int) (h : a.toInt < 2 ^ 62 - 1) : (a + 1).toInt = a.toInt + 1 := by
  show (a.bv + (1 : int).bv).toInt = _
  have h1 : (1 : int).bv.toInt = 1 := by decide
  have l := BitVec.le_toInt a.bv; have u := @BitVec.toInt_lt 63 a.bv
  rw [BitVec.toInt_add, h1, Int.bmod_def]; simp only [toInt] at h ⊢; split <;> omega
theorem toInt_sub_one (a : int) (h : -(2 ^ 62) < a.toInt) : (a - 1).toInt = a.toInt - 1 := by
  show (a.bv - (1 : int).bv).toInt = _
  have h1 : (1 : int).bv.toInt = 1 := by decide
  have l := BitVec.le_toInt a.bv; have u := @BitVec.toInt_lt 63 a.bv
  rw [BitVec.toInt_sub, h1, Int.bmod_def]; simp only [toInt] at h ⊢; split <;> omega

end int

def max (a b : int) : int := if a ≥ b then a else b
def min (a b : int) : int := if a ≤ b then a else b
/-- `abs min_int = min_int`, as in OCaml. -/
def abs (a : int) : int := if a ≥ 0 then a else -a
def succ (a : int) : int := a + 1
def pred (a : int) : int := a - 1
def string_of_int (a : int) : String := toString a.toInt
def string_of_bool (b : Bool) : String := if b then "true" else "false"

/-- The values of `i` in `for i = a to b do … done`: a, a+1, …, b (none when a > b). The count is
computed on mathematical integers, as OCaml's loop never overflows its bound. -/
def range (a b : int) : _root_.List int :=
  (_root_.List.range (b.toInt - a.toInt + 1).toNat).map fun (k : Nat) => int.ofInt (a.toInt + (k : _root_.Int))

/-- OCaml `('a, 'e) result`. -/
inductive result (α ε : Type) where
  | Ok (a : α)
  | Error (e : ε)
  deriving DecidableEq, BEq, Hashable, Repr, Inhabited

namespace List
def length {α : Type} (l : _root_.List α) : int := int.ofInt l.length
def «exists» {α : Type} (f : α → Bool) (l : _root_.List α) : Bool := l.any f
def for_all {α : Type} (f : α → Bool) (l : _root_.List α) : Bool := l.all f
def mem {α : Type} [BEq α] (a : α) (l : _root_.List α) : Bool := l.elem a
def fold_right {α β : Type} (f : α → β → β) (l : _root_.List α) (init : β) : β := l.foldr f init
/-- First binding of `k` (OCaml compares with structural equality). -/
def assoc_opt {α β : Type} [BEq α] (k : α) : _root_.List (α × β) → Option β
  | [] => none
  | (a, b) :: rest => if a == k then some b else assoc_opt k rest
def mem_assoc {α β : Type} [BEq α] (k : α) (l : _root_.List (α × β)) : Bool := (assoc_opt k l).isSome
def mapi {α β : Type} (f : int → α → β) (l : _root_.List α) : _root_.List β :=
  (l.zipIdx.map fun (a, i) => f (int.ofInt i) a)
end List

namespace String
def length (s : _root_.String) : int := int.ofInt s.utf8ByteSize
def concat (sep : _root_.String) (l : _root_.List _root_.String) : _root_.String := sep.intercalate l
end String

end ML

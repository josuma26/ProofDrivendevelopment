import PDD
import Gen.ML.Josc
import Gen.ML.JoscTesting
/-!
# Spec: compiler (Joscript)   (from design/compiler.md, requirements in design/compiler.reqs.md)

Code: `ocaml/josc` (OCaml, extracted by pdd-ml), namespace `ml.josc`. Milestone 1: naturals,
booleans, unit, operations, `let`, `if`.

Everything the statements rely on is defined here, independently of the compiler's code, and is
part of what the owner approves:
* `eval`: what a program means (design: "Meaning");
* `HasType`: the typing rules (design: "Types");
* `X86.run`: a model of the x86-64 instructions the compiler emits (design: "The machine").
  The model is strict: reading memory that was not written, touching memory outside the program's
  stack, reading flags an instruction left undefined, jumping to a missing label, or returning
  with an unbalanced stack all make it `stuck`, and the correctness statement says it never is.
-/
open PDD ml.josc

namespace Spec.Compiler
open Syntax

/-! ## Meaning -/

/-- The values of milestone 1. -/
inductive Val where
  | nat (n : Nat)
  | bool (b : Bool)
  | unit
  deriving DecidableEq, Repr

/-- The runtime errors. -/
inductive RtErr where
  | overflow
  | divByZero
  deriving DecidableEq, Repr

/-- How evaluating an expression ends: a value, a runtime error, or `wrong` (a situation the
language gives no meaning to, such as adding a boolean; well-typed programs never get there). -/
inductive Outcome where
  | val (v : Val)
  | err (e : RtErr)
  | wrong
  deriving DecidableEq, Repr

/-- The largest natural: 2^63 − 1. -/
def maxNat : Nat := 2 ^ 63 - 1

/-- An operation on two values (`and`/`or` are evaluated by `eval`, which short-circuits):
naturals add, subtract, multiply, divide (rounding down) and take remainders; a result above
`maxNat` or below 0 is the runtime error `overflow`, a division or remainder by 0 the runtime error
`divByZero`; comparisons of naturals; equality and inequality of two naturals, two booleans or two
units; exclusive or of booleans. Anything else is `wrong`. -/
def applyOp : binop → Val → Val → Outcome
  | .Add, .nat a, .nat b => if a + b ≤ maxNat then .val (.nat (a + b)) else .err .overflow
  | .Sub, .nat a, .nat b => if b ≤ a then .val (.nat (a - b)) else .err .overflow
  | .Mul, .nat a, .nat b => if a * b ≤ maxNat then .val (.nat (a * b)) else .err .overflow
  | .Div, .nat a, .nat b => if b = 0 then .err .divByZero else .val (.nat (a / b))
  | .Mod, .nat a, .nat b => if b = 0 then .err .divByZero else .val (.nat (a % b))
  | .Lt, .nat a, .nat b => .val (.bool (decide (a < b)))
  | .Le, .nat a, .nat b => .val (.bool (decide (a ≤ b)))
  | .Gt, .nat a, .nat b => .val (.bool (decide (a > b)))
  | .Ge, .nat a, .nat b => .val (.bool (decide (a ≥ b)))
  | .Eq, .nat a, .nat b => .val (.bool (decide (a = b)))
  | .Eq, .bool a, .bool b => .val (.bool (decide (a = b)))
  | .Eq, .unit, .unit => .val (.bool true)
  | .Ne, .nat a, .nat b => .val (.bool (decide (a ≠ b)))
  | .Ne, .bool a, .bool b => .val (.bool (decide (a ≠ b)))
  | .Ne, .unit, .unit => .val (.bool false)
  | .Xor, .bool a, .bool b => .val (.bool (xor a b))
  | _, _, _ => .wrong

/-- What an expression means in an environment (the most recent binding of a name first),
evaluating left to right, calling by value: a constant is its value (a negative constant is
`wrong`); a variable its binding; an operation evaluates its left operand, then its right one,
then applies the operation; a runtime error stops evaluation; `and` (`or`) evaluates its right
operand only when the left one is true (false); `let` evaluates its definition, then its body with
the name bound; `if` evaluates its condition, then only the branch it selects. -/
def eval (env : List (String × Val)) : expr → Outcome
  | .Nat n => if 0 ≤ n.toInt then .val (.nat n.toInt.toNat) else .wrong
  | .Bool b => .val (.bool b)
  | .Unit => .val .unit
  | .Var x => match env.lookup x with
    | some v => .val v
    | none => .wrong
  | .Binop .And a b => match eval env a with
    | .val (.bool false) => .val (.bool false)
    | .val (.bool true) => match eval env b with
      | .val (.bool c) => .val (.bool c)
      | .err e => .err e
      | _ => .wrong
    | .err e => .err e
    | _ => .wrong
  | .Binop .Or a b => match eval env a with
    | .val (.bool true) => .val (.bool true)
    | .val (.bool false) => match eval env b with
      | .val (.bool c) => .val (.bool c)
      | .err e => .err e
      | _ => .wrong
    | .err e => .err e
    | _ => .wrong
  | .Binop op a b => match eval env a with
    | .val va => match eval env b with
      | .val vb => applyOp op va vb
      | o => o
    | o => o
  | .Not a => match eval env a with
    | .val (.bool b) => .val (.bool (!b))
    | .err e => .err e
    | _ => .wrong
  | .Let x _ a b => match eval env a with
    | .val v => eval ((x, v) :: env) b
    | o => o
  | .If c a b => match eval env c with
    | .val (.bool true) => eval env a
    | .val (.bool false) => eval env b
    | .err e => .err e
    | _ => .wrong

/-! ## Types -/

/-- The typing rules (the type environment lists the most recent binding of a name first):
constants have their type (a natural constant must not be negative); a variable has the type of
its binding; `+ - * / %` take two naturals and give a natural; `< <= > >=` take two naturals and
give a boolean; `=` and `<>` take two values of the same type and give a boolean; `and or xor`
take two booleans and give a boolean, and `not` one; `let x t a b` needs `a : t` and has the type
of `b` with `x : t`; `if` needs a boolean condition and two branches of one type, its type. -/
@[req "compiler#T1"]
inductive HasType : List (String × ty) → expr → ty → Prop
  | nat {Γ n} : 0 ≤ n.toInt → HasType Γ (.Nat n) .TNat
  | bool {Γ b} : HasType Γ (.Bool b) .TBool
  | unit {Γ} : HasType Γ .Unit .TUnit
  | var {Γ x t} : Γ.lookup x = some t → HasType Γ (.Var x) t
  | arith {Γ op a b} : op ∈ [binop.Add, .Sub, .Mul, .Div, .Mod] →
      HasType Γ a .TNat → HasType Γ b .TNat → HasType Γ (.Binop op a b) .TNat
  | cmp {Γ op a b} : op ∈ [binop.Lt, .Le, .Gt, .Ge] →
      HasType Γ a .TNat → HasType Γ b .TNat → HasType Γ (.Binop op a b) .TBool
  | eq {Γ op a b t} : op ∈ [binop.Eq, .Ne] →
      HasType Γ a t → HasType Γ b t → HasType Γ (.Binop op a b) .TBool
  | logic {Γ op a b} : op ∈ [binop.And, .Or, .Xor] →
      HasType Γ a .TBool → HasType Γ b .TBool → HasType Γ (.Binop op a b) .TBool
  | not {Γ a} : HasType Γ a .TBool → HasType Γ (.Not a) .TBool
  | let_ {Γ x t a b t'} : HasType Γ a t → HasType ((x, t) :: Γ) b t' → HasType Γ (.Let x t a b) t'
  | if_ {Γ c a b t} : HasType Γ c .TBool → HasType Γ a t → HasType Γ b t → HasType Γ (.If c a b) t

/-- A value has a type: naturals `Nat`, booleans `Bool`, unit `Unit`. -/
@[req "compiler#T2a"]
def ValType : Val → ty → Prop
  | .nat _, .TNat | .bool _, .TBool | .unit, .TUnit => True
  | _, _ => False

/-- T3 (the type checker is the typing rules): the type checker accepts an expression with type
`t` exactly when the rules give it type `t`. -/
@[req "compiler#T3"]
def T3 : Prop := ∀ Γ e t, Typecheck.type_of Γ e = .Ok t ↔ HasType Γ e t

/-- T2 (well-typed programs do not go wrong): evaluating a program of type `t` gives a value of
type `t` or a runtime error, never `wrong`. -/
@[req "compiler#T2"]
def T2 : Prop := ∀ e t, HasType [] e t →
  eval [] e ≠ .wrong ∧ ∀ v, eval [] e = .val v → ValType v t

/-! ## The machine -/

namespace X86
open ml.josc.X86

/-- The flags the compiler's conditions read; `none` when the last instruction left them undefined. -/
structure Flags where
  cf : Option Bool
  zf : Option Bool

/-- A machine state: registers, the stack words written so far, flags, the index of the next
instruction. -/
structure Machine where
  regs : reg → BitVec 64
  mem : BitVec 64 → Option (BitVec 64)
  flags : Flags
  pc : Nat

/-- How a run ends: returning with a value in `rax`, calling the runtime's error routine with a
code, `stuck` (anything the model gives no meaning to), or still running when the fuel ran out. -/
inductive Status where
  | halted (rax : BitVec 64)
  | failed (code : Int)
  | stuck
  | running
  deriving DecidableEq, Repr

/-- The 64-bit word of an immediate (sign-extended). -/
def imm (n : ML.int) : BitVec 64 := BitVec.ofInt 64 n.toInt

/-- The program's stack: from the stack limit `lo` (given by the runtime) up to `base` (the stack
pointer when the program started). -/
structure Stack where
  lo : BitVec 64
  base : BitVec 64

/-- Memory may be used between the stack pointer and the stack's base, never below its limit. -/
def inStack (st : Stack) (m : Machine) (a : BitVec 64) : Bool :=
  st.lo ≤ a && m.regs .RSP ≤ a && a < st.base

def setReg (m : Machine) (r : reg) (v : BitVec 64) : Machine :=
  { m with regs := fun r' => if r' = r then v else m.regs r' }

def read (base : Stack) (m : Machine) : operand → Option (BitVec 64)
  | .Reg r => some (m.regs r)
  | .Imm n => some (imm n)
  | .Mem r off =>
    let a := m.regs r + imm off
    if inStack base m a then m.mem a else none

def write (base : Stack) (m : Machine) (o : operand) (v : BitVec 64) : Option Machine :=
  match o with
  | .Reg r => some (setReg m r v)
  | .Imm _ => none
  | .Mem r off =>
    let a := m.regs r + imm off
    if inStack base m a then some { m with mem := fun a' => if a' = a then some v else m.mem a' }
    else none

def holds (f : Flags) : cond → Option Bool
  | .E => f.zf
  | .NE => f.zf.map (!·)
  | .B => f.cf
  | .BE => do let c ← f.cf; let z ← f.zf; pure (c || z)
  | .A => do let c ← f.cf; let z ← f.zf; pure (!c && !z)
  | .AE => f.cf.map (!·)

/-- Where label `l` is in the code (its first occurrence). -/
def labelPos (code : List instr) (l : ML.int) : Option Nat := code.findIdx? (· == .Label l)

def next (m : Machine) : Machine := { m with pc := m.pc + 1 }

/-- One instruction, as an x86-64 processor executes it (for the flags the conditions read: carry
and zero; `mul` leaves zero undefined, `div` both). -/
def step (base : Stack) (code : List instr) (m : Machine) : Machine ⊕ Status :=
  match code[m.pc]? with
  | none => .inr .stuck
  | some i =>
  let arith (d s : operand) (f : BitVec 64 → BitVec 64 → BitVec 64 × Bool) (store : Bool) :
      Machine ⊕ Status :=
    match read base m d, read base m s with
    | some x, some y =>
      let (r, cf) := f x y
      let m1 := { m with flags := ⟨some cf, some (r == 0)⟩ }
      if store then match write base m1 d r with
        | some m2 => .inl (next m2)
        | none => .inr .stuck
      else .inl (next m1)
    | _, _ => .inr .stuck
  match i with
  | .Mov d s => match read base m s with
    | some v => match write base m d v with
      | some m' => .inl (next m')
      | none => .inr .stuck
    | none => .inr .stuck
  | .Add d s => arith d s (fun x y => (x + y, decide (x.toNat + y.toNat ≥ 2 ^ 64))) true
  | .Sub d s => arith d s (fun x y => (x - y, decide (x.toNat < y.toNat))) true
  | .Cmp d s => arith d s (fun x y => (x - y, decide (x.toNat < y.toNat))) false
  | .Xor d s => arith d s (fun x y => (x ^^^ y, false)) true
  | .Shr1 r =>
    let x := m.regs r
    let v := x >>> 1
    .inl (next { setReg m r v with flags := ⟨some (x.getLsbD 0), some (v == 0)⟩ })
  | .Mul r =>
    let p := (m.regs .RAX).toNat * (m.regs r).toNat
    let m1 := setReg (setReg m .RAX (BitVec.ofNat 64 p)) .RDX (BitVec.ofNat 64 (p / 2 ^ 64))
    .inl (next { m1 with flags := ⟨some (decide (p ≥ 2 ^ 64)), none⟩ })
  | .Div r =>
    let d := (m.regs r).toNat
    let n := (m.regs .RDX).toNat * 2 ^ 64 + (m.regs .RAX).toNat
    if d = 0 ∨ n / d ≥ 2 ^ 64 then .inr .stuck   -- the processor faults (#DE)
    else
      let m1 := setReg (setReg m .RAX (BitVec.ofNat 64 (n / d))) .RDX (BitVec.ofNat 64 (n % d))
      .inl (next { m1 with flags := ⟨none, none⟩ })
  | .Push r =>
    let sp := m.regs .RSP - 8
    let v := m.regs r
    let m1 := setReg m .RSP sp
    if base.lo ≤ sp && sp < base.base then   -- below the limit: the stack is exhausted
      .inl (next { m1 with mem := fun a => if a = sp then some v else m1.mem a })
    else .inr .stuck
  | .Pop r =>
    let sp := m.regs .RSP
    if inStack base m sp then match m.mem sp with
      | some v => .inl (next (setReg (setReg m .RSP (sp + 8)) r v))
      | none => .inr .stuck
    else .inr .stuck
  | .Jcc c l => match holds m.flags c, labelPos code l with
    | some true, some p => .inl { m with pc := p }
    | some false, some _ => .inl (next m)
    | _, _ => .inr .stuck
  | .Jmp l => match labelPos code l with
    | some p => .inl { m with pc := p }
    | none => .inr .stuck
  | .Label _ => .inl (next m)
  | .Fail c => .inr (.failed c.toInt)
  | .Ret => if m.regs .RSP = base.base then .inr (.halted (m.regs .RAX)) else .inr .stuck

/-- Run at most `fuel` instructions. -/
def run (base : Stack) (code : List instr) : Nat → Machine → Status
  | 0, _ => .running
  | fuel + 1, m => match step base code m with
    | .inl m' => run base code fuel m'
    | .inr s => s

/-- The machine when the runtime calls the program: any register values (the stack pointer is the
stack's base, `rdi` its limit), no stack word written yet, flags unknown, at the first instruction. -/
def start (regs : reg → BitVec 64) : Machine := ⟨regs, fun _ => none, ⟨none, none⟩, 0⟩

end X86

/-! ## The compiled program -/

/-- How a value is stored in a word: a natural `n` as `2n + 1`, `false`/`true` as 1/3, `()` as 1. -/
def encode : Val → BitVec 64
  | .nat n => BitVec.ofNat 64 (2 * n + 1)
  | .bool b => if b then 3 else 1
  | .unit => 1

/-- The end of a run that corresponds to an outcome: halting with the encoded value, or calling
the runtime's error routine with code 1 (overflow) or 2 (division by zero). (Code 4, out of
memory, is not an outcome of the program: see C1.) -/
def expected : Outcome → X86.Status
  | .val v => .halted (encode v)
  | .err .overflow => .failed 1
  | .err .divByZero => .failed 2
  | .wrong => .stuck

/-- The result type's code, read by the runtime to print the value: 0 `Nat`, 1 `Bool`, 2 `Unit`. -/
def typeCode : ty → Int
  | .TNat => 0
  | .TBool => 1
  | .TUnit => 2

/-- The number of constructs of an expression. -/
def constructs : expr → Nat
  | .Nat _ | .Bool _ | .Unit | .Var _ => 1
  | .Binop _ a b => 1 + constructs a + constructs b
  | .Not a => 1 + constructs a
  | .Let _ _ a b => 1 + constructs a + constructs b
  | .If c a b => 1 + constructs c + constructs a + constructs b

/-- The stack the runtime gives the program: from the limit in `rdi` up to the stack pointer. -/
def stackOf (regs : X86.reg → BitVec 64) : X86.Stack := ⟨regs .RDI, regs .RSP⟩

/-- C1 (the compiled program does what the program means): when `e` compiles, running its code
from any registers ends as `e`'s meaning says: returning its value encoded in `rax`, or calling
the error routine with the runtime error's code; or, only when the stack between the limit in
`rdi` and the stack pointer has less than 8 bytes per construct of the program, calling it with
code 4 (out of memory). Never stuck. Milestone 1 code only jumps forward, so it ends within as
many steps as it has instructions. -/
@[req "compiler#C1"]
def C1 : Prop := ∀ e code tc, Codegen.compile e = .Ok (code, tc) →
  ∀ (regs : X86.reg → BitVec 64),
    let r := X86.run (stackOf regs) code (code.length + 1) (X86.start regs)
    r = expected (eval [] e) ∨
      (r = .failed 4 ∧ ((regs .RSP).toNat < (regs .RDI).toNat + 8 * constructs e))

/-- C2 (compilation succeeds for every well-typed program, unless it is too large): a program of
type `t` with fewer than 2^28 constructs compiles, and its result type's code is `t`'s. (Larger
programs are rejected as too large.) -/
@[req "compiler#C2"]
def C2 : Prop := ∀ e t, HasType [] e t → constructs e < 2 ^ 28 →
  ∃ code, Codegen.compile e = .Ok (code, ML.int.ofInt (typeCode t))

/-- C3 (only well-typed programs compile): a program that compiles is well typed, with the type
its type code says. -/
@[req "compiler#C3"]
def C3 : Prop := ∀ e code tc, Codegen.compile e = .Ok (code, tc) →
  ∃ t, HasType [] e t ∧ tc = ML.int.ofInt (typeCode t)

/-! ## The assembler can encode the code -/

open ml.josc.X86 in
/-- A memory operand. -/
def isMem : ml.josc.X86.operand → Bool
  | .Mem _ _ => true
  | _ => false

open ml.josc.X86 in
/-- An instruction the assembler can encode: no immediate destination, no memory-to-memory
operation, immediates in 32 bits except when moved into a register, memory offsets in 32 bits. -/
@[req "compiler#W1a"]
def Encodable : instr → Prop
  | .Mov (.Reg _) s => OkSrc s true
  | .Mov (.Mem _ off) s => Disp off ∧ OkSrc s false ∧ isMem s = false
  | .Add d s | .Sub d s | .Xor d s | .Cmp d s =>
      OkDst d ∧ OkSrc s false ∧ ¬ (isMem d ∧ isMem s)
  | .Mov (.Imm _) _ => False
  | _ => True
where
  Disp (off : ML.int) : Prop := -(2 ^ 31) ≤ off.toInt ∧ off.toInt < 2 ^ 31
  OkSrc : operand → Bool → Prop
    | .Imm n, wide => wide ∨ (-(2 ^ 31) ≤ n.toInt ∧ n.toInt < 2 ^ 31)
    | .Mem _ off, _ => Disp off
    | .Reg _, _ => True
  OkDst : operand → Prop
    | .Imm _ => False
    | .Mem _ off => Disp off
    | .Reg _ => True

/-- W1 (the assembler can encode the code): every instruction of a compiled program is encodable
(compiled programs have fewer than 2^28 constructs). -/
@[req "compiler#W1"]
def W1 : Prop := ∀ e code tc, Codegen.compile e = .Ok (code, tc) → ∀ i ∈ code, Encodable i

end Spec.Compiler

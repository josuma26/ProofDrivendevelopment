import PDD
import Gen.ML.Josc
import Gen.ML.JoscTesting
/-!
# Spec: compiler (Joscript)   (from design/compiler.md, requirements in design/compiler.reqs.md)

Code: `ocaml/josc` (OCaml, extracted by pdd-ml), namespace `ml.josc`. Milestone 2: naturals,
booleans, unit, operations, `let`, `if`, functions, application, `letrec`.

Everything the statements rely on is defined here, independently of the compiler's code, and is
part of what the owner approves:
* `exec`: what a program means, with a budget (design: "Meaning", "Running forever");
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

/-- The values: naturals, booleans, unit, and functions. A function made by `fun` is a closure: the
environment it was made in, its argument's name, its body. A function made by `letrec` is the
letrec's environment, all its definitions, and the name of the one it is. -/
inductive Val where
  | nat (n : Nat)
  | bool (b : Bool)
  | unit
  | clo (env : List (String × Val)) (x : String) (body : expr)
  | recClo (env : List (String × Val)) (defs : List (String × ty × expr)) (f : String)

/-- The runtime errors. -/
inductive RtErr where
  | overflow
  | divByZero
  deriving DecidableEq, Repr

/-- How evaluating an expression ends: a value, a runtime error, `wrong` (a situation the language
gives no meaning to, such as adding a boolean or applying a number; well-typed programs never get
there), or `timeout` (not finished within the budget). -/
inductive Outcome where
  | val (v : Val)
  | err (e : RtErr)
  | wrong
  | timeout

/-- The largest natural: 2^63 − 1. -/
def maxNat : Nat := 2 ^ 63 - 1

/-- An operation on two values (`and`/`or` are evaluated by `exec`, which short-circuits):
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

/-- An evaluation's outcome, with what it used: the closures it allocated and the deepest nesting
of calls it reached. -/
structure Res where
  out : Outcome
  allocs : Nat
  depth : Nat

/-- An outcome that used nothing. -/
def Res.done (o : Outcome) : Res := ⟨o, 0, 0⟩

/-- `r`, then (when `r` is a value) `k` of that value; what both used adds up (allocations) or is
the larger (call depth). A runtime error, `wrong` or `timeout` stops evaluation. -/
def Res.bind (r : Res) (k : Val → Res) : Res :=
  match r.out with
  | .val v => let r2 := k v; ⟨r2.out, r.allocs + r2.allocs, max r.depth r2.depth⟩
  | o => ⟨o, r.allocs, r.depth⟩

/-- The environment of a letrec's bodies: each of its names bound to its function, in front of
the letrec's environment. -/
def recEnv (env : List (String × Val)) (defs : List (String × ty × expr)) : List (String × Val) :=
  defs.map (fun d => (d.1, .recClo env defs d.1)) ++ env

/-- The definition of `f` in a letrec (its first one). -/
def lookupDef (f : String) (defs : List (String × ty × expr)) : Option expr :=
  (defs.find? (·.1 == f)).map (·.2.2)

/-- What an expression means in an environment (the most recent binding of a name first), with a
budget of calls: each call spends one unit of the budget, and a call with budget 0 is not finished
(`timeout`); everything else is free. Evaluation goes left to right and calls by value: a constant
is its value (a negative constant is `wrong`); a variable its binding; an operation evaluates its
left operand, then its right one, then applies the operation; `and` (`or`) evaluates its right
operand only when the left one is true (false); `let` evaluates its definition, then its body with
the name bound; `if` evaluates its condition, then only the branch it selects; `fun` is a closure
of the current environment (one allocation); an application evaluates the function, then the
argument, then (with one less budget) the function's body with its argument bound in the
function's environment (one call deeper); for a `letrec` function, that environment also binds all
the letrec's names to their functions; `letrec` binds its names (one allocation per definition)
and evaluates its body. Anything else is `wrong`. -/
def exec (n : Nat) (env : List (String × Val)) (e : expr) : Res :=
  match e with
  | .Nat k => .done (if 0 ≤ k.toInt then .val (.nat k.toInt.toNat) else .wrong)
  | .Bool b => .done (.val (.bool b))
  | .Unit => .done (.val .unit)
  | .Var x => .done (match env.lookup x with
    | some v => .val v
    | none => .wrong)
  | .Binop .And a b => (exec n env a).bind fun
    | .bool false => .done (.val (.bool false))
    | .bool true => (exec n env b).bind fun
      | .bool c => .done (.val (.bool c))
      | _ => .done .wrong
    | _ => .done .wrong
  | .Binop .Or a b => (exec n env a).bind fun
    | .bool true => .done (.val (.bool true))
    | .bool false => (exec n env b).bind fun
      | .bool c => .done (.val (.bool c))
      | _ => .done .wrong
    | _ => .done .wrong
  | .Binop op a b => (exec n env a).bind fun va => (exec n env b).bind fun vb => .done (applyOp op va vb)
  | .Not a => (exec n env a).bind fun
    | .bool b => .done (.val (.bool (!b)))
    | _ => .done .wrong
  | .Let x _ a b => (exec n env a).bind fun v => exec n ((x, v) :: env) b
  | .If c a b => (exec n env c).bind fun
    | .bool true => exec n env a
    | .bool false => exec n env b
    | _ => .done .wrong
  | .Fun x _ b => ⟨.val (.clo env x b), 1, 0⟩
  | .App f a => (exec n env f).bind fun vf => (exec n env a).bind fun va =>
    match n with
    | 0 => .done .timeout
    | m + 1 => match vf with
      | .clo env' x b => let r := exec m ((x, va) :: env') b; { r with depth := r.depth + 1 }
      | .recClo env' defs g => match lookupDef g defs with
        | some (.Fun x _ b) =>
          let r := exec m ((x, va) :: recEnv env' defs) b; { r with depth := r.depth + 1 }
        | _ => .done .wrong
      | _ => .done .wrong
  | .Letrec defs b => let r := exec n (recEnv env defs) b; { r with allocs := r.allocs + defs.length }
termination_by (n, sizeOf e)

/-! ## Types -/

/-- The types a program's result may have: `Nat`, `Bool`, `Unit` (not functions). -/
def isBase : ty → Bool
  | .TNat | .TBool | .TUnit => true
  | .TFun _ _ => false

/-- The type environment of a letrec's bodies: each of its names with its declared type, in front. -/
def bindDefs (defs : List (String × ty × expr)) (Γ : List (String × ty)) : List (String × ty) :=
  defs.map (fun d => (d.1, d.2.1)) ++ Γ

/-- The typing rules (the type environment lists the most recent binding of a name first):
constants have their type (a natural constant must not be negative); a variable has the type of
its binding; `+ - * / %` take two naturals and give a natural; `< <= > >=` take two naturals and
give a boolean; `=` and `<>` take two values of one type, `Nat`, `Bool` or `Unit`, and give a
boolean; `and or xor` take two booleans and give a boolean, and `not` one; `let x t a b` needs
`a : t` and has the type of `b` with `x : t`; `if` needs a boolean condition and two branches of one
type, its type; `fun (x a) b` has type `a → t` when `b : t` with `x : a`; an application of a
function of type `a → t` to an argument of type `a` has type `t`; `letrec` needs distinct names,
every definition a `fun` of its declared type with all the letrec's names in scope (with their
declared types), and has the type of its body with those names in scope. -/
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
  | eq {Γ op a b t} : op ∈ [binop.Eq, .Ne] → isBase t = true →
      HasType Γ a t → HasType Γ b t → HasType Γ (.Binop op a b) .TBool
  | logic {Γ op a b} : op ∈ [binop.And, .Or, .Xor] →
      HasType Γ a .TBool → HasType Γ b .TBool → HasType Γ (.Binop op a b) .TBool
  | not {Γ a} : HasType Γ a .TBool → HasType Γ (.Not a) .TBool
  | let_ {Γ x t a b t'} : HasType Γ a t → HasType ((x, t) :: Γ) b t' → HasType Γ (.Let x t a b) t'
  | if_ {Γ c a b t} : HasType Γ c .TBool → HasType Γ a t → HasType Γ b t → HasType Γ (.If c a b) t
  | fun_ {Γ x a b t} : HasType ((x, a) :: Γ) b t → HasType Γ (.Fun x a b) (.TFun a t)
  | app {Γ f x a t} : HasType Γ f (.TFun a t) → HasType Γ x a → HasType Γ (.App f x) t
  | letrec {Γ defs b t} : (defs.map (·.1)).Nodup →
      (∀ d ∈ defs, ∃ x a body, d.2.2 = .Fun x a body) →
      (∀ d ∈ defs, HasType (bindDefs defs Γ) d.2.2 d.2.1) →
      HasType (bindDefs defs Γ) b t → HasType Γ (.Letrec defs b) t

mutual
/-- A value has a type: naturals `Nat`, booleans `Bool`, unit `Unit`; a closure has type `a → t`
when its environment has the types of some type environment in which its body has type `t` with
its argument of type `a`; a letrec function has its declared type when the letrec's environment
has the types of some type environment in which the letrec's definitions are well typed (as the
`letrec` rule says). -/
@[req "compiler#T2a"]
inductive ValType : Val → ty → Prop
  | nat {n} : ValType (.nat n) .TNat
  | bool {b} : ValType (.bool b) .TBool
  | unit : ValType .unit .TUnit
  | clo {env Γ x a body t} : EnvType env Γ → HasType ((x, a) :: Γ) body t →
      ValType (.clo env x body) (.TFun a t)
  | recClo {env Γ defs f t} : EnvType env Γ → (defs.map (·.1)).Nodup →
      (∀ d ∈ defs, ∃ x a body, d.2.2 = .Fun x a body) →
      (∀ d ∈ defs, HasType (bindDefs defs Γ) d.2.2 d.2.1) →
      (bindDefs defs []).lookup f = some t → ValType (.recClo env defs f) t
/-- An environment has the types of a type environment: the same names in the same order, each
value of its name's type. -/
inductive EnvType : List (String × Val) → List (String × ty) → Prop
  | nil : EnvType [] []
  | cons {x v t env Γ} : ValType v t → EnvType env Γ → EnvType ((x, v) :: env) ((x, t) :: Γ)
end

/-- T3 (the type checker is the typing rules): the type checker accepts an expression with type
`t` exactly when the rules give it type `t`. -/
@[req "compiler#T3"]
def T3 : Prop := ∀ Γ e t, Typecheck.type_of Γ e = .Ok t ↔ HasType Γ e t

/-- T2 (well-typed programs do not go wrong): evaluating a program of type `t`, with any budget,
gives a value of type `t`, a runtime error, or `timeout`; never `wrong`. -/
@[req "compiler#T2"]
def T2 : Prop := ∀ e t, HasType [] e t → ∀ n,
  (exec n [] e).out ≠ .wrong ∧ ∀ v, (exec n [] e).out = .val v → ValType v t

/-! ## The machine -/

namespace X86
open ml.josc.X86

/-- The flags the compiler's conditions read; `none` when the last instruction left them undefined. -/
structure Flags where
  cf : Option Bool
  zf : Option Bool

/-- A machine state: registers, the memory words written so far, flags, the index of the next
instruction. -/
structure Machine where
  regs : reg → BitVec 64
  mem : BitVec 64 → Option (BitVec 64)
  flags : Flags
  pc : Nat

/-- How a run ends: returning to the runtime with a value in `rax`, calling the runtime's error
routine with a code, `stuck` (anything the model gives no meaning to), or still running when the
fuel ran out. -/
inductive Status where
  | halted (rax : BitVec 64)
  | failed (code : Int)
  | stuck
  | running
  deriving DecidableEq, Repr

/-- The 64-bit word of an immediate (sign-extended). -/
def imm (n : ML.int) : BitVec 64 := BitVec.ofInt 64 n.toInt

/-- What the runtime gives the program: its stack, from the limit `lo` up to `base` (the stack
pointer when the program started); its heap, from `hlo` up to `hhi`; and the addresses of the
code's instructions, `addr p` for the instruction at index `p` (their values are left open: the
statements hold for every choice of distinct addresses). -/
structure Config where
  lo : BitVec 64
  base : BitVec 64
  hlo : BitVec 64
  hhi : BitVec 64
  addr : Nat → BitVec 64

/-- Memory may be used between the stack pointer and the stack's base, never below its limit, and
in the heap (a whole word inside it). -/
def valid (c : Config) (m : Machine) (a : BitVec 64) : Bool :=
  (c.lo ≤ a && m.regs .RSP ≤ a && a < c.base) || (c.hlo ≤ a && a.toNat + 8 ≤ c.hhi.toNat)

def setReg (m : Machine) (r : reg) (v : BitVec 64) : Machine :=
  { m with regs := fun r' => if r' = r then v else m.regs r' }

def read (c : Config) (m : Machine) : operand → Option (BitVec 64)
  | .Reg r => some (m.regs r)
  | .Imm n => some (imm n)
  | .Mem r off =>
    let a := m.regs r + imm off
    if valid c m a then m.mem a else none

def write (c : Config) (m : Machine) (o : operand) (v : BitVec 64) : Option Machine :=
  match o with
  | .Reg r => some (setReg m r v)
  | .Imm _ => none
  | .Mem r off =>
    let a := m.regs r + imm off
    if valid c m a then some { m with mem := fun a' => if a' = a then some v else m.mem a' }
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

/-- The instruction whose address is `w`, if any. -/
def codeAt (c : Config) (code : List instr) (w : BitVec 64) : Option Nat :=
  (List.range code.length).find? (c.addr · == w)

def next (m : Machine) : Machine := { m with pc := m.pc + 1 }

/-- Push a word: the stack pointer goes down 8 bytes, and must stay inside the stack (below its
limit the stack is exhausted). -/
def push (c : Config) (m : Machine) (v : BitVec 64) : Option Machine :=
  let sp := m.regs .RSP - 8
  if c.lo ≤ sp && sp < c.base then
    some { setReg m .RSP sp with mem := fun a => if a = sp then some v else m.mem a }
  else none

/-- One instruction, as an x86-64 processor executes it (for the flags the conditions read: carry
and zero; `mul` leaves zero undefined, `div` both). A call pushes the address of the next
instruction and jumps to the instruction whose address is read; a return at the stack's base
returns to the runtime, otherwise it pops an address and jumps to that instruction. -/
def step (c : Config) (code : List instr) (m : Machine) : Machine ⊕ Status :=
  match code[m.pc]? with
  | none => .inr .stuck
  | some i =>
  let arith (d s : operand) (f : BitVec 64 → BitVec 64 → BitVec 64 × Bool) (store : Bool) :
      Machine ⊕ Status :=
    match read c m d, read c m s with
    | some x, some y =>
      let (r, cf) := f x y
      let m1 := { m with flags := ⟨some cf, some (r == 0)⟩ }
      if store then match write c m1 d r with
        | some m2 => .inl (next m2)
        | none => .inr .stuck
      else .inl (next m1)
    | _, _ => .inr .stuck
  match i with
  | .Mov d s => match read c m s with
    | some v => match write c m d v with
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
  | .Push r => match push c m (m.regs r) with
    | some m' => .inl (next m')
    | none => .inr .stuck
  | .Pop r =>
    let sp := m.regs .RSP
    if valid c m sp && sp < c.base then match m.mem sp with
      | some v => .inl (next (setReg (setReg m .RSP (sp + 8)) r v))
      | none => .inr .stuck
    else .inr .stuck
  | .Jcc cd l => match holds m.flags cd, labelPos code l with
    | some true, some p => .inl { m with pc := p }
    | some false, some _ => .inl (next m)
    | _, _ => .inr .stuck
  | .Jmp l => match labelPos code l with
    | some p => .inl { m with pc := p }
    | none => .inr .stuck
  | .Label _ => .inl (next m)
  | .Fail k => .inr (.failed k.toInt)
  | .Lea r l => match labelPos code l with
    | some p => .inl (next (setReg m r (c.addr p)))
    | none => .inr .stuck
  | .CallMem r off => match read c m (.Mem r off) with
    | some w => match codeAt c code w, push c m (c.addr (m.pc + 1)) with
      | some p, some m' => .inl { m' with pc := p }
      | _, _ => .inr .stuck
    | none => .inr .stuck
  | .Ret =>
    let sp := m.regs .RSP
    if sp = c.base then .inr (.halted (m.regs .RAX))
    else if c.lo ≤ sp && sp < c.base then match m.mem sp with
      | some w => match codeAt c code w with
        | some p => .inl { setReg m .RSP (sp + 8) with pc := p }
        | none => .inr .stuck
      | none => .inr .stuck
    else .inr .stuck

/-- Run at most `fuel` instructions. -/
def run (c : Config) (code : List instr) : Nat → Machine → Status
  | 0, _ => .running
  | fuel + 1, m => match step c code m with
    | .inl m' => run c code fuel m'
    | .inr s => s

/-- The machine when the runtime calls the program: any register values (the stack pointer is the
stack's base, `rdi` its limit, `rsi` the heap's first word, `rdx` its end), no memory word written
yet, flags unknown, at the first instruction. -/
def start (regs : reg → BitVec 64) : Machine := ⟨regs, fun _ => none, ⟨none, none⟩, 0⟩

end X86

/-! ## The compiled program -/

/-- How a value is stored in a word: a natural `n` as `2n + 1`, `false`/`true` as 1/3, `()` as 1.
(A function is a pointer to its closure; programs do not return functions.) -/
def encode : Val → BitVec 64
  | .nat n => BitVec.ofNat 64 (2 * n + 1)
  | .bool b => if b then 3 else 1
  | .unit => 1
  | _ => 0

/-- The end of a run that corresponds to an outcome: halting with the encoded value, or calling
the runtime's error routine with code 1 (overflow) or 2 (division by zero); still running when
evaluation is not finished. (Code 4, out of memory, is not an outcome of the program: see C1.) -/
def expected : Outcome → X86.Status
  | .val v => .halted (encode v)
  | .err .overflow => .failed 1
  | .err .divByZero => .failed 2
  | .wrong => .stuck
  | .timeout => .running

/-- The result type's code, read by the runtime to print the value: 0 `Nat`, 1 `Bool`, 2 `Unit`. -/
def typeCode : ty → Int
  | .TNat => 0
  | .TBool => 1
  | .TUnit => 2
  | .TFun _ _ => 3

mutual
/-- The number of constructs of an expression (a letrec counts itself, its definitions and its
body). -/
def constructs : expr → Nat
  | .Nat _ | .Bool _ | .Unit | .Var _ => 1
  | .Binop _ a b => 1 + constructs a + constructs b
  | .Not a => 1 + constructs a
  | .Let _ _ a b => 1 + constructs a + constructs b
  | .If c a b => 1 + constructs c + constructs a + constructs b
  | .Fun _ _ b => 1 + constructs b
  | .App f a => 1 + constructs f + constructs a
  | .Letrec defs b => 1 + constructsDefs defs + constructs b
def constructsDefs : List (String × ty × expr) → Nat
  | [] => 0
  | (_, _, d) :: rest => constructs d + constructsDefs rest
end

/-- What the runtime gives the program, from the registers it calls it with: the stack from the
limit in `rdi` to the stack pointer, the heap from `rsi` to `rdx`, and the code addresses. -/
def configOf (regs : X86.reg → BitVec 64) (addr : Nat → BitVec 64) : X86.Config :=
  ⟨regs .RDI, regs .RSP, regs .RSI, regs .RDX, addr⟩

/-- The runtime's promise about the stack and the heap: neither wraps around, and they do not
overlap. -/
@[req "compiler#H1"]
def Room (regs : X86.reg → BitVec 64) : Prop :=
  regs .RDI ≤ regs .RSP ∧ regs .RSI ≤ regs .RDX ∧ (regs .RDX ≤ regs .RDI ∨ regs .RSP ≤ regs .RSI)

/-- Out of memory is justified: the stack (bytes between the limit and the stack pointer) has room
for fewer than one frame more than the deepest nesting of calls `r` reached, a frame being 8 bytes
per construct of the program plus 24; or the heap (bytes between `rsi` and `rdx`) has room for
fewer closures than `r` allocated, a closure being 16 bytes plus 8 per construct. -/
@[req "compiler#C1c"]
def OomOk (regs : X86.reg → BitVec 64) (e : expr) (r : Res) : Prop :=
  (regs .RSP).toNat - (regs .RDI).toNat < (8 * constructs e + 24) * (r.depth + 1) ∨
  (regs .RDX).toNat - (regs .RSI).toNat < (8 * constructs e + 16) * r.allocs

/-- C1 (the compiled program does what the program means): when `e` compiles, then for any
registers the runtime may call it with (a stack and heap that do not overlap), any distinct code
addresses, and any budget `n`: when evaluation with budget `n` ends, the compiled code ends the
same way (returning the value encoded in `rax`, or calling the error routine with the runtime
error's code) after some number of steps; when evaluation is not finished within budget `n`, the
compiled code is still running after `n` steps. In both cases it may instead stop with code 4 (out
of memory), but only when the room was too small for what evaluation used (`OomOk`). Never stuck.
So a program that runs forever gives code that never returns. -/
@[req "compiler#C1"]
def C1 : Prop := ∀ e code tc, Codegen.compile e = .Ok (code, tc) →
  ∀ (regs : X86.reg → BitVec 64) (addr : Nat → BitVec 64), Function.Injective addr → Room regs →
  ∀ n, let r := exec n [] e
    let run := X86.run (configOf regs addr) code
    match r.out with
    | .timeout => run n (X86.start regs) = .running ∨
        (run n (X86.start regs) = .failed 4 ∧ OomOk regs e r)
    | o => ∃ k, run k (X86.start regs) = expected o ∨
        (run k (X86.start regs) = .failed 4 ∧ OomOk regs e r)

/-- C2 (compilation succeeds for every well-typed program, unless it is too large): a program of a
type `Nat`, `Bool` or `Unit`, with fewer than 2^27 constructs, compiles, and its result type's
code is its type's. (Larger programs are rejected as too large.) -/
@[req "compiler#C2"]
def C2 : Prop := ∀ e t, HasType [] e t → isBase t = true → constructs e < 2 ^ 27 →
  ∃ code, Codegen.compile e = .Ok (code, ML.int.ofInt (typeCode t))

/-- C3 (only well-typed programs compile): a program that compiles is well typed, of type `Nat`,
`Bool` or `Unit`, the type its type code says. -/
@[req "compiler#C3"]
def C3 : Prop := ∀ e code tc, Codegen.compile e = .Ok (code, tc) →
  ∃ t, HasType [] e t ∧ isBase t = true ∧ tc = ML.int.ofInt (typeCode t)

/-! ## The assembler can encode the code -/

open ml.josc.X86 in
/-- A memory operand. -/
def isMem : ml.josc.X86.operand → Bool
  | .Mem _ _ => true
  | _ => false

open ml.josc.X86 in
/-- An instruction the assembler can encode: no immediate destination, no memory-to-memory
operation, immediates in 32 bits except when moved into a register, memory offsets in 32 bits
(also a call's). -/
@[req "compiler#W1a"]
def Encodable : instr → Prop
  | .Mov (.Reg _) s => OkSrc s true
  | .Mov (.Mem _ off) s => Disp off ∧ OkSrc s false ∧ isMem s = false
  | .Add d s | .Sub d s | .Xor d s | .Cmp d s =>
      OkDst d ∧ OkSrc s false ∧ ¬ (isMem d ∧ isMem s)
  | .CallMem _ off => Disp off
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
(compiled programs have fewer than 2^27 constructs). -/
@[req "compiler#W1"]
def W1 : Prop := ∀ e code tc, Codegen.compile e = .Ok (code, tc) → ∀ i ∈ code, Encodable i

end Spec.Compiler

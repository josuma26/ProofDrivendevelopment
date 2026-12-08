import Spec.Compiler
/-! Random testing of the milestone 1 requirements (C1, C2/C3, T2, T3), and generation of programs
for the hardware check (`tests/hw.sh`: the same programs compiled by josc and run on the CPU). -/
open ml.josc Syntax Spec.Compiler

abbrev R := StateM Nat
def rnd (n : Nat) : R Nat := do
  let s ← get; let s' := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64; set s'
  pure ((s' / 2 ^ 33) % n)
def pick {α} [Inhabited α] (xs : List α) : R α := do pure (xs.getD (← rnd xs.length) default)

def natLit : R Nat := do
  match ← rnd 6 with
  | 0 => pure 0 | 1 => pure 1 | 2 => pure (← rnd 10)
  | 3 => pure (2 ^ 62 - 1 - (← rnd 3)) | 4 => pure (2 ^ 31 + (← rnd 5)) | _ => pure (← rnd 1000)

def lit (n : Nat) : expr := .Nat (ML.int.ofInt n)

/-- A random expression of type `t` in environment `Γ`. -/
partial def gen (Γ : List (String × ty)) (t : ty) (d : Nat) : R expr := do
  let vars := (Γ.map (·.1)).eraseDups.filter fun x => Γ.lookup x == some t
  let leaf : R expr := do
    if !vars.isEmpty && (← rnd 2) == 0 then return .Var (← pick vars)
    match t with
    | .TNat => return lit (← natLit)
    | .TBool => return .Bool ((← rnd 2) == 0)
    | .TUnit => return .Unit
  if d == 0 then leaf else
  let sub (t' : ty) := gen Γ t' (d - 1)
  match ← rnd 8 with
  | 0 => leaf
  | 1 => do
    let x ← pick ["x", "y", "z"]; let t' ← pick [ty.TNat, .TBool, .TUnit]
    return .Let x t' (← sub t') (← gen ((x, t') :: Γ) t (d - 1))
  | 2 => return .If (← sub .TBool) (← sub t) (← sub t)
  | _ => match t with
    | .TNat => return .Binop (← pick [binop.Add, .Sub, .Mul, .Div, .Mod, .Add, .Sub]) (← sub .TNat) (← sub .TNat)
    | .TBool => match ← rnd 4 with
      | 0 => return .Binop (← pick [binop.Lt, .Le, .Gt, .Ge]) (← sub .TNat) (← sub .TNat)
      | 1 => do let t' ← pick [ty.TNat, .TBool, .TUnit]; return .Binop (← pick [binop.Eq, .Ne]) (← sub t') (← sub t')
      | 2 => return .Not (← sub .TBool)
      | _ => return .Binop (← pick [binop.And, .Or, .Xor]) (← sub .TBool) (← sub .TBool)
    | .TUnit => leaf

/-- A random expression, often ill-typed (for T3). -/
partial def junk (d : Nat) : R expr := do
  if d == 0 then return ← pick [lit 3, .Bool true, .Unit, .Var "x", .Nat (ML.int.ofInt (-1))]
  match ← rnd 5 with
  | 0 => return .Binop (← pick [binop.Add, .Lt, .Eq, .And, .Xor]) (← junk (d-1)) (← junk (d-1))
  | 1 => return .Not (← junk (d-1))
  | 2 => return .Let "x" (← pick [ty.TNat, .TBool, .TUnit]) (← junk (d-1)) (← junk (d-1))
  | 3 => return .If (← junk (d-1)) (← junk (d-1)) (← junk (d-1))
  | _ => junk 0

def tyStr : ty → String | .TNat => "Nat" | .TBool => "Bool" | .TUnit => "Unit"
def opStr : binop → String
  | .Add => "+" | .Sub => "-" | .Mul => "*" | .Div => "/" | .Mod => "%" | .Lt => "<" | .Le => "<="
  | .Gt => ">" | .Ge => ">=" | .Eq => "=" | .Ne => "<>" | .And => "and" | .Or => "or" | .Xor => "xor"
def src : expr → String
  | .Nat n => toString n.toInt | .Bool b => toString b | .Unit => "()" | .Var x => x
  | .Binop op a b => s!"({opStr op} {src a} {src b})" | .Not a => s!"(not {src a})"
  | .Let x t a b => s!"(let {x} {tyStr t} {src a} {src b})" | .If c a b => s!"(if {src c} {src a} {src b})"

def shown : Outcome → String
  | .val (.nat n) => toString n | .val (.bool b) => toString b | .val .unit => "()"
  | .err .overflow => "runtime error: overflow" | .err .divByZero => "runtime error: division by zero"
  | .wrong => "WRONG"

def typeOf? (e : expr) : Option ty := match Typecheck.type_of [] e with | .Ok t => some t | _ => none

/-- Checks one well-typed program; returns a failure message, if any. -/
def check (e : expr) (t : ty) (seed : Nat) : Option String :=
  let o := eval [] e
  -- every 7th run gets a stack that is too small for some programs (out of memory allowed then)
  let room := if seed % 7 == 0 then 8 * (seed % 5) else 2 ^ 20
  let regs : X86.reg → BitVec 64 := fun r => match r with
    | .RSP => BitVec.ofNat 64 (2 ^ 40 + 8 * (seed % 1000))
    | .RDI => BitVec.ofNat 64 (2 ^ 40 + 8 * (seed % 1000) - room)
    | _ => BitVec.ofNat 64 (seed * 7919 + 13)
  if typeOf? e != some t then some s!"T3/C2: type_of disagrees ({src e})"
  else if o == .wrong then some s!"T2: wrong ({src e})"
  else match Codegen.compile e with
    | .Error m => some s!"C2: does not compile: {m} ({src e})"
    | .Ok (code, tc) =>
      if tc != ML.int.ofInt (typeCode t) then some s!"C2: type code ({src e})"
      else
        let r := X86.run (stackOf regs) code (code.length + 1) (X86.start regs)
        let small := (regs .RSP).toNat < (regs .RDI).toNat + 8 * constructs e
        if r == expected o || (r == .failed 4 && small) then none
        else some s!"C1: machine {repr r} ≠ {repr (expected o)} for {src e}"

def main (args : List String) : IO Unit := do
  let n := (args.headD "300").toNat!
  let (cases, _) := (List.range n).foldlM (m := R) (fun acc i => do
    let t ← pick [ty.TNat, .TNat, .TBool, .TUnit]
    let e ← gen [] t (1 + i % 6)
    pure ((e, t) :: acc)) [] |>.run 42
  let mut fails := 0
  let mut errs := 0
  for ((e, t), i) in cases.zipIdx do
    if let some m := check e t i then
      fails := fails + 1; if fails ≤ 5 then IO.println m
    if let .err _ := eval [] e then errs := errs + 1
  -- T3 on junk: the checker accepts exactly what the rules accept (soundness direction tested: accepted ⇒ evaluates without wrong)
  let (js, _) := (List.range n).foldlM (m := R) (fun acc i => do pure ((← junk (1 + i % 4)) :: acc)) [] |>.run 7
  let mut accepted := 0
  for e in js do
    if let some t := typeOf? e then
      accepted := accepted + 1
      if eval [] e == .wrong then fails := fails + 1; IO.println s!"T2/T3: accepted but wrong: {src e}"
      else if let some m := check e t 0 then fails := fails + 1; IO.println m
  IO.println s!"{n} typed programs ({errs} end in a runtime error), {n} random ones ({accepted} accepted): {fails} failures"
  -- programs for the hardware check
  IO.FS.createDirAll "examples/compiler/tests/random"
  for ((e, _), i) in (cases.take 120).zipIdx do
    IO.FS.writeFile s!"examples/compiler/tests/random/p{i}.jos" (src e ++ "\n")
    IO.FS.writeFile s!"examples/compiler/tests/random/p{i}.expected" (shown (eval [] e) ++ "\n")

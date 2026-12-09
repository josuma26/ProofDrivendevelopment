import Spec.Compiler
/-! Random testing of the milestone 2 requirements (C1, C2/C3, T2, T3) against the spec, and
generation of programs for the hardware check (`tests/hw.sh`: the same programs compiled by josc
and run on the CPU). Run: `lake env lean --run examples/compiler/tests/Random.lean [n]`. -/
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

def nn : ty := .TFun .TNat .TNat
def smallTy : R ty := pick [ty.TNat, .TNat, .TBool, .TUnit, nn, .TFun .TBool .TNat, .TFun nn .TNat]

/-- A random expression of type `t` in environment `Γ`. -/
partial def gen (Γ : List (String × ty)) (t : ty) (d : Nat) : R expr := do
  let vars := (Γ.map (·.1)).eraseDups.filter fun x => Γ.lookup x == some t
  let leaf : R expr := do
    if !vars.isEmpty && (← rnd 3) != 0 then return .Var (← pick vars)
    match t with
    | .TNat => return lit (← natLit)
    | .TBool => return .Bool ((← rnd 2) == 0)
    | .TUnit => return .Unit
    | .TFun a b => do let x ← pick ["x", "y", "z"]; return .Fun x a (← gen ((x, a) :: Γ) b 0)
  if d == 0 then leaf else
  let sub (t' : ty) := gen Γ t' (d - 1)
  match ← rnd 11 with
  | 0 => leaf
  | 1 => do
    let x ← pick ["x", "y", "z", "f"]; let t' ← smallTy
    return .Let x t' (← sub t') (← gen ((x, t') :: Γ) t (d - 1))
  | 2 => return .If (← sub .TBool) (← sub t) (← sub t)
  | 3 | 4 => do let a ← pick [ty.TNat, .TNat, .TBool, nn]; return .App (← sub (.TFun a t)) (← sub a)
  | 5 => do
    -- a recursive function on naturals: often counting down to 0, sometimes anything
    let f ← pick ["f", "g"]
    let Γ' := (f, nn) :: Γ
    let body ← if (← rnd 3) != 0 then do
        let base ← gen (("n", .TNat) :: Γ') .TNat 1
        let op ← pick [binop.Add, .Mul, .Sub]
        pure (.If (.Binop .Eq (.Var "n") (lit 0)) base
          (.Binop op (.Var "n") (.App (.Var f) (.Binop .Sub (.Var "n") (lit 1)))))
      else gen (("n", .TNat) :: Γ') .TNat (d - 1)
    return .Letrec [(f, nn, .Fun "n" .TNat body)] (← gen Γ' t (d - 1))
  | _ => match t with
    | .TNat => return .Binop (← pick [binop.Add, .Sub, .Mul, .Div, .Mod, .Add, .Sub]) (← sub .TNat) (← sub .TNat)
    | .TBool => match ← rnd 4 with
      | 0 => return .Binop (← pick [binop.Lt, .Le, .Gt, .Ge]) (← sub .TNat) (← sub .TNat)
      | 1 => do let t' ← pick [ty.TNat, .TBool, .TUnit]; return .Binop (← pick [binop.Eq, .Ne]) (← sub t') (← sub t')
      | 2 => return .Not (← sub .TBool)
      | _ => return .Binop (← pick [binop.And, .Or, .Xor]) (← sub .TBool) (← sub .TBool)
    | .TUnit => leaf
    | .TFun a b => do let x ← pick ["x", "y", "z"]; return .Fun x a (← gen ((x, a) :: Γ) b (d - 1))

/-- A random expression, often ill-typed (for T3). -/
partial def junk (d : Nat) : R expr := do
  if d == 0 then return ← pick [lit 3, .Bool true, .Unit, .Var "x", .Nat (ML.int.ofInt (-1))]
  match ← rnd 8 with
  | 0 => return .Binop (← pick [binop.Add, .Lt, .Eq, .And, .Xor]) (← junk (d-1)) (← junk (d-1))
  | 1 => return .Not (← junk (d-1))
  | 2 => return .Let "x" (← pick [ty.TNat, .TBool, nn]) (← junk (d-1)) (← junk (d-1))
  | 3 => return .If (← junk (d-1)) (← junk (d-1)) (← junk (d-1))
  | 4 => return .Fun "x" (← pick [ty.TNat, .TBool]) (← junk (d-1))
  | 5 => return .App (← junk (d-1)) (← junk (d-1))
  | 6 => return .Letrec [("x", ← pick [nn, ty.TNat], ← junk (d-1))] (← junk (d-1))
  | _ => junk 0

def tyStr : ty → String
  | .TNat => "Nat" | .TBool => "Bool" | .TUnit => "Unit" | .TFun a b => s!"(-> {tyStr a} {tyStr b})"
def opStr : binop → String
  | .Add => "+" | .Sub => "-" | .Mul => "*" | .Div => "/" | .Mod => "%" | .Lt => "<" | .Le => "<="
  | .Gt => ">" | .Ge => ">=" | .Eq => "=" | .Ne => "<>" | .And => "and" | .Or => "or" | .Xor => "xor"
partial def src : expr → String
  | .Nat n => toString n.toInt | .Bool b => toString b | .Unit => "()" | .Var x => x
  | .Binop op a b => s!"({opStr op} {src a} {src b})" | .Not a => s!"(not {src a})"
  | .Let x t a b => s!"(let {x} {tyStr t} {src a} {src b})" | .If c a b => s!"(if {src c} {src a} {src b})"
  | .Fun x t b => s!"(fun ({x} {tyStr t}) {src b})" | .App f a => s!"({src f} {src a})"
  | .Letrec ds b => s!"(letrec ({" ".intercalate (ds.map fun (f, t, d) => s!"({f} {tyStr t} {src d})")}) {src b})"

def shown : Outcome → String
  | .val (.nat n) => toString n | .val (.bool b) => toString b | .val .unit => "()"
  | .err .overflow => "runtime error: overflow" | .err .divByZero => "runtime error: division by zero"
  | _ => "OTHER"

def isTimeout : Outcome → Bool | .timeout => true | _ => false
def isWrong : Outcome → Bool | .wrong => true | _ => false
def isErr : Outcome → Bool | .err _ => true | _ => false

def typeOf? (e : expr) : Option ty := match Typecheck.type_of [] e with | .Ok t => some t | _ => none

/-- The code addresses used in tests: distinct. -/
def addr (p : Nat) : BitVec 64 := BitVec.ofNat 64 (2 ^ 50 + 16 * p)

/-- Checks one well-typed program of a base type with budget `n`; returns a failure message, if any. -/
def checkAt (e : expr) (t : ty) (seed n : Nat) : Option String :=
  let r := exec n [] e
  -- every 7th run gets a small stack, every 11th a small heap (out of memory allowed then)
  let room := if seed % 7 == 0 then 8 * (seed % 40) else 2 ^ 20
  let hroom := if seed % 11 == 0 then 8 * (seed % 30) else 2 ^ 20
  let regs : X86.reg → BitVec 64 := fun reg => match reg with
    | .RSP => BitVec.ofNat 64 (2 ^ 40 + 8 * (seed % 1000))
    | .RDI => BitVec.ofNat 64 (2 ^ 40 + 8 * (seed % 1000) - room)
    | .RSI => BitVec.ofNat 64 (2 ^ 30)
    | .RDX => BitVec.ofNat 64 (2 ^ 30 + hroom)
    | _ => BitVec.ofNat 64 (seed * 7919 + 13)
  if typeOf? e != some t then some s!"T3/C2: type_of disagrees ({src e})"
  else if isWrong r.out then some s!"T2: wrong ({src e})"
  else match Codegen.compile e with
    | .Error m => some s!"C2: does not compile: {m} ({src e})"
    | .Ok (code, tc) =>
      if tc != ML.int.ofInt (typeCode t) then some s!"C2: type code ({src e})"
      else
        let cfg := configOf regs addr
        let oomOk := (regs .RSP).toNat - (regs .RDI).toNat < (8 * constructs e + 24) * (r.depth + 1) ||
          (regs .RDX).toNat - (regs .RSI).toNat < (8 * constructs e + 16) * r.allocs
        if isTimeout r.out then
          let m := X86.run cfg code n (X86.start regs)
          if m == .running || (m == .failed 4 && oomOk) then none
          else some s!"C1 (budget {n}, timeout): machine {repr m} for {src e}"
        else
          let m := X86.run cfg code 200000 (X86.start regs)
          if m == expected r.out || (m == .failed 4 && oomOk) then none
          else some s!"C1 (budget {n}): machine {repr m} ≠ {repr (expected r.out)} for {src e}"

/-- 50 nested lets around `1/0`: under a budget of levels (not calls) this timed out at budget 30
while the code had already failed (the counterexample that changed `exec`'s budget to calls). -/
def nestLet : Nat → expr
  | 0 => .Binop .Div (lit 1) (lit 0)
  | k + 1 => .Let s!"n{k}" .TNat (nestLet k) (lit 0)

def check (e : expr) (t : ty) (seed : Nat) : Option String :=
  [0, 1, 2, 5, 30, 400].findSome? (checkAt e t seed)

def main (args : List String) : IO Unit := do
  let n := (args.headD "300").toNat!
  let (cases, _) := (List.range n).foldlM (m := R) (fun acc i => do
    let t ← pick [ty.TNat, .TNat, .TBool, .TUnit]
    let e ← gen [] t (1 + i % 5)
    pure ((e, t) :: acc)) [] |>.run 42
  let cases := (nestLet 50, ty.TNat) :: cases
  let mut fails := 0
  let mut errs := 0
  let mut timeouts := 0
  let mut funs := 0
  for ((e, t), i) in cases.zipIdx do
    if let some m := check e t i then
      fails := fails + 1; if fails ≤ 5 then IO.println m
    let o := (exec 400 [] e).out
    if isErr o then errs := errs + 1
    if isTimeout o then timeouts := timeouts + 1
    if (exec 400 [] e).allocs > 0 then funs := funs + 1
  -- T3 on junk: what the checker accepts evaluates without wrong and compiles correctly
  let (js, _) := (List.range n).foldlM (m := R) (fun acc i => do pure ((← junk (1 + i % 4)) :: acc)) [] |>.run 7
  let mut accepted := 0
  for e in js do
    if let some t := typeOf? e then
      accepted := accepted + 1
      if isBase t then
        if let some m := check e t 0 then fails := fails + 1; IO.println m
      else if (Codegen.compile e matches .Ok _) then fails := fails + 1; IO.println s!"C3: function result compiles: {src e}"
  IO.println s!"{n} typed programs ({funs} make closures, {errs} end in a runtime error, {timeouts} not finished at budget 400), {n} random ones ({accepted} accepted): {fails} failures"
  -- programs for the hardware check: those that finish
  IO.FS.createDirAll "examples/compiler/tests/random"
  let mut k := 0
  for (e, _) in cases do
    let o := (exec 400 [] e).out
    if k < 150 && !isTimeout o then
      IO.FS.writeFile s!"examples/compiler/tests/random/p{k}.jos" (src e ++ "\n")
      IO.FS.writeFile s!"examples/compiler/tests/random/p{k}.expected" (shown o ++ "\n")
      k := k + 1

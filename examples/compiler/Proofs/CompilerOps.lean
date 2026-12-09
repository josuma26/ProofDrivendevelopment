import Proofs.CompilerMachine
/-!
# Proofs: compiler — C1: the operations' code (milestone 2)
-/
open PDD ml.josc ml.josc.X86 Syntax Spec.Compiler Spec.Compiler.X86 Proofs.CompilerMachine

namespace Proofs.CompilerOps

variable {st : Config} {code : List instr}

/-! ## Words -/

theorem toNat_ofNat_lt {k : Nat} (h : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
  simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem imm_nat (k : ML.int) (j : Nat) (h : k.toInt = j) : imm k = BitVec.ofNat 64 j := by
  simp only [imm, h]; exact BitVec.ofInt_natCast 64 j

theorem bv_lt (x y : BitVec 64) : x < y ↔ x.toNat < y.toNat := BitVec.lt_def
theorem bv_le (x y : BitVec 64) : x ≤ y ↔ x.toNat ≤ y.toNat := BitVec.le_def

theorem ofNat_add (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  BitVec.ofNat_add_ofNat a b

theorem ofNat_sub (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hb : b < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; rwa [toNat_ofNat_lt ha, toNat_ofNat_lt hb] at this
  · rintro rfl; rfl

/-! ## Values -/

/-- Naturals stay within the language's range. -/
def Bnd : Val → Prop
  | .nat n => n ≤ maxNat
  | _ => True

def EnvB (env : List (String × Val)) : Prop := ∀ x v, env.lookup x = some v → Bnd v

theorem maxNat_eq : maxNat = 2 ^ 63 - 1 := rfl

theorem encode_nat (n : Nat) : encode (.nat n) = BitVec.ofNat 64 (2 * n + 1) := rfl

/-! ## Error stubs -/

def errLabel : RtErr → ML.int
  | .overflow => 0
  | .divByZero => 1

/-- The error stubs: label 0 then `Fail 1`, label 1 then `Fail 2`, found by `labelPos`. -/
def Stubs (code : List instr) : Prop :=
  ∀ er, ∃ q, labelPos code (errLabel er) = some q ∧ code[q]? = some (.Label (errLabel er)) ∧
    ∃ k : ML.int, code[q + 1]? = some (.Fail k) ∧ (Status.failed k.toInt) = expected (.err er)

/-- A conditional jump to an error stub that is taken ends the run with that error. -/
theorem jump_err {m : Machine} {c : cond} {er : RtErr} (hs : Stubs code)
    (hc : code[m.pc]? = some (.Jcc c (errLabel er))) (hf : holds m.flags c = some true) :
    Ends st code m 3 (expected (.err er)) := by
  obtain ⟨q, hq, hl, k, hk, he⟩ := hs er
  have s1 := step_jcc_taken (st := st) hc hf hq
  have s2 := step_label (st := st) (m := { m with pc := q }) hl
  have s3 := step_fail (st := st) (m := X86.next { m with pc := q }) hk
  rw [← he]
  exact (Ends.steps (Steps.one s1) (Ends.steps (Steps.one s2) (ends_of_step s3)))

/-! ## The result of running a piece of generated code -/

/-- Running code `c` (at `P`, entered with stack pointer `sp`) ends as `o` says: for a value, after
at most `|c|` steps it is at the end of `c` with the value encoded in `rax`, the stack pointer as it
was, the memory at and above `sp` untouched; for a runtime error, the run ends with its code. -/
def Res (st : Config) (code : List instr) (m : Machine) (P : Nat) (c : List instr) (sp : Nat) : Outcome → Prop
  | .val v => ∃ n m', n ≤ c.length ∧ Steps st code n m m' ∧ m'.pc = P + c.length ∧
      m'.regs .RAX = encode v ∧ (∀ r, r ≠ .RAX → r ≠ .RCX → r ≠ .RDX → m'.regs r = m.regs r) ∧
      (∀ a : BitVec 64, sp ≤ a.toNat → m'.mem a = m.mem a) ∧ Bnd v
  | .err e => Ends st code m (c.length + 2) (expected (.err e))
  | .wrong => False
  | .timeout => False

/-! ## The operations -/

theorem imm_lit (n : Nat) (h : n < 2 ^ 62) : imm (OfNat.ofNat n : ML.int) = BitVec.ofNat 64 n :=
  imm_nat _ n (Proofs.CompilerCount.toInt_lit n h)

theorem errLabel_overflow : Codegen.overflow_label = errLabel .overflow := rfl
theorem errLabel_divz : Codegen.div_zero_label = errLabel .divByZero := rfl

/-- Where an operation starts: `rax` holds the left value, `rcx` the right one. -/
structure OpPre (st : Config) (code : List instr) (m : Machine) (Q : Nat) (co : List instr) (va vb : Val) : Prop where
  pc : m.pc = Q
  sub : Sub code Q co
  lbl : Lbl code Q co
  stubs : Stubs code
  rax : m.regs .RAX = encode va
  rcx : m.regs .RCX = encode vb
  ba : Bnd va
  bb : Bnd vb

theorem op_add {m : Machine} {Q : Nat} {a b : Nat} {nx : ML.int}
    (h : OpPre st code m Q (Codegen.operate .Add nx).1 (.nat a) (.nat b)) (sp : Nat) :
    Res st code m Q (Codegen.operate .Add nx).1 sp (applyOp .Add (.nat a) (.nat b)) := by
  obtain ⟨hpc, hsub, _, hst, hrax, hrcx, ha, hb⟩ := h
  simp only [Codegen.operate, sub_cons, sub_nil] at hsub
  obtain ⟨c0, c1, c2, -⟩ := hsub
  simp only [Bnd, maxNat_eq] at ha hb
  rw [← hpc] at c0
  have s1 := step_sub (st := st) c0 (read_imm 1)
  set m1 := X86.next (setReg { m with flags := subFlags (m.regs .RAX) (imm 1) } .RAX (m.regs .RAX - imm 1))
  have r1 : m1.regs .RAX = BitVec.ofNat 64 (2 * a) := by
    simp only [m1, next_regs, setReg_same, hrax, encode_nat, imm_lit 1 (by norm_num)]
    rw [ofNat_sub _ _ (by omega) (by omega)]; rfl
  have c1' : code[m1.pc]? = some (.Add (.Reg .RAX) (.Reg .RCX)) := by simpa [m1, hpc] using c1
  have s2 := step_add (st := st) c1' (read_reg .RCX)
  set m2 := X86.next (setReg { m1 with flags := addFlags (m1.regs .RAX) (m1.regs .RCX) } .RAX
    (m1.regs .RAX + m1.regs .RCX))
  have r1c : m1.regs .RCX = BitVec.ofNat 64 (2 * b + 1) := by
    simp [m1, hrcx, encode_nat]
  have r2 : m2.regs .RAX = BitVec.ofNat 64 (2 * a + (2 * b + 1)) := by
    simp only [m2, next_regs, setReg_same, r1, r1c, ofNat_add]
  have f2 : m2.flags.cf = some (decide (2 * a + (2 * b + 1) ≥ 2 ^ 64)) := by
    simp only [m2, next_flags, setReg_flags, addFlags, r1, r1c,
      toNat_ofNat_lt (show 2 * a < 2 ^ 64 by omega), toNat_ofNat_lt (show 2 * b + 1 < 2 ^ 64 by omega)]
  have c2' : code[m2.pc]? = some (.Jcc .B (errLabel .overflow)) := by
    rw [← errLabel_overflow]; simpa [m2, m1, hpc] using c2
  simp only [applyOp]
  split_ifs with hov
  · -- no overflow: the jump is not taken
    obtain ⟨q, hq, -⟩ := hst .overflow
    have s3 := step_jcc_not (st := st) c2' (by simp only [holds, f2, Option.some.injEq, decide_eq_false_iff_not, decide_eq_true_eq]; simp only [maxNat_eq] at hov; omega) hq
    refine ⟨3, X86.next m2, le_refl _, .step s1 (.step s2 (.one s3)), ?_, ?_, ?_, ?_, ?_⟩
    · simp [m2, m1, hpc, Codegen.operate]
    · simp only [next_regs, r2, encode_nat]; congr 1; omega
    · intro r h1 h2 h3; simp [m2, m1, h1, h2, h3]
    · intro a _; simp [m2, m1]
    · simp only [Bnd]; exact hov
  · -- overflow: to the stub
    have e3 := jump_err (st := st) hst c2' (by simp only [holds, f2, Option.some.injEq, decide_eq_false_iff_not, decide_eq_true_eq]; simp only [maxNat_eq] at hov; omega)
    exact (Ends.steps (.step s1 (.one s2)) e3).mono (by simp [Codegen.operate])

theorem shr1_odd (a : Nat) (h : 2 * a + 1 < 2 ^ 64) : BitVec.ofNat 64 (2 * a + 1) >>> 1 = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_ofNat_lt h, toNat_ofNat_lt (by omega), Nat.shiftRight_eq_div_pow]; omega

theorem decide_ge (k : Nat) (P : Prop) [Decidable P] (h : P ↔ ¬ k ≥ 2 ^ 64) :
    holds ⟨some (decide (k ≥ 2 ^ 64)), none⟩ .B = some (decide ¬ P) := by
  simp only [holds, Option.some.injEq]; by_cases hp : P <;> simp_all

theorem op_sub {m : Machine} {Q : Nat} {a b : Nat} {nx : ML.int}
    (h : OpPre st code m Q (Codegen.operate .Sub nx).1 (.nat a) (.nat b)) (sp : Nat) :
    Res st code m Q (Codegen.operate .Sub nx).1 sp (applyOp .Sub (.nat a) (.nat b)) := by
  obtain ⟨hpc, hsub, _, hst, hrax, hrcx, ha, hb⟩ := h
  simp only [Codegen.operate, sub_cons, sub_nil] at hsub
  obtain ⟨c0, c1, c2, -⟩ := hsub
  simp only [Bnd, maxNat_eq] at ha hb
  rw [← hpc] at c0
  have s1 := step_sub (st := st) c0 (read_reg .RCX)
  set m1 := X86.next (setReg { m with flags := subFlags (m.regs .RAX) (m.regs .RCX) } .RAX (m.regs .RAX - m.regs .RCX))
  have f1 : m1.flags.cf = some (decide (a < b)) := by
    simp only [m1, next_flags, setReg_flags, subFlags, hrax, hrcx, encode_nat,
      toNat_ofNat_lt (show 2 * a + 1 < 2 ^ 64 by omega), toNat_ofNat_lt (show 2 * b + 1 < 2 ^ 64 by omega)]
    simp only [Option.some.injEq, decide_eq_decide]; omega
  have c1' : code[m1.pc]? = some (.Jcc .B (errLabel .overflow)) := by
    rw [← errLabel_overflow]; simpa [m1, hpc] using c1
  simp only [applyOp]
  split_ifs with hle
  · obtain ⟨q, hq, -⟩ := hst .overflow
    have s2 := step_jcc_not (st := st) c1' (by simp only [holds, f1]; simp; omega) hq
    have c2' : code[(X86.next m1).pc]? = some (.Add (.Reg .RAX) (.Imm 1)) := by simpa [m1, hpc] using c2
    have s3 := step_add (st := st) c2' (read_imm 1)
    refine ⟨3, _, le_refl _, .step s1 (.step s2 (.one s3)), ?_, ?_, ?_, ?_, ?_⟩
    · simp [m1, hpc, Codegen.operate]
    · simp only [next_regs, setReg_same, m1, hrax, hrcx, encode_nat, imm_lit 1 (by norm_num)]
      rw [ofNat_sub _ _ (by omega) (by omega), ofNat_add]; congr 1; omega
    · intro r h1 h2 h3; simp [m1, h1, h2, h3]
    · intro a _; simp [m1]
    · simp only [Bnd, maxNat_eq]; omega
  · have e2 := jump_err (st := st) hst c1' (by simp only [holds, f1]; simp; omega)
    exact (Ends.steps (.one s1) e2).mono (by simp [Codegen.operate])

/-- `mul`, by what it changes. -/
theorem step_mul' {m : Machine} {r : reg} (hc : code[m.pc]? = some (.Mul r)) :
    ∃ m', X86.step st code m = .inl m' ∧ m'.pc = m.pc + 1 ∧
      m'.regs .RAX = BitVec.ofNat 64 ((m.regs .RAX).toNat * (m.regs r).toNat) ∧
      (∀ r', r' ≠ .RAX → r' ≠ .RDX → m'.regs r' = m.regs r') ∧
      m'.mem = m.mem ∧ m'.flags.cf = some (decide ((m.regs .RAX).toNat * (m.regs r).toNat ≥ 2 ^ 64)) :=
  ⟨_, step_mul hc, rfl, rfl, fun r' h1 h2 => by simp [h1, h2], rfl, rfl⟩

theorem op_mul {m : Machine} {Q : Nat} {a b : Nat} {nx : ML.int}
    (h : OpPre st code m Q (Codegen.operate .Mul nx).1 (.nat a) (.nat b)) (sp : Nat) :
    Res st code m Q (Codegen.operate .Mul nx).1 sp (applyOp .Mul (.nat a) (.nat b)) := by
  obtain ⟨hpc, hsub, _, hst, hrax, hrcx, ha, hb⟩ := h
  simp only [Codegen.operate, sub_cons, sub_nil] at hsub
  obtain ⟨c0, c1, c2, c3, c4, -⟩ := hsub
  simp only [Bnd, maxNat_eq] at ha hb
  rw [← hpc] at c0
  have s1 := step_shr1 (st := st) c0
  set m1 := X86.next { setReg m .RAX (m.regs .RAX >>> 1) with
      flags := ⟨some ((m.regs .RAX).getLsbD 0), some (m.regs .RAX >>> 1 == 0)⟩ }
  have c1' : code[m1.pc]? = some (.Sub (.Reg .RCX) (.Imm 1)) := by simpa [m1, hpc] using c1
  have s2 := step_sub (st := st) c1' (read_imm 1)
  set m2 := X86.next (setReg { m1 with flags := subFlags (m1.regs .RCX) (imm 1) } .RCX (m1.regs .RCX - imm 1))
  have c2' : code[m2.pc]? = some (.Mul .RCX) := by simpa [m2, m1, hpc] using c2
  obtain ⟨m3, s3, p3, a3, sp3, mem3, f3⟩ := step_mul' (st := st) c2'
  have r2a : m2.regs .RAX = BitVec.ofNat 64 a := by
    show m.regs .RAX >>> 1 = _
    rw [hrax, encode_nat]; exact shr1_odd a (by omega)
  have r2c : m2.regs .RCX = BitVec.ofNat 64 (2 * b) := by
    show m.regs .RCX - imm 1 = _
    rw [hrcx, encode_nat, imm_lit 1 (by norm_num), ofNat_sub _ _ (by omega) (by omega)]; congr 1
  rw [r2a, r2c, toNat_ofNat_lt (show a < 2 ^ 64 by omega), toNat_ofNat_lt (show 2 * b < 2 ^ 64 by omega),
    show a * (2 * b) = 2 * (a * b) by ring] at a3 f3
  have hp3 : m3.pc = Q + 3 := by rw [p3]; simp [m2, m1, hpc]
  have c3' : code[m3.pc]? = some (.Jcc .B (errLabel .overflow)) := by
    rw [← errLabel_overflow, hp3]; simpa using c3
  replace f3 : holds m3.flags .B = some (decide (2 * (a * b) ≥ 2 ^ 64)) := by simp [holds, f3]
  simp only [applyOp]
  generalize hk : a * b = k at *
  split_ifs with hov
  · obtain ⟨q, hq, -⟩ := hst .overflow
    have s4 := step_jcc_not (st := st) c3' (by
      rw [f3]; simp only [maxNat_eq] at hov; simp only [Option.some.injEq, decide_eq_false_iff_not]; omega) hq
    have c4' : code[(X86.next m3).pc]? = some (.Add (.Reg .RAX) (.Imm 1)) := by
      rw [next_pc, hp3]; simpa using c4
    have s5 := step_add (st := st) c4' (read_imm 1)
    refine ⟨5, _, le_refl _, .step s1 (.step s2 (.step s3 (.step s4 (.one s5)))), ?_, ?_, ?_, ?_, ?_⟩
    · simp [hp3, Codegen.operate]
    · simp only [next_regs, setReg_same, a3, imm_lit 1 (by norm_num), encode_nat, ofNat_add]
    · intro r h1 h2 h3; simp only [next_regs, setReg_other _ _ _ _ h1, sp3 r h1 h3]; simp [m2, m1, h1, h2, h3]
    · intro a _; simp only [next_mem, setReg_mem, mem3]; simp [m2, m1]
    · simp only [Bnd]; exact hov
  · have e4 := jump_err (st := st) hst c3' (by rw [f3]; simp [maxNat_eq] at hov; simp; omega)
    exact (Ends.steps (.step s1 (.step s2 (.one s3))) e4).mono (by simp [Codegen.operate])

/-- `div`, by what it changes (when `rdx` is 0 and the divisor is not). -/
theorem step_div' {m : Machine} {r : reg} (hc : code[m.pc]? = some (.Div r)) (hd : (m.regs r).toNat ≠ 0)
    (h0 : m.regs .RDX = 0) :
    ∃ m', X86.step st code m = .inl m' ∧ m'.pc = m.pc + 1 ∧
      m'.regs .RAX = BitVec.ofNat 64 ((m.regs .RAX).toNat / (m.regs r).toNat) ∧
      m'.regs .RDX = BitVec.ofNat 64 ((m.regs .RAX).toNat % (m.regs r).toNat) ∧
      (∀ r', r' ≠ .RAX → r' ≠ .RDX → m'.regs r' = m.regs r') ∧ m'.mem = m.mem := by
  have hq : ((m.regs .RDX).toNat * 2 ^ 64 + (m.regs .RAX).toNat) / (m.regs r).toNat < 2 ^ 64 := by
    have : (m.regs .RDX).toNat = 0 := by rw [h0]; rfl
    rw [this, Nat.zero_mul, Nat.zero_add]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (BitVec.isLt _)
  refine ⟨_, step_div hc hd hq, rfl, ?_, ?_, fun r' h1 h2 => ?_, rfl⟩ <;> simp [h0, *]

theorem op_divmod {m : Machine} {Q : Nat} {a b : Nat} {nx : ML.int} {op : binop} (hop : op = .Div ∨ op = .Mod)
    (h : OpPre st code m Q (Codegen.operate op nx).1 (.nat a) (.nat b)) (sp : Nat) :
    Res st code m Q (Codegen.operate op nx).1 sp (applyOp op (.nat a) (.nat b)) := by
  obtain ⟨hpc, hsub, _, hst, hrax, hrcx, ha, hb⟩ := h
  have hco : ∃ mid, (Codegen.operate op nx).1 = [.Shr1 .RAX, .Shr1 .RCX, .Cmp (.Reg .RCX) (.Imm 0),
      .Jcc .E Codegen.div_zero_label, .Mov (.Reg .RDX) (.Imm 0), .Div .RCX] ++ mid ++
      [.Add (.Reg .RAX) (.Reg .RAX), .Add (.Reg .RAX) (.Imm 1)] ∧
      (mid = [] ∧ op = .Div ∨ mid = [.Mov (.Reg .RAX) (.Reg .RDX)] ∧ op = .Mod) := by
    rcases hop with rfl | rfl
    · exact ⟨[], by simp [Codegen.operate], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, by simp [Codegen.operate], Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨mid, hco, hmid⟩ := hco
  rw [hco] at hsub ⊢
  simp only [sub_append, sub_cons, sub_nil, List.length_cons, List.length_nil] at hsub
  obtain ⟨⟨⟨c0, c1, c2, c3, c4, c5, -⟩, hmidsub⟩, c6, c7, -⟩ := hsub
  simp only [Bnd, maxNat_eq] at ha hb
  rw [← hpc] at c0
  have s1 := step_shr1 (st := st) c0
  set m1 := X86.next { setReg m .RAX (m.regs .RAX >>> 1) with
      flags := ⟨some ((m.regs .RAX).getLsbD 0), some (m.regs .RAX >>> 1 == 0)⟩ }
  have c1' : code[m1.pc]? = some (.Shr1 .RCX) := by simpa [m1, hpc] using c1
  have s2 := step_shr1 (st := st) c1'
  set m2 := X86.next { setReg m1 .RCX (m1.regs .RCX >>> 1) with
      flags := ⟨some ((m1.regs .RCX).getLsbD 0), some (m1.regs .RCX >>> 1 == 0)⟩ }
  have r2a : m2.regs .RAX = BitVec.ofNat 64 a := by
    show m.regs .RAX >>> 1 = _
    rw [hrax, encode_nat]; exact shr1_odd a (by omega)
  have r2c : m2.regs .RCX = BitVec.ofNat 64 b := by
    show m.regs .RCX >>> 1 = _
    rw [hrcx, encode_nat]; exact shr1_odd b (by omega)
  have c2' : code[m2.pc]? = some (.Cmp (.Reg .RCX) (.Imm 0)) := by simpa [m2, m1, hpc] using c2
  have s3 := step_cmp (st := st) c2' (read_imm 0)
  set m3 := X86.next { m2 with flags := subFlags (m2.regs .RCX) (imm 0) }
  have f3 : holds m3.flags .E = some (decide (b = 0)) := by
    simp only [m3, next_flags, holds, subFlags, r2c, imm_lit 0 (by norm_num), BitVec.ofNat_eq_ofNat,
      BitVec.sub_zero, Option.some.injEq]
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
    by_cases hb0 : b = 0
    · subst hb0; rfl
    · have : BitVec.ofNat 64 b ≠ BitVec.ofNat 64 0 := fun e => hb0 ((ofNat_inj (by omega) (by omega)).1 e)
      simp [this, hb0]
  have c3' : code[m3.pc]? = some (.Jcc .E (errLabel .divByZero)) := by
    rw [← errLabel_divz]; simpa [m3, m2, m1, hpc] using c3
  have happ : ∀ v, applyOp op (.nat a) (.nat b) = v →
      v = (if b = 0 then .err .divByZero else .val (.nat (if op = .Div then a / b else a % b))) := by
    rintro v rfl; rcases hmid with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [applyOp]
  rw [happ _ rfl]
  split_ifs with hb0 hdiv
  · -- division by zero
    have e := jump_err (st := st) hst c3' (by rw [f3]; simp [hb0])
    exact (Ends.steps (.step s1 (.step s2 (.one s3))) e).mono (by simp)
  all_goals
    obtain ⟨q, hq, -⟩ := hst .divByZero
    have s4 := step_jcc_not (st := st) c3' (by rw [f3]; simp [hb0]) hq
    have c4' : code[(X86.next m3).pc]? = some (.Mov (.Reg .RDX) (.Imm 0)) := by simpa [m3, m2, m1, hpc] using c4
    have s5 := step_mov_reg (st := st) c4' (read_imm 0)
    set m5 := X86.next (setReg (X86.next m3) .RDX (imm 0))
    have c5' : code[m5.pc]? = some (.Div .RCX) := by simpa [m5, m3, m2, m1, hpc] using c5
    have r5a : m5.regs .RAX = BitVec.ofNat 64 a := by
      simp only [m5, m3, next_regs, ne_eq, reduceCtorEq, not_false_eq_true, setReg_other]; exact r2a
    have r5c : m5.regs .RCX = BitVec.ofNat 64 b := by
      simp only [m5, m3, next_regs, ne_eq, reduceCtorEq, not_false_eq_true, setReg_other]; exact r2c
    obtain ⟨m6, s6, p6, a6, d6, sp6, mem6⟩ := step_div' (st := st) c5'
      (by rw [r5c, toNat_ofNat_lt (by omega)]; exact hb0)
      (by simp only [m5, next_regs, setReg_same, imm_lit 0 (by norm_num)]; rfl)
    rw [r5a, r5c, toNat_ofNat_lt (show a < 2 ^ 64 by omega), toNat_ofNat_lt (show b < 2 ^ 64 by omega)] at a6 d6
    have hp6 : m6.pc = Q + 6 := by rw [p6]; simp [m5, m3, m2, m1, hpc]
    have hsp6 : ∀ r, r ≠ .RAX → r ≠ .RCX → r ≠ .RDX → m6.regs r = m.regs r := by
      intro r h1 h2 h3; rw [sp6 r h1 h3]; simp [m5, m3, m2, m1, h1, h2, h3]
    have hmem6 : m6.mem = m.mem := by rw [mem6]; simp [m5, m3, m2, m1]
  · -- division: rax = a / b
    obtain ⟨rfl, -⟩ | ⟨-, rfl⟩ := hmid
    · have c6' : code[m6.pc]? = some (.Add (.Reg .RAX) (.Reg .RAX)) := by rw [hp6]; simpa using c6
      have s7 := step_add (st := st) c6' (read_reg .RAX)
      have c7' : code[(X86.next (setReg { m6 with flags := addFlags (m6.regs .RAX) (m6.regs .RAX) } .RAX
          (m6.regs .RAX + m6.regs .RAX))).pc]? = some (.Add (.Reg .RAX) (.Imm 1)) := by
        simp only [next_pc, setReg_pc, hp6]; simpa using c7
      have s8 := step_add (st := st) c7' (read_imm 1)
      have hq : a / b ≤ a := Nat.div_le_self a b
      refine ⟨8, _, by simp, .step s1 (.step s2 (.step s3 (.step s4 (.step s5 (.step s6 (.step s7 (.one s8))))))),
        ?_, ?_, ?_, ?_, ?_⟩
      · simp [hp6]
      · simp only [next_regs, setReg_same, a6, imm_lit 1 (by norm_num), encode_nat, ofNat_add]
        try simp only [ite_true]
        congr 1; omega
      · intro r h1 h2 h3; simp only [next_regs, setReg_other _ _ _ _ h1]; exact hsp6 r h1 h2 h3
      · intro x _; simp only [next_mem, setReg_mem]; rw [hmem6]
      · simp only [Bnd, ite_true, maxNat_eq]; omega
    · exact absurd hdiv (by decide)
  · -- remainder: rax = a % b
    obtain ⟨-, rfl⟩ | ⟨rfl, rfl⟩ := hmid
    · exact absurd rfl hdiv
    · simp only [sub_cons, sub_nil] at hmidsub
      have cm : code[m6.pc]? = some (.Mov (.Reg .RAX) (.Reg .RDX)) := by rw [hp6]; simpa using hmidsub.1
      have sm := step_mov_reg (st := st) cm (read_reg .RDX)
      set m7 := X86.next (setReg m6 .RAX (m6.regs .RDX))
      have c6' : code[m7.pc]? = some (.Add (.Reg .RAX) (.Reg .RAX)) := by simp [m7, hp6]; simpa using c6
      have s7 := step_add (st := st) c6' (read_reg .RAX)
      have c7' : code[(X86.next (setReg { m7 with flags := addFlags (m7.regs .RAX) (m7.regs .RAX) } .RAX
          (m7.regs .RAX + m7.regs .RAX))).pc]? = some (.Add (.Reg .RAX) (.Imm 1)) := by
        simp only [next_pc, setReg_pc, m7, hp6]; simpa using c7
      have s8 := step_add (st := st) c7' (read_imm 1)
      have hr : a % b < b := Nat.mod_lt a (by omega)
      refine ⟨9, _, by simp, .step s1 (.step s2 (.step s3 (.step s4 (.step s5 (.step s6 (.step sm (.step s7
        (.one s8)))))))), ?_, ?_, ?_, ?_, ?_⟩
      · simp [m7, hp6]
      · simp only [next_regs, setReg_same, m7, d6, imm_lit 1 (by norm_num), encode_nat, ofNat_add]
        try simp only [reduceCtorEq, ite_false]
        congr 1; omega
      · intro r h1 h2 h3; simp only [next_regs, m7, setReg_other _ _ _ _ h1, setReg_other _ _ _ _ h3]; exact hsp6 r h1 h2 h3
      · intro x _; simp only [next_mem, setReg_mem, m7]; rw [hmem6]
      · simp only [Bnd, reduceCtorEq, ite_false, maxNat_eq]; omega

theorem sub_beq_zero (x y : BitVec 64) : (x - y == 0) = decide (x = y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]; exact sub_eq_zero

theorem op_xor {m : Machine} {Q : Nat} {x y : Bool} {nx : ML.int}
    (h : OpPre st code m Q (Codegen.operate .Xor nx).1 (.bool x) (.bool y)) (sp : Nat) :
    Res st code m Q (Codegen.operate .Xor nx).1 sp (applyOp .Xor (.bool x) (.bool y)) := by
  obtain ⟨hpc, hsub, _, _, hrax, hrcx, -, -⟩ := h
  simp only [Codegen.operate, sub_cons, sub_nil] at hsub
  obtain ⟨c0, c1, -⟩ := hsub
  rw [← hpc] at c0
  have s1 := step_xor (st := st) c0 (read_reg .RCX)
  have c1' : code[(X86.next (setReg { m with flags := ⟨some false, some (m.regs .RAX ^^^ m.regs .RCX == 0)⟩ } .RAX
      (m.regs .RAX ^^^ m.regs .RCX))).pc]? = some (.Add (.Reg .RAX) (.Imm 1)) := by simpa [hpc] using c1
  have s2 := step_add (st := st) c1' (read_imm 1)
  refine ⟨2, _, le_refl _, .step s1 (.one s2), ?_, ?_, ?_, ?_, ?_⟩
  · simp [hpc, Codegen.operate]
  · simp only [next_regs, setReg_same, hrax, hrcx, imm_lit 1 (by norm_num), applyOp]
    cases x <;> cases y <;> decide
  · intro r h1 h2 h3; simp [h1, h2, h3]
  · intro a _; simp
  · simp [applyOp, Bnd]

/-- The comparison code. -/
def cmpCode (op : binop) (nx : ML.int) : List instr :=
  [.Cmp (.Reg .RAX) (.Reg .RCX), .Jcc (Codegen.cond_of op) nx, .Mov (.Reg .RAX) (.Imm 1), .Jmp (nx + 1),
   .Label nx, .Mov (.Reg .RAX) (.Imm 3), .Label (nx + 1)]

theorem operate_cmp {op : binop} (hop : op ∈ [binop.Lt, .Le, .Gt, .Ge, .Eq, .Ne]) (nx : ML.int) :
    (Codegen.operate op nx).1 = cmpCode op nx := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- A comparison's condition, on the flags `cmp` leaves, is the comparison's result. -/
theorem cmp_holds {op : binop} {va vb : Val} {r : Bool} (hop : op ∈ [binop.Lt, .Le, .Gt, .Ge, .Eq, .Ne])
    (ba : Bnd va) (bb : Bnd vb) (happ : applyOp op va vb = .val (.bool r)) :
    holds (subFlags (encode va) (encode vb)) (Codegen.cond_of op) = some r := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
  cases va <;> cases vb <;> simp only [Bnd, maxNat_eq] at ba bb
  case nat.nat a b =>
    simp only [subFlags, encode_nat, toNat_ofNat_lt (show 2 * a + 1 < 2 ^ 64 by omega),
      toNat_ofNat_lt (show 2 * b + 1 < 2 ^ 64 by omega), sub_beq_zero, ofNat_inj (show 2 * a + 1 < 2 ^ 64 by omega)
      (show 2 * b + 1 < 2 ^ 64 by omega)]
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [applyOp, Outcome.val.injEq, Val.bool.injEq] at happ <;> subst happ <;>
      by_cases h1 : a < b <;> by_cases h2 : a = b <;> simp [Codegen.cond_of, holds, h1, h2] <;> omega
  case bool.bool x y =>
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> cases x <;> cases y <;> simp [applyOp] at happ <;>
      subst happ <;> decide
  case unit.unit =>
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [applyOp] at happ <;> subst happ <;> decide
  all_goals rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [applyOp] at happ

theorem op_cmp {m : Machine} {Q : Nat} {va vb : Val} {r : Bool} {nx : ML.int} {op : binop}
    (hop : op ∈ [binop.Lt, .Le, .Gt, .Ge, .Eq, .Ne]) (happ : applyOp op va vb = .val (.bool r))
    (h : OpPre st code m Q (Codegen.operate op nx).1 va vb) (sp : Nat) :
    Res st code m Q (Codegen.operate op nx).1 sp (applyOp op va vb) := by
  obtain ⟨hpc, hsub, hlbl, _, hrax, hrcx, ba, bb⟩ := h
  rw [operate_cmp hop] at hsub hlbl ⊢
  simp only [cmpCode, sub_cons, sub_nil] at hsub
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, -⟩ := hsub
  simp only [cmpCode, lbl_cons, lbl_nil, reduceCtorEq, false_implies, implies_true, true_and, instr.Label.injEq,
    forall_eq'] at hlbl
  obtain ⟨l4, l6, -⟩ := hlbl
  have hf := cmp_holds hop ba bb happ
  rw [happ]
  rw [← hpc] at c0
  have s1 := step_cmp (st := st) c0 (read_reg .RCX)
  set m1 := X86.next { m with flags := subFlags (m.regs .RAX) (m.regs .RCX) }
  have c1' : code[m1.pc]? = some (.Jcc (Codegen.cond_of op) nx) := by simpa [m1, hpc] using c1
  have f1 : holds m1.flags (Codegen.cond_of op) = some r := by simpa [m1, hrax, hrcx] using hf
  cases r
  · -- false: rax = 1, jump to the end
    have s2 := step_jcc_not (st := st) c1' f1 l4
    have c2' : code[(X86.next m1).pc]? = some (.Mov (.Reg .RAX) (.Imm 1)) := by simpa [m1, hpc] using c2
    have s3 := step_mov_reg (st := st) c2' (read_imm 1)
    have c3' : code[(X86.next (setReg (X86.next m1) .RAX (imm 1))).pc]? = some (.Jmp (nx + 1)) := by
      simpa [m1, hpc] using c3
    have s4 := step_jmp (st := st) c3' l6
    have c6' : code[({ X86.next (setReg (X86.next m1) .RAX (imm 1)) with pc := Q + 1 + 1 + 1 + 1 + 1 + 1 } :
        Machine).pc]? = some (.Label (nx + 1)) := by simpa using c6
    have s5 := step_label (st := st) c6'
    refine ⟨5, _, by simp [cmpCode], .step s1 (.step s2 (.step s3 (.step s4 (.one s5)))), ?_, ?_, ?_, ?_, ?_⟩
    · simp [cmpCode]
    · simp [imm_lit 1 (by norm_num), encode]; try rfl
    · intro r h1 h2 h3; simp [m1, h1, h2, h3]
    · intro a _; simp [m1]
    · simp [Bnd]
  · -- true: jump to rax = 3
    have s2 := step_jcc_taken (st := st) c1' f1 l4
    have c4' : code[({ m1 with pc := Q + 1 + 1 + 1 + 1 } : Machine).pc]? = some (.Label nx) := by simpa using c4
    have s3 := step_label (st := st) c4'
    have c5' : code[(X86.next { m1 with pc := Q + 1 + 1 + 1 + 1 }).pc]? = some (.Mov (.Reg .RAX) (.Imm 3)) := by
      simpa using c5
    have s4 := step_mov_reg (st := st) c5' (read_imm 3)
    have c6' : code[(X86.next (setReg (X86.next { m1 with pc := Q + 1 + 1 + 1 + 1 }) .RAX (imm 3))).pc]? =
        some (.Label (nx + 1)) := by simpa using c6
    have s5 := step_label (st := st) c6'
    refine ⟨5, _, by simp [cmpCode], .step s1 (.step s2 (.step s3 (.step s4 (.one s5)))), ?_, ?_, ?_, ?_, ?_⟩
    · simp [cmpCode]
    · simp [imm_lit 3 (by norm_num), encode]; try rfl
    · intro r h1 h2 h3; simp [m1, h1, h2, h3]
    · intro a _; simp [m1]
    · simp [Bnd]

end Proofs.CompilerOps

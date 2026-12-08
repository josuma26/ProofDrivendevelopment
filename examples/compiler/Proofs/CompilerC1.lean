import Proofs.CompilerMachine
import Proofs.Compiler
/-!
# Proofs: compiler — C1, the generated code against the x86-64 model
-/
open PDD ml.josc ml.josc.X86 Syntax Spec.Compiler Spec.Compiler.X86 Proofs.CompilerMachine

namespace Proofs.CompilerC1

variable {st : Stack} {code : List instr}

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
def Res (st : Stack) (code : List instr) (m : Machine) (P : Nat) (c : List instr) (sp : Nat) : Outcome → Prop
  | .val v => ∃ n m', n ≤ c.length ∧ Steps st code n m m' ∧ m'.pc = P + c.length ∧
      m'.regs .RAX = encode v ∧ m'.regs .RSP = m.regs .RSP ∧ (∀ a : BitVec 64, sp ≤ a.toNat → m'.mem a = m.mem a) ∧
      Bnd v
  | .err e => Ends st code m (c.length + 2) (expected (.err e))
  | .wrong => False

/-! ## The operations -/

theorem imm_lit (n : Nat) (h : n < 2 ^ 62) : imm (OfNat.ofNat n : ML.int) = BitVec.ofNat 64 n :=
  imm_nat _ n (Proofs.Compiler.toInt_lit n h)

theorem errLabel_overflow : Codegen.overflow_label = errLabel .overflow := rfl
theorem errLabel_divz : Codegen.div_zero_label = errLabel .divByZero := rfl

/-- Where an operation starts: `rax` holds the left value, `rcx` the right one. -/
structure OpPre (st : Stack) (code : List instr) (m : Machine) (Q : Nat) (co : List instr) (va vb : Val) : Prop where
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
    · simp [m2, m1]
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
    · simp [m1]
    · intro a _; simp [m1]
    · simp only [Bnd, maxNat_eq]; omega
  · have e2 := jump_err (st := st) hst c1' (by simp only [holds, f1]; simp; omega)
    exact (Ends.steps (.one s1) e2).mono (by simp [Codegen.operate])

/-- `mul`, by what it changes. -/
theorem step_mul' {m : Machine} {r : reg} (hc : code[m.pc]? = some (.Mul r)) :
    ∃ m', X86.step st code m = .inl m' ∧ m'.pc = m.pc + 1 ∧
      m'.regs .RAX = BitVec.ofNat 64 ((m.regs .RAX).toNat * (m.regs r).toNat) ∧ m'.regs .RSP = m.regs .RSP ∧
      m'.mem = m.mem ∧ m'.flags.cf = some (decide ((m.regs .RAX).toNat * (m.regs r).toNat ≥ 2 ^ 64)) :=
  ⟨_, step_mul hc, rfl, rfl, rfl, rfl, rfl⟩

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
    · simp only [next_regs, ne_eq, reduceCtorEq, not_false_eq_true, setReg_other, sp3]; simp [m2, m1]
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
      m'.regs .RSP = m.regs .RSP ∧ m'.mem = m.mem := by
  have hq : ((m.regs .RDX).toNat * 2 ^ 64 + (m.regs .RAX).toNat) / (m.regs r).toNat < 2 ^ 64 := by
    have : (m.regs .RDX).toNat = 0 := by rw [h0]; rfl
    rw [this, Nat.zero_mul, Nat.zero_add]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (BitVec.isLt _)
  refine ⟨_, step_div hc hd hq, rfl, ?_, ?_, rfl, rfl⟩ <;> simp [h0]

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
    have hsp6 : m6.regs .RSP = m.regs .RSP := by
      rw [sp6]; simp [m5, m3, m2, m1]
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
      · simp only [next_regs, ne_eq, reduceCtorEq, not_false_eq_true, setReg_other]; exact hsp6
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
      · simp only [next_regs, ne_eq, reduceCtorEq, not_false_eq_true, setReg_other, m7]; exact hsp6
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
  · simp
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
    · simp [m1]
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
    · simp [m1]
    · intro a _; simp [m1]
    · simp [Bnd]

/-! ## Stack frames -/

/-- Variable `x`'s slot, as a natural number. -/
def slotN (x : String) : List (Option String) → Option Nat
  | [] => none
  | n :: rest => if n = some x then some 0 else (slotN x rest).map (· + 1)

theorem slotN_lt {x : String} : ∀ {names : List (Option String)} {j : Nat}, slotN x names = some j → j < names.length
  | [], _, h => by simp [slotN] at h
  | n :: rest, j, h => by
    simp only [slotN] at h
    split_ifs at h with e
    · cases h; simp
    · cases hs : slotN x rest with
      | none => simp [hs] at h
      | some k => simp [hs] at h; subst h; have := slotN_lt hs; simp; omega

theorem slot_rel {x : String} : ∀ {names : List (Option String)} {i : ML.int}, names.length < 2 ^ 61 →
    Codegen.slot x names = some i → ∃ j, slotN x names = some j ∧ i.toInt = j
  | [], _, _, h => by simp [Codegen.slot] at h
  | n :: rest, i, hl, h => by
    rw [Codegen.slot.eq_2] at h
    simp only [slotN]
    by_cases e : n = some x
    · subst e; simp at h; subst h; exact ⟨0, by simp, by decide⟩
    · have e' : (n == some x) = false := by simpa using e
      simp only [e', Bool.false_eq_true, ↓reduceIte] at h
      rw [if_neg e]
      cases hs : Codegen.slot x rest with
      | none => simp [hs] at h
      | some k =>
        simp [hs] at h; subst h
        obtain ⟨j, hj, hk⟩ := slot_rel (by simp at hl; omega) hs
        have := slotN_lt hj
        refine ⟨j + 1, by simp [hj], ?_⟩
        rw [ML.int.toInt_add_one _ (by rw [hk]; simp at hl; omega), hk]; push_cast; rfl

theorem slotN_none (x : String) (names : List (Option String)) :
    slotN x (none :: names) = (slotN x names).map (· + 1) := by simp [slotN]

theorem slotN_some (x y : String) (names : List (Option String)) :
    slotN y (some x :: names) = if x = y then some 0 else (slotN y names).map (· + 1) := by simp [slotN]

/-- The stack holds `names`' slots from `sp` up: each variable's slot holds its value's word. -/
structure Frame (st : Stack) (env : List (String × Val)) (names : List (Option String)) (sp : Nat) (m : Machine) :
    Prop where
  rsp : m.regs .RSP = BitVec.ofNat 64 sp
  top : sp + 8 * names.length ≤ st.base.toNat
  lo : st.lo.toNat ≤ sp
  vars : ∀ x j, slotN x names = some j → ∃ v, env.lookup x = some v ∧
    m.mem (BitVec.ofNat 64 (sp + 8 * j)) = some (encode v)

theorem base_lt (st : Stack) : st.base.toNat < 2 ^ 64 := BitVec.isLt _

/-- A frame survives code that leaves the stack pointer and the memory from `sp` up as they were. -/
theorem Frame.keep {env names sp} {m m' : Machine} (hf : Frame st env names sp m)
    (hrsp : m'.regs .RSP = m.regs .RSP) (hmem : ∀ a : BitVec 64, sp ≤ a.toNat → m'.mem a = m.mem a) :
    Frame st env names sp m' := by
  refine ⟨hrsp.trans hf.rsp, hf.top, hf.lo, fun x j hj => ?_⟩
  obtain ⟨v, hv, hm⟩ := hf.vars x j hj
  have := slotN_lt hj; have := hf.top; have := base_lt st
  refine ⟨v, hv, ?_⟩
  rw [hmem _ (by rw [toNat_ofNat_lt (by omega)]; omega)]; exact hm

/-- `push rax`, on a frame with room below it. -/
theorem step_push_frame {env names sp} {m : Machine} (hc : code[m.pc]? = some (.Push .RAX))
    (hf : Frame st env names sp m) (hroom : st.lo.toNat + 8 ≤ sp) :
    ∃ m', X86.step st code m = .inl m' ∧ m'.pc = m.pc + 1 ∧ m'.regs .RSP = BitVec.ofNat 64 (sp - 8) ∧
      m'.regs .RAX = m.regs .RAX ∧ m'.mem (BitVec.ofNat 64 (sp - 8)) = some (m.regs .RAX) ∧
      (∀ a : BitVec 64, a ≠ BitVec.ofNat 64 (sp - 8) → m'.mem a = m.mem a) := by
  have := hf.top; have := base_lt st
  have hsp : m.regs .RSP - 8 = BitVec.ofNat 64 (sp - 8) := by
    rw [hf.rsp, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ofNat_sub _ _ (by omega) (by omega)]
  have hcond : st.lo ≤ m.regs .RSP - 8 ∧ m.regs .RSP - 8 < st.base := by
    rw [hsp, bv_le, bv_lt, toNat_ofNat_lt (by omega)]; omega
  refine ⟨_, step_push hc hcond, rfl, ?_, ?_, ?_, ?_⟩
  · show m.regs .RSP - 8 = _; exact hsp
  · simp
  · show (if BitVec.ofNat 64 (sp - 8) = m.regs .RSP - 8 then some (m.regs .RAX) else _) = _
    rw [hsp, if_pos rfl]
  · intro a ha
    show (if a = m.regs .RSP - 8 then some (m.regs .RAX) else m.mem a) = _
    rw [hsp, if_neg ha]

theorem frame_push_none {env names sp} {m m' : Machine} (hf : Frame st env names sp m) (hroom : st.lo.toNat + 8 ≤ sp)
    (hrsp : m'.regs .RSP = BitVec.ofNat 64 (sp - 8))
    (hmem : ∀ a : BitVec 64, a ≠ BitVec.ofNat 64 (sp - 8) → m'.mem a = m.mem a) :
    Frame st env (none :: names) (sp - 8) m' := by
  have := hf.top; have := base_lt st
  refine ⟨hrsp, by simp; omega, by omega, fun x j hj => ?_⟩
  rw [slotN_none] at hj
  cases hk : slotN x names with
  | none => simp [hk] at hj
  | some k =>
    simp [hk] at hj; subst hj
    obtain ⟨v, hv, hm⟩ := hf.vars x k hk
    have := slotN_lt hk
    refine ⟨v, hv, ?_⟩
    rw [show sp - 8 + 8 * (k + 1) = sp + 8 * k by omega, hmem _ ?_]; exact hm
    rw [Ne, ofNat_inj (by omega) (by omega)]; omega

theorem frame_push_some {env names sp} {m m' : Machine} {x : String} {v : Val}
    (hf : Frame st env names sp m) (hroom : st.lo.toNat + 8 ≤ sp)
    (hrsp : m'.regs .RSP = BitVec.ofNat 64 (sp - 8)) (htop : m'.mem (BitVec.ofNat 64 (sp - 8)) = some (encode v))
    (hmem : ∀ a : BitVec 64, a ≠ BitVec.ofNat 64 (sp - 8) → m'.mem a = m.mem a) :
    Frame st ((x, v) :: env) (some x :: names) (sp - 8) m' := by
  have := hf.top; have := base_lt st
  refine ⟨hrsp, by simp; omega, by omega, fun y j hj => ?_⟩
  rw [slotN_some] at hj
  by_cases e : x = y
  · subst e; simp at hj; subst hj; exact ⟨v, by simp [List.lookup], by simpa using htop⟩
  · rw [if_neg e] at hj
    cases hk : slotN y names with
    | none => simp [hk] at hj
    | some k =>
      simp [hk] at hj; subst hj
      obtain ⟨w, hw, hm⟩ := hf.vars y k hk
      have := slotN_lt hk
      have e' : (y == x) = false := by simpa using Ne.symm e
      refine ⟨w, by simp [List.lookup, e', hw], ?_⟩
      rw [show sp - 8 + 8 * (k + 1) = sp + 8 * k by omega, hmem _ ?_]; exact hm
      rw [Ne, ofNat_inj (by omega) (by omega)]; omega

/-! ## Composing results -/

/-- The stack slots `e`'s code uses at once (as `Codegen.depth`, on naturals). -/
def dep : expr → Nat
  | .Nat _ | .Bool _ | .Unit | .Var _ => 0
  | .Binop .And a b | .Binop .Or a b => max (dep a) (dep b)
  | .Binop _ a b => max (dep a) (1 + dep b)
  | .Let _ _ a b => max (dep a) (1 + dep b)
  | .Not a => dep a
  | .If c a b => max (dep c) (max (dep a) (dep b))

theorem dep_strict {op : binop} (a b : expr) (hop : op ≠ .And ∧ op ≠ .Or) :
    dep (.Binop op a b) = max (dep a) (1 + dep b) := by
  cases op <;> first | rfl | (exfalso; simp_all)

/-- A result reached after `k` more steps at the start. -/
theorem Res.prefix {m m5 : Machine} {k P Q sp : Nat} {c co : List instr} {o : Outcome}
    (hs : Steps st code k m m5) (r : Res st code m5 Q co sp o) (hQ : Q + co.length = P + c.length)
    (hk : k + co.length ≤ c.length) (hrsp : m5.regs .RSP = m.regs .RSP)
    (hmem : ∀ a : BitVec 64, sp ≤ a.toNat → m5.mem a = m.mem a) : Res st code m P c sp o := by
  cases o with
  | wrong => exact r.elim
  | err e => exact (Ends.steps hs r).mono (by omega)
  | val v =>
    obtain ⟨n, m', hn, hst, hpc, hrax, hr, hm, hb⟩ := r
    exact ⟨k + n, m', by omega, hs.trans hst, by rw [hpc, hQ], hrax, hr.trans hrsp,
      fun a ha => (hm a ha).trans (hmem a ha), hb⟩

/-- An error of a first part is an error of the whole. -/
theorem Res.err_part {m : Machine} {P sp : Nat} {c ca : List instr} {e : RtErr}
    (r : Res st code m P ca sp (.err e)) (h : ca.length ≤ c.length) : Res st code m P c sp (.err e) :=
  Ends.mono r (by omega)

/-- What the code of `e` (typed `t` under `Γ`) does, wherever it is placed. -/
def GenOK (st : Stack) (code : List instr) (Γ : List (String × ty)) (e : expr) : Prop :=
  ∀ env names next c n' P sp (m : Machine), Codegen.gen names next e = .Ok (c, n') →
    Proofs.Compiler.EnvOk env Γ → EnvB env → Frame st env names sp m → m.pc = P → Sub code P c →
    Lbl code P c → Stubs code → st.lo.toNat + 8 * dep e ≤ sp → names.length + constructs e < 2 ^ 28 →
    Res st code m P c sp (eval env e)

theorem good_val {t : ty} {o : Outcome} {v : Val} (g : Proofs.Compiler.Good t o) (h : o = .val v) : ValType v t := by
  subst h; exact g

theorem gen_strict_eq {op : binop} (hop : op ≠ .And ∧ op ≠ .Or) (names : List (Option String)) (next : ML.int)
    (a b : expr) : Codegen.gen names next (.Binop op a b) = (match Codegen.gen names next a with
      | .Error m => .Error m
      | .Ok (ca, n1) => match Codegen.gen (none :: names) n1 b with
        | .Error m => .Error m
        | .Ok (cb, n2) => .Ok (ca ++ ([.Push .RAX] ++ (cb ++ ([.Mov (.Reg .RCX) (.Reg .RAX), .Pop .RAX] ++
            (Codegen.operate op n2).1))), (Codegen.operate op n2).2)) := by
  cases op <;> first | (exfalso; simp_all; done) | (simp only [Codegen.gen]; rfl)

theorem strict {Γ : List (String × ty)} {a b : expr} {op : binop} {ta tb : ty} (hop : op ≠ .And ∧ op ≠ .Or)
    (hta : HasType Γ a ta) (htb : HasType Γ b tb) (iha : GenOK st code Γ a) (ihb : GenOK st code Γ b)
    (hopres : ∀ va vb, ValType va ta → ValType vb tb → ∀ (m : Machine) Q nx sp,
      OpPre st code m Q (Codegen.operate op nx).1 va vb → Res st code m Q (Codegen.operate op nx).1 sp (applyOp op va vb)) :
    GenOK st code Γ (.Binop op a b) := by
  intro env names next c n' P sp m hg henv heb hf hpc hsub hlbl hst hroom hsize
  rw [gen_strict_eq hop] at hg
  cases ha : Codegen.gen names next a with
  | Error _ => simp [ha] at hg
  | Ok r1 =>
  obtain ⟨ca, n1⟩ := r1
  cases hb : Codegen.gen (none :: names) n1 b with
  | Error _ => simp [ha, hb] at hg
  | Ok r2 =>
  obtain ⟨cb, n2⟩ := r2
  simp only [ha, hb, ML.result.Ok.injEq, Prod.mk.injEq] at hg
  obtain ⟨rfl, -⟩ := hg
  set co := (Codegen.operate op n2).1
  simp only [sub_append, sub_cons, sub_nil, List.length_cons, List.length_nil] at hsub
  obtain ⟨hsa, ⟨cpush, -⟩, hsb, ⟨cmov, cpop, -⟩, hso⟩ := hsub
  simp only [lbl_append, lbl_cons, lbl_nil, List.length_cons, List.length_nil] at hlbl
  obtain ⟨hla, -, hlb, -, hlo⟩ := hlbl
  rw [dep_strict a b hop] at hroom
  simp only [constructs] at hsize
  have ga := Proofs.Compiler.eval_good hta env henv
  have gb := Proofs.Compiler.eval_good htb env henv
  rw [Proofs.Compiler.eval_strict env op a b hop]
  have ra := iha env names next ca n1 P sp m ha henv heb hf hpc hsa hla hst (by omega) (by omega)
  have hlen : ∀ x y : Nat, x ≤ ca.length → y ≤ cb.length →
      x + y + 3 + co.length ≤ (ca ++ ([instr.Push .RAX] ++ (cb ++ ([instr.Mov (.Reg .RCX) (.Reg .RAX), instr.Pop .RAX] ++
        co)))).length := by
    intro x y hx hy; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  cases hea : eval env a with
  | wrong => rw [hea] at ra; exact ra.elim
  | err e => rw [hea] at ra; exact ra.err_part (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  | val va =>
  rw [hea] at ra
  obtain ⟨n1s, m1, hn1, st1, pc1, rax1, rsp1, mem1, bnd1⟩ := ra
  have hf1 := hf.keep rsp1 mem1
  have hroom1 : st.lo.toNat + 8 ≤ sp := by omega
  obtain ⟨m2, s2, pc2, rsp2, rax2, top2, mem2⟩ := step_push_frame (st := st) (by rw [pc1]; exact cpush) hf1 hroom1
  have hf2 := frame_push_none hf1 hroom1 rsp2 mem2
  have rb := ihb env (none :: names) n1 cb n2 (P + ca.length + 1) (sp - 8) m2 hb henv heb hf2 (by rw [pc2, pc1])
    hsb hlb hst (by omega) (by simp; omega)
  have hbase := hf.top; have := base_lt st
  cases heb' : eval env b with
  | wrong => rw [heb'] at rb; exact rb.elim
  | err e =>
    rw [heb'] at rb
    exact (Ends.steps (st1.trans (Steps.one s2)) rb).mono (by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  | val vb =>
  rw [heb'] at rb
  obtain ⟨n2s, m3, hn2, st3, pc3, rax3, rsp3, mem3, bnd3⟩ := rb
  have s4 := step_mov_reg (st := st) (m := m3) (by rw [pc3]; simpa using cmov) (read_reg .RAX)
  set m4 := X86.next (setReg m3 .RCX (m3.regs .RAX))
  have rsp4 : m4.regs .RSP = BitVec.ofNat 64 (sp - 8) := by simp [m4, rsp3, rsp2]
  have hin : inStack st m4 (m4.regs .RSP) = true := by
    simp only [inStack, rsp4, Bool.and_eq_true, decide_eq_true_eq, bv_le, bv_lt, toNat_ofNat_lt (show sp - 8 < 2 ^ 64 by omega)]
    refine ⟨⟨by have := hf.lo; omega, le_refl _⟩, by omega⟩
  have hv4 : m4.mem (m4.regs .RSP) = some (encode va) := by
    rw [rsp4]; simp only [m4, next_mem, setReg_mem]
    rw [mem3 _ (by rw [toNat_ofNat_lt (by omega)]), top2, rax1]
  have s5 := step_pop (st := st) (m := m4) (by simp [m4, pc3]; simpa using cpop) hin hv4
  set m5 := X86.next (setReg (setReg m4 .RSP (m4.regs .RSP + 8)) .RAX (encode va))
  have rsp5 : m5.regs .RSP = m.regs .RSP := by
    simp only [m5, next_regs, ne_eq, reduceCtorEq, not_false_eq_true, setReg_other, setReg_same, rsp4, hf.rsp]
    rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ofNat_add]; congr 1; omega
  have mem5 : ∀ x : BitVec 64, sp ≤ x.toNat → m5.mem x = m.mem x := by
    intro x hx
    simp only [m5, m4, next_mem, setReg_mem]
    rw [mem3 _ (by omega), mem2 _ ?_, mem1 _ hx]
    intro e; subst e; rw [toNat_ofNat_lt (by omega)] at hx; omega
  have pre : OpPre st code m5 (P + ca.length + 1 + cb.length + 1 + 1) co va vb := by
    refine ⟨?_, hso, ?_, hst, by simp [m5], ?_, bnd1, bnd3⟩
    · simp only [m5, m4, next_pc, setReg_pc, pc3]
    · simpa [Nat.add_assoc] using hlo
    · simp [m5, m4, rax3]
  have ro : Res st code m5 _ co sp _ := hopres va vb (good_val ga hea) (good_val gb heb') m5 _ n2 sp pre
  exact Res.prefix (st1.trans ((Steps.one s2).trans (st3.trans ((Steps.one s4).trans (Steps.one s5))))) ro
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (by have := hlen n1s n2s hn1 hn2; omega) rsp5 mem5

/-- A result followed by `k` steps that only move the program counter (to the end of `c`). -/
theorem Res.suffix {m : Machine} {Q sp k : Nat} {cb c : List instr} {o : Outcome}
    (r : Res st code m Q cb sp o) (hlen : cb.length + k ≤ c.length)
    (hnext : ∀ m' : Machine, m'.pc = Q + cb.length → ∃ m'', Steps st code k m' m'' ∧ m''.pc = Q + c.length ∧
      m''.regs .RAX = m'.regs .RAX ∧ m''.regs .RSP = m'.regs .RSP ∧ m''.mem = m'.mem) :
    Res st code m Q c sp o := by
  cases o with
  | wrong => exact r.elim
  | err e => exact Ends.mono r (by omega)
  | val v =>
    obtain ⟨n, m', hn, hst, hpc, hrax, hr, hm, hb⟩ := r
    obtain ⟨m'', hs2, hpc2, hrax2, hrsp2, hmem2⟩ := hnext m' hpc
    exact ⟨n + k, m'', by omega, hst.trans hs2, hpc2, hrax2.trans hrax, hrsp2.trans hr,
      fun a ha => by rw [hmem2]; exact hm a ha, hb⟩

/-- One instruction that does nothing but move on (a label). -/
theorem label_next {m : Machine} {l : ML.int} (hc : code[m.pc]? = some (.Label l)) :
    ∃ m'', Steps st code 1 m m'' ∧ m''.pc = m.pc + 1 ∧ m''.regs .RAX = m.regs .RAX ∧
      m''.regs .RSP = m.regs .RSP ∧ m''.mem = m.mem :=
  ⟨_, .one (step_label hc), rfl, rfl, rfl, rfl⟩

theorem read_mem {m : Machine} {r : reg} {off : ML.int} (h : inStack st m (m.regs r + imm off) = true) :
    read st m (.Mem r off) = m.mem (m.regs r + imm off) := by
  show (if inStack st m (m.regs r + imm off) then m.mem (m.regs r + imm off) else none) = _
  rw [if_pos h]

/-- A one-instruction piece of code: `mov rax, …` giving the value `v`. -/
theorem res_mov {m : Machine} {P sp : Nat} {s : operand} {v : Val} (hpc : m.pc = P)
    (hsub : Sub code P [.Mov (.Reg .RAX) s]) (hr : read st m s = some (encode v)) (hb : Bnd v) :
    Res st code m P [.Mov (.Reg .RAX) s] sp (.val v) := by
  simp only [sub_cons, sub_nil] at hsub
  have s1 := step_mov_reg (st := st) (m := m) (by rw [hpc]; exact hsub.1) hr
  exact ⟨1, _, le_refl _, .one s1, by simp [hpc], by simp, by simp, fun a _ => by simp, hb⟩

theorem big_lit : ((1073741824 : ML.int) * 1073741824).toInt = 2 ^ 60 := by decide

theorem gen_nat {Γ : List (String × ty)} {n : ML.int} (hn : 0 ≤ n.toInt) : GenOK st code Γ (.Nat n) := by
  intro env names next c n' P sp m hg _ _ hf hpc hsub _ _ _ _
  simp only [Codegen.gen, ML.result.Ok.injEq, Prod.mk.injEq] at hg
  obtain ⟨rfl, -⟩ := hg
  have hk := ML.int.toInt_lt n
  obtain ⟨k, hk'⟩ : ∃ k : Nat, n.toInt = k := ⟨n.toInt.toNat, by omega⟩
  have heval : eval env (.Nat n) = .val (.nat k) := by simp [eval, hn, hk']
  rw [heval]
  have hb : Bnd (.nat k) := by simp only [Bnd, maxNat_eq]; omega
  unfold Codegen.nat_const at hsub ⊢
  by_cases hsmall : n < (1073741824 : ML.int) * 1073741824
  · rw [if_pos hsmall] at hsub ⊢
    rw [ML.int.lt_def, big_lit, hk'] at hsmall
    refine res_mov hpc hsub ?_ hb
    rw [read_imm, encode_nat]; congr 1
    apply imm_nat
    have hm : ((2 : ML.int) * n).toInt = 2 * k := by
      rw [Proofs.Compiler.toInt_mul _ _ (by rw [Proofs.Compiler.toInt_lit 2 (by norm_num), hk']; omega),
        Proofs.Compiler.toInt_lit 2 (by norm_num), hk']; rfl
    rw [Proofs.Compiler.toInt_add _ _ (by rw [hm, Proofs.Compiler.one_toInt]; omega), hm,
      Proofs.Compiler.one_toInt]; push_cast; rfl
  · rw [if_neg hsmall] at hsub ⊢
    simp only [sub_cons, sub_nil] at hsub
    obtain ⟨c0, c1, c2, -⟩ := hsub
    rw [← hpc] at c0
    have s1 := step_mov_reg (st := st) c0 (read_imm n)
    have c1' : code[(X86.next (setReg m .RAX (imm n))).pc]? = some (.Add (.Reg .RAX) (.Reg .RAX)) := by
      simpa [hpc] using c1
    have s2 := step_add (st := st) c1' (read_reg .RAX)
    have c2' : code[(X86.next (setReg { X86.next (setReg m .RAX (imm n)) with
        flags := addFlags ((X86.next (setReg m .RAX (imm n))).regs .RAX) ((X86.next (setReg m .RAX (imm n))).regs .RAX) }
        .RAX ((X86.next (setReg m .RAX (imm n))).regs .RAX + (X86.next (setReg m .RAX (imm n))).regs .RAX))).pc]? =
        some (.Add (.Reg .RAX) (.Imm 1)) := by simpa [hpc] using c2
    have s3 := step_add (st := st) c2' (read_imm 1)
    have hi : imm n = BitVec.ofNat 64 k := imm_nat _ _ hk'
    refine ⟨3, _, le_refl _, .step s1 (.step s2 (.one s3)), by simp [hpc], ?_, by simp, fun a _ => by simp, hb⟩
    simp only [next_regs, setReg_same, hi, imm_lit 1 (by norm_num), ofNat_add, encode_nat]; congr 1; omega

theorem gen_bool {Γ : List (String × ty)} {b : Bool} : GenOK st code Γ (.Bool b) := by
  intro env names next c n' P sp m hg _ _ _ hpc hsub _ _ _ _
  simp only [Codegen.gen, ML.result.Ok.injEq, Prod.mk.injEq] at hg
  obtain ⟨rfl, -⟩ := hg
  refine res_mov hpc hsub ?_ (by simp [Bnd])
  rw [read_imm]; cases b <;> decide

theorem gen_unit {Γ : List (String × ty)} : GenOK st code Γ .Unit := by
  intro env names next c n' P sp m hg _ _ _ hpc hsub _ _ _ _
  simp only [Codegen.gen, ML.result.Ok.injEq, Prod.mk.injEq] at hg
  obtain ⟨rfl, -⟩ := hg
  exact res_mov hpc hsub (by rw [read_imm]; decide) (by simp [Bnd])

theorem gen_var {Γ : List (String × ty)} {x : String} : GenOK st code Γ (.Var x) := by
  intro env names next c n' P sp m hg _ heb hf hpc hsub _ _ _ hsize
  simp only [Codegen.gen] at hg
  cases hs : Codegen.slot x names with
  | none => simp [hs] at hg
  | some i =>
  simp only [hs, ML.result.Ok.injEq, Prod.mk.injEq] at hg
  obtain ⟨rfl, -⟩ := hg
  simp only [constructs] at hsize
  obtain ⟨j, hj, hij⟩ := slot_rel (by omega) hs
  have hjl := slotN_lt hj
  obtain ⟨v, hv, hmv⟩ := hf.vars x j hj
  have := hf.top; have := base_lt st; have := hf.lo
  have hoff : imm (8 * i) = BitVec.ofNat 64 (8 * j) := by
    apply imm_nat
    rw [Proofs.Compiler.toInt_mul _ _ (by rw [Proofs.Compiler.toInt_lit 8 (by norm_num), hij]; omega),
      Proofs.Compiler.toInt_lit 8 (by norm_num), hij]; push_cast; rfl
  have ha : m.regs .RSP + imm (8 * i) = BitVec.ofNat 64 (sp + 8 * j) := by rw [hf.rsp, hoff, ofNat_add]
  have hin : inStack st m (m.regs .RSP + imm (8 * i)) = true := by
    unfold inStack; rw [ha, hf.rsp]
    simp only [Bool.and_eq_true, decide_eq_true_eq, bv_le, bv_lt,
      toNat_ofNat_lt (show sp + 8 * j < 2 ^ 64 by omega), toNat_ofNat_lt (show sp < 2 ^ 64 by omega)]
    omega
  have heval : eval env (.Var x) = .val v := by simp [eval, hv]
  rw [heval]
  exact res_mov hpc hsub (by rw [read_mem hin, ha, hmv]) (heb x v hv)

theorem gen_not {Γ : List (String × ty)} {a : expr} (hta : HasType Γ a .TBool) (iha : GenOK st code Γ a) :
    GenOK st code Γ (.Not a) := by
  intro env names next c n' P sp m hg henv heb hf hpc hsub hlbl hst hroom hsize
  simp only [Codegen.gen] at hg
  cases ha : Codegen.gen names next a with
  | Error _ => simp [ha] at hg
  | Ok r1 =>
  obtain ⟨ca, n1⟩ := r1
  simp only [ha, ML.result.Ok.injEq, Prod.mk.injEq] at hg
  obtain ⟨rfl, -⟩ := hg
  simp only [sub_append, sub_cons, sub_nil] at hsub
  obtain ⟨hsa, cx, -⟩ := hsub
  have ra := iha env names next ca n1 P sp m ha henv heb hf hpc hsa ((lbl_append.1 hlbl).1) hst
    (by simp only [dep] at hroom; omega) (by simp only [constructs] at hsize; omega)
  have ga := Proofs.Compiler.eval_good hta env henv
  simp only [eval]
  cases hea : eval env a with
  | wrong => rw [hea] at ra; exact ra.elim
  | err e => rw [hea] at ra; exact ra.err_part (by simp)
  | val va =>
  rw [hea] at ra
  obtain ⟨b, rfl⟩ := Proofs.Compiler.valType_bool (good_val ga hea)
  obtain ⟨n1s, m1, hn1, st1, pc1, rax1, rsp1, mem1, -⟩ := ra
  have s2 := step_xor (st := st) (m := m1) (by rw [pc1]; exact cx) (read_imm 2)
  refine ⟨n1s + 1, _, by simp; omega, st1.trans (.one s2), by simp [pc1]; omega, ?_, by simp [rsp1], fun a h => by
    simp [mem1 a h], by simp [Bnd]⟩
  simp only [next_regs, setReg_same, rax1, imm_lit 2 (by norm_num)]
  cases b <;> decide

/-! ### Short-circuit `and` / `or` -/

/-- An outcome of type `Bool` is itself when matched as one. -/
theorem bool_outcome {o : Outcome} (g : Proofs.Compiler.Good .TBool o) :
    (match o with | .val (.bool c) => Outcome.val (.bool c) | .err e => .err e | _ => .wrong) = o := by
  rcases Proofs.Compiler.good_cases g with ⟨v, rfl, hv⟩ | ⟨e, rfl⟩
  · obtain ⟨c, rfl⟩ := Proofs.Compiler.valType_bool hv; rfl
  · rfl

/-- `and` / `or`: `sb` is the value that stops evaluation (false / true), `stop` its word. -/
theorem logic_core {Γ : List (String × ty)} {a b e : expr} {sb : Bool} {stop : ML.int}
    (hstop : imm stop = encode (.bool sb))
    (hgen : ∀ names next, Codegen.gen names next e = (match Codegen.gen names (next + 1) a with
      | .Error m => .Error m
      | .Ok (ca, n1) => match Codegen.gen names n1 b with
        | .Error m => .Error m
        | .Ok (cb, n2) => .Ok (ca ++ ([.Cmp (.Reg .RAX) (.Imm stop), .Jcc .E next] ++ (cb ++ [.Label next])), n2)))
    (heval : ∀ env, eval env e = match eval env a with
      | .val (.bool x) => if x = sb then .val (.bool sb) else
          (match eval env b with | .val (.bool c) => .val (.bool c) | .err e => .err e | _ => .wrong)
      | .err e => .err e
      | _ => .wrong)
    (hdep : dep e = max (dep a) (dep b)) (hcons : constructs e = 1 + constructs a + constructs b)
    (hta : HasType Γ a .TBool) (htb : HasType Γ b .TBool) (iha : GenOK st code Γ a) (ihb : GenOK st code Γ b) :
    GenOK st code Γ e := by
  intro env names next c n' P sp m hg henv heb hf hpc hsub hlbl hst hroom hsize
  rw [hgen] at hg
  cases ha : Codegen.gen names (next + 1) a with
  | Error _ => simp [ha] at hg
  | Ok r1 =>
  obtain ⟨ca, n1⟩ := r1
  cases hb : Codegen.gen names n1 b with
  | Error _ => simp [ha, hb] at hg
  | Ok r2 =>
  obtain ⟨cb, n2⟩ := r2
  simp only [ha, hb, ML.result.Ok.injEq, Prod.mk.injEq] at hg
  obtain ⟨rfl, -⟩ := hg
  simp only [sub_append, sub_cons, sub_nil, List.length_cons, List.length_nil] at hsub
  obtain ⟨hsa, ⟨ccmp, cjcc, -⟩, hsb, clab, -⟩ := hsub
  simp only [lbl_append, lbl_cons, lbl_nil, List.length_cons, List.length_nil, reduceCtorEq, false_implies,
    implies_true, true_and, instr.Label.injEq, forall_eq', and_true] at hlbl
  obtain ⟨hla, hlb, llab⟩ := hlbl
  rw [hdep] at hroom; rw [hcons] at hsize
  have ga := Proofs.Compiler.eval_good hta env henv
  have gb := Proofs.Compiler.eval_good htb env henv
  rw [heval]
  have ra := iha env names (next + 1) ca n1 P sp m ha henv heb hf hpc hsa hla hst (by omega) (by omega)
  cases hea : eval env a with
  | wrong => rw [hea] at ra; exact ra.elim
  | err e => rw [hea] at ra; exact ra.err_part (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  | val va =>
  rw [hea] at ra
  obtain ⟨x, rfl⟩ := Proofs.Compiler.valType_bool (good_val ga hea)
  obtain ⟨n1s, m1, hn1, st1, pc1, rax1, rsp1, mem1, -⟩ := ra
  have s2 := step_cmp (st := st) (m := m1) (by rw [pc1]; exact ccmp) (read_imm stop)
  set m2 := X86.next { m1 with flags := subFlags (m1.regs .RAX) (imm stop) }
  have f2 : holds m2.flags .E = some (decide (x = sb)) := by
    simp only [m2, next_flags, holds, subFlags, rax1, hstop, sub_beq_zero]
    cases x <;> cases sb <;> decide
  have c2 : code[m2.pc]? = some (.Jcc .E next) := by simpa [m2, pc1] using cjcc
  by_cases hx : x = sb
  · -- the stop value: jump to the end
    subst hx
    have s3 := step_jcc_taken (st := st) c2 (by simpa using f2) llab
    have c4 : code[({ m2 with pc := P + ca.length + 1 + 1 + cb.length } : Machine).pc]? = some (.Label next) := by
      simpa using clab
    have s4 := step_label (st := st) c4
    dsimp only; rw [if_pos rfl]
    refine ⟨n1s + 3, _, by simp only [List.length_append, List.length_cons, List.length_nil]; omega, st1.trans (.step s2 (.step s3 (.one s4))), by simp; omega,
      by simp [m2, rax1], by simp [m2, rsp1], fun a h => by simp [m2, mem1 a h], by simp [Bnd]⟩
  · -- evaluate b
    have s3 := step_jcc_not (st := st) c2 (by simpa [hx] using f2) llab
    dsimp only; rw [if_neg hx]
    have hf3 : Frame st env names sp (X86.next m2) := hf.keep (by simp [m2, rsp1]) (fun a h => by simp [m2, mem1 a h])
    have rb := ihb env names n1 cb n2 (P + ca.length + 1 + 1) sp (X86.next m2) hb henv heb hf3 (by simp [m2, pc1])
      hsb hlb hst (by omega) (by omega)
    have rb' : Res st code (X86.next m2) (P + ca.length + 1 + 1) (cb ++ [.Label next]) sp (eval env b) :=
      rb.suffix (k := 1) (by simp) (fun m' hm' => by
        obtain ⟨m'', h1, h2, h3, h4, h5⟩ := label_next (st := st) (m := m') (by rw [hm']; exact clab)
        exact ⟨m'', h1, by rw [h2, hm']; simp only [List.length_append, List.length_cons, List.length_nil]; omega,
          h3, h4, h5⟩)
    rcases Proofs.Compiler.good_cases gb with ⟨v, hv, hvt⟩ | ⟨e, he⟩
    · obtain ⟨c, rfl⟩ := Proofs.Compiler.valType_bool hvt
      rw [hv] at rb' ⊢
      exact Res.prefix (st1.trans (.step s2 (.one s3))) rb' (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        (by simp [m2, rsp1]) (fun a h => by simp [m2, mem1 a h])
    · rw [he] at rb' ⊢
      exact Res.prefix (st1.trans (.step s2 (.one s3))) rb' (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        (by simp [m2, rsp1]) (fun a h => by simp [m2, mem1 a h])

theorem gen_and {Γ : List (String × ty)} {a b : expr} (hta : HasType Γ a .TBool) (htb : HasType Γ b .TBool)
    (iha : GenOK st code Γ a) (ihb : GenOK st code Γ b) : GenOK st code Γ (.Binop .And a b) :=
  logic_core (sb := false) (stop := 1) (by decide) (fun _ _ => rfl)
    (fun env => by simp only [eval]; rcases eval env a with (_ | ⟨_ | _⟩ | _) | _ | _ <;> rfl)
    rfl rfl hta htb iha ihb

theorem gen_or {Γ : List (String × ty)} {a b : expr} (hta : HasType Γ a .TBool) (htb : HasType Γ b .TBool)
    (iha : GenOK st code Γ a) (ihb : GenOK st code Γ b) : GenOK st code Γ (.Binop .Or a b) :=
  logic_core (sb := true) (stop := 3) (by decide) (fun _ _ => rfl)
    (fun env => by simp only [eval]; rcases eval env a with (_ | ⟨_ | _⟩ | _) | _ | _ <;> rfl)
    rfl rfl hta htb iha ihb

/-! ### `let` and `if` -/

theorem gen_let {Γ : List (String × ty)} {x : String} {t t' : ty} {a b : expr} (hta : HasType Γ a t)
    (htb : HasType ((x, t) :: Γ) b t') (iha : GenOK st code Γ a) (ihb : GenOK st code ((x, t) :: Γ) b) :
    GenOK st code Γ (.Let x t a b) := by
  intro env names next c n' P sp m hg henv heb hf hpc hsub hlbl hst hroom hsize
  simp only [Codegen.gen] at hg
  cases ha : Codegen.gen names next a with
  | Error _ => simp [ha] at hg
  | Ok r1 =>
  obtain ⟨ca, n1⟩ := r1
  cases hb : Codegen.gen (some x :: names) n1 b with
  | Error _ => simp [ha, hb] at hg
  | Ok r2 =>
  obtain ⟨cb, n2⟩ := r2
  simp only [ha, hb, ML.result.Ok.injEq, Prod.mk.injEq] at hg
  obtain ⟨rfl, -⟩ := hg
  simp only [sub_append, sub_cons, sub_nil, List.length_cons, List.length_nil] at hsub
  obtain ⟨hsa, ⟨cpush, -⟩, hsb, cadd, -⟩ := hsub
  simp only [lbl_append, lbl_cons, lbl_nil, List.length_cons, List.length_nil] at hlbl
  obtain ⟨hla, -, hlb, -⟩ := hlbl
  simp only [dep] at hroom; simp only [constructs] at hsize
  have ga := Proofs.Compiler.eval_good hta env henv
  simp only [eval]
  have ra := iha env names next ca n1 P sp m ha henv heb hf hpc hsa hla hst (by omega) (by omega)
  cases hea : eval env a with
  | wrong => rw [hea] at ra; exact ra.elim
  | err e => rw [hea] at ra; exact ra.err_part (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  | val va =>
  rw [hea] at ra
  dsimp only
  obtain ⟨n1s, m1, hn1, st1, pc1, rax1, rsp1, mem1, bnd1⟩ := ra
  have hf1 := hf.keep rsp1 mem1
  have hroom1 : st.lo.toNat + 8 ≤ sp := by omega
  obtain ⟨m2, s2, pc2, rsp2, rax2, top2, mem2⟩ := step_push_frame (st := st) (by rw [pc1]; exact cpush) hf1 hroom1
  have hf2 := frame_push_some (x := x) (v := va) hf1 hroom1 rsp2 (by rw [top2, rax1]) mem2
  have henv' := Proofs.Compiler.envOk_cons henv x va t (good_val ga hea)
  have heb' : EnvB ((x, va) :: env) := by
    intro y w hy
    by_cases e : y = x
    · subst e; simp [List.lookup] at hy; subst hy; exact bnd1
    · have : (y == x) = false := by simpa using e
      simp [List.lookup, this] at hy; exact heb y w hy
  have rb := ihb ((x, va) :: env) (some x :: names) n1 cb n2 (P + ca.length + 1) (sp - 8) m2 hb henv' heb' hf2
    (by rw [pc2, pc1]) hsb hlb hst (by omega) (by simp; omega)
  have hbase := hf.top; have := base_lt st
  cases heb2 : eval ((x, va) :: env) b with
  | wrong => rw [heb2] at rb; exact rb.elim
  | err e =>
    rw [heb2] at rb
    exact (Ends.steps (st1.trans (Steps.one s2)) rb).mono (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  | val vb =>
  rw [heb2] at rb
  obtain ⟨n2s, m3, hn2, st3, pc3, rax3, rsp3, mem3, bnd3⟩ := rb
  have s4 := step_add (st := st) (m := m3) (by rw [pc3]; simpa using cadd) (read_imm 8)
  refine ⟨n1s + 1 + n2s + 1, _, by simp only [List.length_append, List.length_cons, List.length_nil]; omega, (st1.trans (Steps.one s2)).trans (st3.trans (Steps.one s4)),
    by simp [pc3]; omega, by simp [rax3], ?_, ?_, bnd3⟩
  · simp only [next_regs, setReg_same, rsp3, rsp2, hf.rsp, imm_lit 8 (by norm_num), ofNat_add]
    congr 1; omega
  · intro y hy
    simp only [next_mem, setReg_mem]
    rw [mem3 _ (by omega), mem2 _ ?_, mem1 _ hy]
    intro e; subst e; rw [toNat_ofNat_lt (by omega)] at hy; omega

theorem gen_if {Γ : List (String × ty)} {t : ty} {cnd a b : expr} (htc : HasType Γ cnd .TBool)
    (iha' : GenOK st code Γ cnd) (iha : GenOK st code Γ a) (ihb : GenOK st code Γ b) :
    GenOK st code Γ (.If cnd a b) := by
  intro env names next c n' P sp m hg henv heb hf hpc hsub hlbl hst hroom hsize
  simp only [Codegen.gen] at hg
  cases hc : Codegen.gen names (next + 2) cnd with
  | Error _ => simp [hc] at hg
  | Ok r0 =>
  obtain ⟨cc, n1⟩ := r0
  cases ha : Codegen.gen names n1 a with
  | Error _ => simp [hc, ha] at hg
  | Ok r1 =>
  obtain ⟨ca, n2⟩ := r1
  cases hb : Codegen.gen names n2 b with
  | Error _ => simp [hc, ha, hb] at hg
  | Ok r2 =>
  obtain ⟨cb, n3⟩ := r2
  simp only [hc, ha, hb, ML.result.Ok.injEq, Prod.mk.injEq] at hg
  obtain ⟨rfl, -⟩ := hg
  simp only [sub_append, sub_cons, sub_nil, List.length_cons, List.length_nil] at hsub
  obtain ⟨hsc, ⟨ccmp, cjcc, -⟩, hsa, ⟨cjmp, celse, -⟩, hsb, cend, -⟩ := hsub
  simp only [lbl_append, lbl_cons, lbl_nil, List.length_cons, List.length_nil, reduceCtorEq, false_implies,
    implies_true, true_and, instr.Label.injEq, forall_eq', and_true] at hlbl
  obtain ⟨hlc, hla, lelse, hlb, lend⟩ := hlbl
  simp only [dep] at hroom; simp only [constructs] at hsize
  have gc := Proofs.Compiler.eval_good htc env henv
  simp only [eval]
  have rc := iha' env names (next + 2) cc n1 P sp m hc henv heb hf hpc hsc hlc hst (by omega) (by omega)
  cases hec : eval env cnd with
  | wrong => rw [hec] at rc; exact rc.elim
  | err e => rw [hec] at rc; exact rc.err_part (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  | val vc =>
  rw [hec] at rc
  obtain ⟨x, rfl⟩ := Proofs.Compiler.valType_bool (good_val gc hec)
  obtain ⟨n1s, m1, hn1, st1, pc1, rax1, rsp1, mem1, -⟩ := rc
  have s2 := step_cmp (st := st) (m := m1) (by rw [pc1]; exact ccmp) (read_imm 3)
  set m2 := X86.next { m1 with flags := subFlags (m1.regs .RAX) (imm 3) }
  have f2 : holds m2.flags .NE = some (!x) := by
    simp only [m2, next_flags, holds, subFlags, rax1, imm_lit 3 (by norm_num), sub_beq_zero]
    cases x <;> decide
  have c2 : code[m2.pc]? = some (.Jcc .NE next) := by simpa [m2, pc1] using cjcc
  have hrsp2 : m2.regs .RSP = m.regs .RSP := by simp [m2, rsp1]
  have hmem2 : ∀ y : BitVec 64, sp ≤ y.toNat → m2.mem y = m.mem y := fun y h => by simp [m2, mem1 y h]
  cases x
  · -- false: jump to the else branch
    dsimp only
    have s3 := step_jcc_taken (st := st) c2 (by simpa using f2) lelse
    have c4 : code[({ m2 with pc := P + cc.length + 1 + 1 + ca.length + 1 } : Machine).pc]? =
        some (.Label next) := by simpa using celse
    have s4 := step_label (st := st) c4
    set m4 := X86.next { m2 with pc := P + cc.length + 1 + 1 + ca.length + 1 }
    have rb := ihb env names n2 cb n3 (P + cc.length + 1 + 1 + ca.length + 1 + 1) sp m4 hb henv heb
      (hf.keep (by simp [m4, hrsp2]) (fun y h => by simp [m4, hmem2 y h])) (by simp [m4]) hsb hlb hst
      (by omega) (by omega)
    have rb' : Res st code m4 (P + cc.length + 1 + 1 + ca.length + 1 + 1) (cb ++ [.Label (next + 1)]) sp
        (eval env b) :=
      rb.suffix (k := 1) (by simp) (fun m' hm' => by
        obtain ⟨m'', h1, h2, h3, h4, h5⟩ := label_next (st := st) (m := m') (by rw [hm']; exact cend)
        exact ⟨m'', h1, by rw [h2, hm']; simp only [List.length_append, List.length_cons, List.length_nil]; omega, h3, h4, h5⟩)
    exact Res.prefix (st1.trans (.step s2 (.step s3 (.one s4)))) rb' (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      (by simp [m4, hrsp2]) (fun y h => by simp [m4, hmem2 y h])
  · -- true: the then branch, then jump over the else branch
    dsimp only
    obtain ⟨q, hq, -⟩ := hst .overflow
    have s3 := step_jcc_not (st := st) c2 (by simpa using f2) lelse
    have ra := iha env names n1 ca n2 (P + cc.length + 1 + 1) sp (X86.next m2) ha henv heb
      (hf.keep (by simp [hrsp2]) (fun y h => by simp [hmem2 y h])) (by simp [m2, pc1]) hsa hla hst
      (by omega) (by omega)
    have ra' : Res st code (X86.next m2) (P + cc.length + 1 + 1)
        (ca ++ ([.Jmp (next + 1), .Label next] ++ (cb ++ [.Label (next + 1)]))) sp (eval env a) :=
      ra.suffix (k := 2) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (fun m' hm' => by
        have j1 := step_jmp (st := st) (m := m') (by rw [hm']; exact cjmp) lend
        have j2 := step_label (st := st) (m := { m' with pc := P + cc.length + 1 + 1 + ca.length + 1 + 1 +
          cb.length }) (by simpa using cend)
        exact ⟨_, .step j1 (.one j2), by simp only [next_pc, List.length_append, List.length_cons, List.length_nil]; omega, rfl, rfl, rfl⟩)
    exact Res.prefix (st1.trans (.step s2 (.one s3))) ra' (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      (by simp [hrsp2]) (fun y h => by simp [hmem2 y h])

/-! ### The induction -/

theorem applyOp_cmp_val {op : binop} {va vb : Val} {t : ty} (hop : op ∈ [binop.Lt, .Le, .Gt, .Ge, .Eq, .Ne])
    (hcase : (op ∈ [binop.Lt, .Le, .Gt, .Ge] ∧ ValType va .TNat ∧ ValType vb .TNat) ∨
      (op ∈ [binop.Eq, .Ne] ∧ ValType va t ∧ ValType vb t)) :
    ∃ r, applyOp op va vb = .val (.bool r) := by
  rcases hcase with ⟨h, ha, hb⟩ | ⟨h, ha, hb⟩
  · obtain ⟨a, rfl⟩ := Proofs.Compiler.valType_nat ha; obtain ⟨b, rfl⟩ := Proofs.Compiler.valType_nat hb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    cases t
    · obtain ⟨a, rfl⟩ := Proofs.Compiler.valType_nat ha; obtain ⟨b, rfl⟩ := Proofs.Compiler.valType_nat hb
      rcases h with rfl | rfl <;> exact ⟨_, rfl⟩
    · obtain ⟨a, rfl⟩ := Proofs.Compiler.valType_bool ha; obtain ⟨b, rfl⟩ := Proofs.Compiler.valType_bool hb
      rcases h with rfl | rfl <;> exact ⟨_, rfl⟩
    · rw [Proofs.Compiler.valType_unit ha, Proofs.Compiler.valType_unit hb]
      rcases h with rfl | rfl <;> exact ⟨_, rfl⟩

/-- The code of every well-typed expression does what the expression means. -/
theorem gen_correct {Γ : List (String × ty)} {e : expr} {t : ty} (h : HasType Γ e t) : GenOK st code Γ e := by
  induction h with
  | nat hn => exact gen_nat hn
  | bool => exact gen_bool
  | unit => exact gen_unit
  | var _ => exact gen_var
  | @arith Γ op a b hop hta htb iha ihb =>
    have hne : op ≠ .And ∧ op ≠ .Or := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
      constructor <;> rcases hop with rfl | rfl | rfl | rfl | rfl <;> decide
    refine strict hne hta htb iha ihb fun va vb ha hb m Q nx sp pre => ?_
    obtain ⟨x, rfl⟩ := Proofs.Compiler.valType_nat ha; obtain ⟨y, rfl⟩ := Proofs.Compiler.valType_nat hb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl | rfl
    · exact op_add pre sp
    · exact op_sub pre sp
    · exact op_mul pre sp
    · exact op_divmod (Or.inl rfl) pre sp
    · exact op_divmod (Or.inr rfl) pre sp
  | @cmp Γ op a b hop hta htb iha ihb =>
    have hop' : op ∈ [binop.Lt, .Le, .Gt, .Ge, .Eq, .Ne] := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop ⊢; tauto
    have hne : op ≠ .And ∧ op ≠ .Or := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
      constructor <;> rcases hop with rfl | rfl | rfl | rfl <;> decide
    refine strict hne hta htb iha ihb fun va vb ha hb m Q nx sp pre => ?_
    obtain ⟨r, hr⟩ := applyOp_cmp_val (t := .TNat) hop' (Or.inl ⟨hop, ha, hb⟩)
    exact op_cmp hop' hr pre sp
  | @eq Γ op a b t hop hta htb iha ihb =>
    have hop' : op ∈ [binop.Lt, .Le, .Gt, .Ge, .Eq, .Ne] := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop ⊢; tauto
    have hne : op ≠ .And ∧ op ≠ .Or := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
      constructor <;> rcases hop with rfl | rfl <;> decide
    refine strict hne hta htb iha ihb fun va vb ha hb m Q nx sp pre => ?_
    obtain ⟨r, hr⟩ := applyOp_cmp_val hop' (Or.inr ⟨hop, ha, hb⟩)
    exact op_cmp hop' hr pre sp
  | @logic Γ op a b hop hta htb iha ihb =>
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl | rfl
    · exact gen_and hta htb iha ihb
    · exact gen_or hta htb iha ihb
    · refine strict (by decide) hta htb iha ihb fun va vb ha hb m Q nx sp pre => ?_
      obtain ⟨x, rfl⟩ := Proofs.Compiler.valType_bool ha; obtain ⟨y, rfl⟩ := Proofs.Compiler.valType_bool hb
      exact op_xor pre sp
  | not hta iha => exact gen_not hta iha
  | let_ hta htb iha ihb => exact gen_let hta htb iha ihb
  | @if_ _ _ _ _ t htc _ _ ihc iha ihb => exact gen_if (t := t) htc ihc iha ihb

end Proofs.CompilerC1

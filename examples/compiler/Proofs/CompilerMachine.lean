import Proofs.CompilerW1
/-!
# Proofs: compiler — reasoning about the x86-64 model (for C1)

Runs as sequences of steps, code placed inside a larger program (`Sub`, `Lbl`), and what each
instruction does.
-/
open PDD ml.josc ml.josc.X86 Spec.Compiler Spec.Compiler.X86

namespace Proofs.CompilerMachine

variable {st : Config} {code : List instr}

/-- `n` steps lead from `m` to `m'`, none of them ending the run. -/
inductive Steps (st : Config) (code : List instr) : Nat → Machine → Machine → Prop
  | refl (m : Machine) : Steps st code 0 m m
  | step {n : Nat} {m m1 m2 : Machine} : X86.step st code m = .inl m1 → Steps st code n m1 m2 →
      Steps st code (n + 1) m m2

theorem Steps.trans {n k : Nat} {m1 m2 m3 : Machine} (h1 : Steps st code n m1 m2)
    (h2 : Steps st code k m2 m3) : Steps st code (n + k) m1 m3 := by
  induction h1 with
  | refl => simpa using h2
  | step hs _ ih => rw [Nat.add_right_comm]; exact .step hs (ih h2)

theorem Steps.one {m m1 : Machine} (h : X86.step st code m = .inl m1) : Steps st code 1 m m1 :=
  .step h (.refl _)

theorem run_steps {n : Nat} {m m' : Machine} (h : Steps st code n m m') (f : Nat) :
    run st code (n + f) m = run st code f m' := by
  induction h with
  | refl => simp
  | step hs _ ih => rw [Nat.add_right_comm, run, hs]; exact ih

/-- The run from `m` ends with `s` after at most `n` steps, whatever fuel is left over. -/
def Ends (st : Config) (code : List instr) (m : Machine) (n : Nat) (s : Status) : Prop :=
  ∀ f, run st code (n + f) m = s

theorem ends_of_step {m : Machine} {s : Status} (h : X86.step st code m = .inr s) : Ends st code m 1 s := by
  intro f; rw [Nat.add_comm, run, h]

theorem Ends.steps {n k : Nat} {m m' : Machine} {s : Status} (h1 : Steps st code n m m')
    (h2 : Ends st code m' k s) : Ends st code m (n + k) s := by
  intro f; rw [Nat.add_assoc, run_steps h1]; exact h2 f

theorem Ends.mono {n k : Nat} {m : Machine} {s : Status} (h : Ends st code m n s) (hk : n ≤ k) :
    Ends st code m k s := by
  intro f; have := h (k - n + f); rwa [← Nat.add_assoc, Nat.add_sub_cancel' hk] at this

/-! ## Code inside a program -/

/-- `c` sits in `code` at position `P`. -/
def Sub (code : List instr) (P : Nat) (c : List instr) : Prop :=
  ∀ i, i < c.length → code[P + i]? = c[i]?

theorem sub_append {P : Nat} {l1 l2 : List instr} :
    Sub code P (l1 ++ l2) ↔ Sub code P l1 ∧ Sub code (P + l1.length) l2 := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [h i (by simp; omega), List.getElem?_append_left hi]
    · rw [Nat.add_assoc, h _ (by simp; omega), List.getElem?_append_right (by omega)]; simp
  · rintro ⟨h1, h2⟩ i hi
    by_cases hl : i < l1.length
    · rw [h1 i hl, List.getElem?_append_left hl]
    · have := h2 (i - l1.length) (by simp at hi; omega)
      rw [List.getElem?_append_right (by omega), ← this]; congr 1; omega

theorem sub_cons {P : Nat} {x : instr} {l : List instr} :
    Sub code P (x :: l) ↔ code[P]? = some x ∧ Sub code (P + 1) l := by
  rw [show x :: l = [x] ++ l from rfl, sub_append]
  simp only [List.length_singleton]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by simpa using h1 0 (by simp), h2⟩
  · rintro ⟨h1, h2⟩; refine ⟨fun i hi => ?_, h2⟩
    simp at hi; subst hi; simpa using h1

theorem sub_nil {P : Nat} : Sub code P [] ↔ True := by simp [Sub]

/-- Every label `c` defines is found (by `labelPos`) where `c` defines it. -/
def Lbl (code : List instr) (P : Nat) (c : List instr) : Prop :=
  ∀ i l, c[i]? = some (.Label l) → labelPos code l = some (P + i)

theorem lbl_append {P : Nat} {l1 l2 : List instr} :
    Lbl code P (l1 ++ l2) ↔ Lbl code P l1 ∧ Lbl code (P + l1.length) l2 := by
  constructor
  · intro h
    refine ⟨fun i l hi => ?_, fun i l hi => ?_⟩
    · have hl : i < l1.length := by
        rcases Nat.lt_or_ge i l1.length with h' | h'
        · exact h'
        · rw [List.getElem?_eq_none h'] at hi; cases hi
      exact h i l (by rw [List.getElem?_append_left hl]; exact hi)
    · rw [Nat.add_assoc]; exact h _ l (by rw [List.getElem?_append_right (by omega)]; simpa using hi)
  · rintro ⟨h1, h2⟩ i l hi
    by_cases hl : i < l1.length
    · exact h1 i l (by rwa [List.getElem?_append_left hl] at hi)
    · have := h2 (i - l1.length) l (by rwa [List.getElem?_append_right (by omega)] at hi)
      rw [this]; congr 1; omega

theorem lbl_cons {P : Nat} {x : instr} {l : List instr} :
    Lbl code P (x :: l) ↔ (∀ l', x = .Label l' → labelPos code l' = some P) ∧ Lbl code (P + 1) l := by
  rw [show x :: l = [x] ++ l from rfl, lbl_append]
  simp only [List.length_singleton]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun l' hx => by simpa using h1 0 l' (by simp [hx]), h2⟩
  · rintro ⟨h1, h2⟩; refine ⟨fun i l' hi => ?_, h2⟩
    cases i with
    | zero => simp at hi; simpa using h1 l' hi
    | succ i => simp at hi

theorem lbl_nil {P : Nat} : Lbl code P [] ↔ True := by simp [Lbl]

/-! ## Registers -/

@[simp] theorem setReg_same (m : Machine) (r : reg) (v : BitVec 64) : (setReg m r v).regs r = v := by
  simp [setReg]
@[simp] theorem setReg_other (m : Machine) (r r' : reg) (v : BitVec 64) (h : r' ≠ r) :
    (setReg m r v).regs r' = m.regs r' := by simp [setReg, h]
@[simp] theorem setReg_mem (m : Machine) (r : reg) (v : BitVec 64) : (setReg m r v).mem = m.mem := rfl
@[simp] theorem setReg_pc (m : Machine) (r : reg) (v : BitVec 64) : (setReg m r v).pc = m.pc := rfl
@[simp] theorem setReg_flags (m : Machine) (r : reg) (v : BitVec 64) : (setReg m r v).flags = m.flags := rfl
@[simp] theorem next_regs (m : Machine) : (X86.next m).regs = m.regs := rfl
@[simp] theorem next_mem (m : Machine) : (X86.next m).mem = m.mem := rfl
@[simp] theorem next_pc (m : Machine) : (X86.next m).pc = m.pc + 1 := rfl
@[simp] theorem next_flags (m : Machine) : (X86.next m).flags = m.flags := rfl

/-! ## What each instruction does -/

section steps
variable {m : Machine}

@[simp] theorem read_reg (r : reg) : read st m (.Reg r) = some (m.regs r) := rfl
@[simp] theorem read_imm (n : ML.int) : read st m (.Imm n) = some (imm n) := rfl

/-- The flags after an addition, subtraction or comparison. -/
def addFlags (x y : BitVec 64) : Flags := ⟨some (decide (x.toNat + y.toNat ≥ 2 ^ 64)), some (x + y == 0)⟩
def subFlags (x y : BitVec 64) : Flags := ⟨some (decide (x.toNat < y.toNat)), some (x - y == 0)⟩

theorem step_mov_reg {r : reg} {s : operand} {v : BitVec 64} (hc : code[m.pc]? = some (.Mov (.Reg r) s))
    (hv : read st m s = some v) : X86.step st code m = .inl (X86.next (setReg m r v)) := by
  unfold X86.step; rw [hc]; simp only [hv]; rfl

theorem step_add {r : reg} {s : operand} {y : BitVec 64} (hc : code[m.pc]? = some (.Add (.Reg r) s))
    (hy : read st m s = some y) :
    X86.step st code m = .inl (X86.next (setReg { m with flags := addFlags (m.regs r) y } r (m.regs r + y))) := by
  unfold X86.step; rw [hc]; simp only [hy, read_reg]; rfl

theorem step_sub {r : reg} {s : operand} {y : BitVec 64} (hc : code[m.pc]? = some (.Sub (.Reg r) s))
    (hy : read st m s = some y) :
    X86.step st code m = .inl (X86.next (setReg { m with flags := subFlags (m.regs r) y } r (m.regs r - y))) := by
  unfold X86.step; rw [hc]; simp only [hy, read_reg]; rfl

theorem step_cmp {r : reg} {s : operand} {y : BitVec 64} (hc : code[m.pc]? = some (.Cmp (.Reg r) s))
    (hy : read st m s = some y) :
    X86.step st code m = .inl (X86.next { m with flags := subFlags (m.regs r) y }) := by
  unfold X86.step; rw [hc]; simp only [hy, read_reg]; rfl

theorem step_xor {r : reg} {s : operand} {y : BitVec 64} (hc : code[m.pc]? = some (.Xor (.Reg r) s))
    (hy : read st m s = some y) :
    X86.step st code m = .inl (X86.next (setReg { m with flags := ⟨some false, some (m.regs r ^^^ y == 0)⟩ } r
      (m.regs r ^^^ y))) := by
  unfold X86.step; rw [hc]; simp only [hy, read_reg]; rfl

theorem step_shr1 {r : reg} (hc : code[m.pc]? = some (.Shr1 r)) :
    X86.step st code m = .inl (X86.next { setReg m r (m.regs r >>> 1) with
      flags := ⟨some ((m.regs r).getLsbD 0), some (m.regs r >>> 1 == 0)⟩ }) := by
  unfold X86.step; rw [hc]

theorem step_mul {r : reg} (hc : code[m.pc]? = some (.Mul r)) :
    X86.step st code m = .inl (X86.next { setReg (setReg m .RAX (BitVec.ofNat 64 ((m.regs .RAX).toNat * (m.regs r).toNat)))
      .RDX (BitVec.ofNat 64 ((m.regs .RAX).toNat * (m.regs r).toNat / 2 ^ 64)) with
      flags := ⟨some (decide ((m.regs .RAX).toNat * (m.regs r).toNat ≥ 2 ^ 64)), none⟩ }) := by
  unfold X86.step; rw [hc]

theorem step_div {r : reg} (hc : code[m.pc]? = some (.Div r)) (hd : (m.regs r).toNat ≠ 0)
    (hq : ((m.regs .RDX).toNat * 2 ^ 64 + (m.regs .RAX).toNat) / (m.regs r).toNat < 2 ^ 64) :
    X86.step st code m = .inl (X86.next { setReg (setReg m .RAX
      (BitVec.ofNat 64 (((m.regs .RDX).toNat * 2 ^ 64 + (m.regs .RAX).toNat) / (m.regs r).toNat))) .RDX
      (BitVec.ofNat 64 (((m.regs .RDX).toNat * 2 ^ 64 + (m.regs .RAX).toNat) % (m.regs r).toNat)) with
      flags := ⟨none, none⟩ }) := by
  unfold X86.step; rw [hc]; simp only
  rw [if_neg (by omega)]

theorem step_push {r : reg} (hc : code[m.pc]? = some (.Push r))
    (h : st.lo ≤ m.regs .RSP - 8 ∧ m.regs .RSP - 8 < st.base) :
    X86.step st code m = .inl (X86.next { setReg m .RSP (m.regs .RSP - 8) with
      mem := fun a => if a = m.regs .RSP - 8 then some (m.regs r) else m.mem a }) := by
  unfold X86.step; rw [hc]; simp only [X86.push, h, decide_true, Bool.and_self, ↓reduceIte]

theorem step_pop {r : reg} {v : BitVec 64} (hc : code[m.pc]? = some (.Pop r))
    (hs : valid st m (m.regs .RSP) = true) (hb : m.regs .RSP < st.base) (hv : m.mem (m.regs .RSP) = some v) :
    X86.step st code m = .inl (X86.next (setReg (setReg m .RSP (m.regs .RSP + 8)) r v)) := by
  unfold X86.step; rw [hc]; simp only [hs, hb, decide_true, Bool.and_self, ↓reduceIte, hv]

theorem step_jcc_taken {c : cond} {l : ML.int} {p : Nat} (hc : code[m.pc]? = some (.Jcc c l))
    (hf : holds m.flags c = some true) (hl : labelPos code l = some p) :
    X86.step st code m = .inl { m with pc := p } := by
  unfold X86.step; rw [hc]; simp only [hf, hl]

theorem step_jcc_not {c : cond} {l : ML.int} {p : Nat} (hc : code[m.pc]? = some (.Jcc c l))
    (hf : holds m.flags c = some false) (hl : labelPos code l = some p) :
    X86.step st code m = .inl (X86.next m) := by
  unfold X86.step; rw [hc]; simp only [hf, hl]

theorem step_jmp {l : ML.int} {p : Nat} (hc : code[m.pc]? = some (.Jmp l)) (hl : labelPos code l = some p) :
    X86.step st code m = .inl { m with pc := p } := by
  unfold X86.step; rw [hc]; simp only [hl]

theorem step_label {l : ML.int} (hc : code[m.pc]? = some (.Label l)) : X86.step st code m = .inl (X86.next m) := by
  unfold X86.step; rw [hc]

theorem step_fail {k : ML.int} (hc : code[m.pc]? = some (.Fail k)) : X86.step st code m = .inr (.failed k.toInt) := by
  unfold X86.step; rw [hc]

theorem step_ret (hc : code[m.pc]? = some .Ret) (h : m.regs .RSP = st.base) :
    X86.step st code m = .inr (.halted (m.regs .RAX)) := by
  unfold X86.step; rw [hc]; simp [h]


theorem step_mov_mem {r : reg} {off : ML.int} {s : operand} {v : BitVec 64}
    (hc : code[m.pc]? = some (.Mov (.Mem r off) s)) (hv : read st m s = some v)
    (ha : valid st m (m.regs r + imm off) = true) :
    X86.step st code m = .inl (X86.next { m with mem := (fun a' => if a' = m.regs r + imm off then some v else m.mem a') }) := by
  unfold X86.step; rw [hc]; simp only [hv, X86.write, ha, ↓reduceIte]

theorem read_mem {r : reg} {off : ML.int} (ha : valid st m (m.regs r + imm off) = true) :
    read st m (.Mem r off) = m.mem (m.regs r + imm off) := by
  simp [X86.read, ha]

theorem step_lea {r : reg} {l : ML.int} {p : Nat} (hc : code[m.pc]? = some (.Lea r l))
    (hl : labelPos code l = some p) : X86.step st code m = .inl (X86.next (setReg m r (st.addr p))) := by
  unfold X86.step; rw [hc]; simp only [hl]

theorem step_callmem {r : reg} {off : ML.int} {w : BitVec 64} {p : Nat}
    (hc : code[m.pc]? = some (.CallMem r off)) (hw : read st m (.Mem r off) = some w)
    (hp : codeAt st code w = some p)
    (h : st.lo ≤ m.regs .RSP - 8 ∧ m.regs .RSP - 8 < st.base) :
    X86.step st code m = .inl { setReg m .RSP (m.regs .RSP - 8) with
      mem := (fun a => if a = m.regs .RSP - 8 then some (st.addr (m.pc + 1)) else m.mem a), pc := p } := by
  unfold X86.step; rw [hc]; simp only [hw, hp, X86.push, h, decide_true, Bool.and_self, ↓reduceIte]

theorem step_ret_call {w : BitVec 64} {p : Nat} (hc : code[m.pc]? = some .Ret) (hne : m.regs .RSP ≠ st.base)
    (h : st.lo ≤ m.regs .RSP ∧ m.regs .RSP < st.base) (hw : m.mem (m.regs .RSP) = some w)
    (hp : codeAt st code w = some p) :
    X86.step st code m = .inr (.halted 0) ∨
    X86.step st code m = .inl { setReg m .RSP (m.regs .RSP + 8) with pc := p } := by
  right; unfold X86.step; rw [hc]; simp only [hne, ↓reduceIte, h, decide_true, Bool.and_self, hw, hp]

/-- The instruction at index `p` is found from its address (addresses are distinct). -/
theorem find_range (f : Nat → BitVec 64) (hinj : Function.Injective f) :
    ∀ (n p : Nat), p < n → (List.range n).find? (f · == f p) = some p
  | 0, p, h => by omega
  | n + 1, p, h => by
    rw [List.range_succ, List.find?_append]
    by_cases hp : p < n
    · rw [find_range f hinj n p hp]; rfl
    · have : p = n := by omega
      subst this
      rw [List.find?_eq_none.2 (by intro q hq; simp at hq; simp; intro e; have := hinj e; omega)]
      simp

/-- The instruction at index `p` is found from its address (addresses are distinct). -/
theorem codeAt_addr (hinj : Function.Injective st.addr) {p : Nat} (hp : p < code.length) :
    codeAt st code (st.addr p) = some p := find_range _ hinj _ _ hp

end steps

end Proofs.CompilerMachine

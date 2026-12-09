import Proofs.CompilerSimG
/-!
# Proofs: compiler — C1: calls (milestone 2)
-/
open PDD ml.josc ml.josc.X86 Syntax Spec.Compiler Spec.Compiler.X86 Proofs.CompilerMachine Proofs.CompilerOps
open Closure Proofs.CompilerSim Proofs.CompilerSimA Proofs.CompilerSimB Proofs.CompilerSimC Proofs.CompilerSimD
open Proofs.CompilerSimF Proofs.CompilerSimG

namespace Proofs.CompilerSimH

/-- `stack_check s`: out of memory when `s` more words do not fit above the stack's limit, else on. -/
theorem stack_check_run {g : G} (hG : Glob g) {m : Machine} {sp D : Nat} {slots : ML.int}
    (hw : imm (8 * slots) = BitVec.ofNat 64 (8 * D)) (hD : 8 * D < 2 ^ 62)
    (hc : Sub g.code m.pc (Codegen.stack_check slots)) (hrsp : m.regs .RSP = BitVec.ofNat 64 sp)
    (hrdi : m.regs .RDI = g.st.lo) (hsp : sp < 2 ^ 64) :
    (sp < g.st.lo.toNat + 8 * D ∧ ∃ k, Ends g.st g.code m k (.failed 4)) ∨
    (g.st.lo.toNat + 8 * D ≤ sp ∧ ∃ m', Steps g.st g.code 5 m m' ∧ m'.pc = m.pc + 5 ∧
      (∀ r, r ≠ .RCX → m'.regs r = m.regs r) ∧ m'.mem = m.mem) := by
  simp only [Codegen.stack_check, sub_cons, sub_nil] at hc
  obtain ⟨c0, c1, c2, c3, c4, -⟩ := hc
  have := base_lt g
  have hlo64 : g.st.lo.toNat < 2 ^ 64 := BitVec.isLt _
  have s1 := step_mov_reg (st := g.st) c0 (read_reg .RSP)
  set m1 := X86.next (setReg m .RCX (m.regs .RSP)) with hm1
  have s2 := step_sub (st := g.st) (m := m1) (by simpa [m1] using c1) (read_imm _)
  set m2 := X86.next (setReg { m1 with flags := subFlags (m1.regs .RCX) (imm (8 * slots)) } .RCX
    (m1.regs .RCX - imm (8 * slots))) with hm2
  have hrcx1 : m1.regs .RCX = BitVec.ofNat 64 sp := by simp [m1, hrsp]
  have c2' : g.code[m2.pc]? = some (.Jcc .B Codegen.oom_label) := by simpa [m2, m1] using c2
  have hB2 : holds m2.flags .B = some (decide (sp < 8 * D)) := by
    simp only [m2, next_flags, setReg_flags, holds, subFlags, hrcx1, hw, toNat_ofNat_lt' hsp,
      toNat_ofNat_lt' (show 8 * D < 2 ^ 64 by omega)]
  by_cases hov : sp < 8 * D
  · left
    exact ⟨by omega, _, Ends.steps (.step s1 (.one s2)) (oom_ends hG c2' (by rw [hB2, decide_eq_true hov]))⟩
  · have hrcx2 : m2.regs .RCX = BitVec.ofNat 64 (sp - 8 * D) := by
      simp only [m2, next_regs, setReg_same, hrcx1, hw]; exact ofNat_sub _ _ (by omega) hsp
    have s3 := step_jcc_not (st := g.st) c2' (by rw [hB2, decide_eq_false hov]) (hG.oom.choose_spec.1)
    have s4 := step_cmp (st := g.st) (m := X86.next m2) (by simpa [m2, m1] using c3) (read_reg .RDI)
    set m4 := X86.next { X86.next m2 with flags := subFlags ((X86.next m2).regs .RCX) ((X86.next m2).regs .RDI) }
      with hm4
    have c4' : g.code[m4.pc]? = some (.Jcc .B Codegen.oom_label) := by simpa [m4, m2, m1] using c4
    have hrdi' : (X86.next m2).regs .RDI = g.st.lo := by simp [m2, m1, hrdi]
    have hB4 : holds m4.flags .B = some (decide (sp - 8 * D < g.st.lo.toNat)) := by
      simp only [m4, next_flags, holds, subFlags, next_regs, hrcx2, hrdi', toNat_ofNat_lt' (show sp - 8 * D < 2 ^ 64 by omega)]
    by_cases hlt : sp - 8 * D < g.st.lo.toNat
    · left
      exact ⟨by omega, _, Ends.steps (.step s1 (.step s2 (.step s3 (.one s4))))
        (oom_ends hG c4' (by rw [hB4, decide_eq_true hlt]))⟩
    · right
      have s5 := step_jcc_not (st := g.st) c4' (by rw [hB4, decide_eq_false hlt]) (hG.oom.choose_spec.1)
      refine ⟨by omega, X86.next m4, .step s1 (.step s2 (.step s3 (.step s4 (.one s5)))), by simp [m4, m2, m1],
        fun r hr => ?_, by simp [m4, m2, m1]⟩
      simp [m4, m2, m1, hr]

/-- A call: `k + 1` steps to the callee's start, then a run of the callee with budget `n`. -/
theorem timeout_call {g : G} {m m1 : Machine} {k n : Nat} {P : Prop}
    (hs : Steps g.st g.code (k + 1) m m1)
    (h : run g.st g.code n m1 = .running ∨ (run g.st g.code n m1 = .failed 4 ∧ P)) :
    run g.st g.code (n + 1) m = .running ∨ (run g.st g.code (n + 1) m = .failed 4 ∧ P) := by
  have e := run_steps hs n
  rcases h with h | ⟨h, hp⟩
  · left; rw [h] at e
    exact run_running (n := n + 1) (f := k) (by rw [show n + 1 + k = k + 1 + n by omega]; exact e)
  · have hend : Ends g.st g.code m (k + 1 + n) (.failed 4) := fun f => by
      rw [Nat.add_assoc, run_steps hs]; exact run_stop n m1 _ h (by decide) f
    rcases ends_run hend (n + 1) with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', hp⟩

/-- Steps before an `Out` that keep the frame and the heap's invariants. -/
theorem out_chain {g : G} {Ψ Ψ' : Heap} {m m' : Machine} {P P' : Nat} {out c : List instr}
    {sp R R' d A x n k : Nat} {r r' : Res}
    (hs : Steps g.st g.code k m m') (hg : Grows Ψ Ψ') (hRR : R ≤ R')
    (hrsp : m'.regs .RSP = m.regs .RSP) (hrdi : m'.regs .RDI = m.regs .RDI) (hr8 : m'.regs .R8 = m.regs .R8)
    (hst : ∀ a : BitVec 64, sp ≤ a.toNat → a.toNat < g.st.base.toNat → m'.mem a = m.mem a)
    (hhp : ∀ a : BitVec 64, g.st.hlo.toNat ≤ a.toNat → a.toNat < R → m'.mem a = m.mem a)
    (h : Out g Ψ' m' P' c sp R' d (A + x) n r) (hpc : P' + c.length = P + out.length)
    (hout : r'.out = r.out) (hal : r'.allocs = x + r.allocs) (hdep : r.depth ≤ r'.depth) :
    Out g Ψ m P out sp R d A n r' := by
  have hoom : OomC g d (A + x) r → OomC g d A r' := by
    unfold OomC; rw [hal, ← Nat.add_assoc]
    rintro (h | h)
    · left; exact lt_of_lt_of_le h (Nat.mul_le_mul_left _ (by omega))
    · right; exact h
  unfold Out at h ⊢
  rw [hout]
  cases ho : r.out with
  | val v =>
    rw [ho] at h
    rcases h with ⟨k1, m1, Ψ1, R1, hs1, hpc1, hrel, hg1, hh, h1, h2, h3, hrsi, hrsp1, hrdi1, hr81, hst1, hhp1⟩ |
      ⟨k1, he, hoo⟩
    · left
      refine ⟨k + k1, m1, Ψ1, R1, hs.trans hs1, by rw [hpc1, hpc], hrel, grows_trans hg hg1, hh, by omega, h2,
        by rw [hal, ← Nat.add_assoc]; exact h3, hrsi, by rw [hrsp1, hrsp], by rw [hrdi1, hrdi], by rw [hr81, hr8],
        fun a h0 h1' => by rw [hst1 a h0 h1', hst a h0 h1'], fun a h0 h1' => by rw [hhp1 a h0 (by omega), hhp a h0 h1']⟩
    · right; exact ⟨k + k1, Ends.steps hs he, hoom hoo⟩
  | err e =>
    rw [ho] at h
    obtain ⟨k1, h | ⟨he, hoo⟩⟩ := h
    · exact ⟨k + k1, Or.inl (Ends.steps hs h)⟩
    · exact ⟨k + k1, Or.inr ⟨Ends.steps hs he, hoom hoo⟩⟩
  | timeout =>
    rw [ho] at h
    rcases timeout_of_steps hs h with h' | ⟨h', hp⟩
    · exact Or.inl h'
    · exact Or.inr ⟨h', hoom hp⟩
  | wrong => rw [ho] at h; exact h.elim

/-! ## The call -/

theorem ne_ofNat {a : BitVec 64} {c : Nat} (hc : c < 2 ^ 64) (h : a.toNat ≠ c) : a ≠ BitVec.ofNat 64 c := by
  intro e; subst e; rw [toNat_ofNat_lt' hc] at h; exact h rfl

/-- `call [r9 + 8]` with the stack pointer at `sp`: the return address pushed, at the code. -/
theorem step_call' {g : G} (hG : Glob g) {m : Machine} {sp Q : Nat}
    (hc : g.code[m.pc]? = some (.CallMem .R9 8)) (hrsp : m.regs .RSP = BitVec.ofNat 64 sp)
    (h8 : g.st.lo.toNat + 8 ≤ sp) (hb : sp ≤ g.st.base.toNat)
    (hw : read g.st m (.Mem .R9 8) = some (g.st.addr Q)) (hQ : Q < g.code.length) :
    X86.step g.st g.code m = .inl { setReg m .RSP (BitVec.ofNat 64 (sp - 8)) with
      mem := upd m.mem (sp - 8) (g.st.addr (m.pc + 1)), pc := Q } := by
  have := base_lt g
  have e : m.regs .RSP - 8 = BitVec.ofNat 64 (sp - 8) := by
    rw [hrsp]; exact ofNat_sub sp 8 (by omega) (by omega)
  rw [step_callmem hc hw (codeAt_addr hG.inj hQ) (by
    rw [e]; simp only [BitVec.le_def, BitVec.lt_def, toNat_ofNat_lt' (show sp - 8 < 2 ^ 64 by omega)]; omega)]
  rw [e]; rfl

theorem oomC_call {g : G} {d A : Nat} {r : Res} (h : OomC g (d + 1) A r) :
    OomC g d A { r with depth := r.depth + 1 } := by
  unfold OomC at h ⊢
  rcases h with h | h
  · left; show _ < (8 * g.N + 24) * (d + (r.depth + 1) + 1)
    rw [show d + (r.depth + 1) + 1 = d + 1 + r.depth + 1 by omega]; exact h
  · right; exact h

/-- A call whose callee errs, runs out of budget or of memory. -/
theorem out_call {g : G} {Ψ Ψ' : Heap} {mc m5 : Machine} {P P' : Nat} {out c : List instr}
    {sp sp' R R' d A A' mb k : Nat} {r : Res} (hs : Steps g.st g.code (k + 1) mc m5)
    (h : Out g Ψ' m5 P' c sp' R' (d + 1) A' mb r) (hne : ∀ v, r.out ≠ .val v) (hA : A' = A) :
    Out g Ψ mc P out sp R d A (mb + 1) { r with depth := r.depth + 1 } := by
  subst hA
  unfold Out at h ⊢
  dsimp only
  cases ho : r.out with
  | val v => exact absurd ho (hne v)
  | err e =>
    rw [ho] at h
    obtain ⟨k1, h1 | ⟨he, hoo⟩⟩ := h
    · exact ⟨_, Or.inl (Ends.steps hs h1)⟩
    · exact ⟨_, Or.inr ⟨Ends.steps hs he, oomC_call hoo⟩⟩
  | timeout =>
    rw [ho] at h
    rcases h with h | ⟨h, hp⟩
    · exact timeout_call hs (Or.inl h)
    · exact timeout_call hs (Or.inr ⟨h, oomC_call hp⟩)
  | wrong => rw [ho] at h; exact h.elim

/-- Calling a closure block at `p` with an argument word: the callee's body runs with budget `mb`. -/
theorem call_blk {g : G} (hG : Glob g) {mb : Nat} (hsim : SimAt g mb) {Ψ : Heap} {mc : Machine}
    {sp R d A p : Nat} {envB : List (String × Val)} {x : String} {b : expr} {Γ' : List (String × ty)}
    {ta tr : ty} {va : Val} {wa : BitVec 64}
    (hblk : Blk g Ψ mc.mem R p envB x b) (henvB : EnvType envB Γ') (htyb : HasType ((x, ta) :: Γ') b tr)
    (hva : ValType va ta) (hrel : Rel Ψ va wa)
    (hc : g.code[mc.pc]? = some (.CallMem .R9 8)) (hpcl : mc.pc + 1 < g.code.length)
    (hr9 : mc.regs .R9 = BitVec.ofNat 64 p) (hrax : mc.regs .RAX = wa)
    (hrsp : mc.regs .RSP = BitVec.ofNat 64 sp) (hrsi : mc.regs .RSI = BitVec.ofNat 64 R)
    (hr8 : mc.regs .R8 = g.st.hhi) (hrdi : mc.regs .RDI = g.st.lo)
    (hheap : HeapOK g Ψ mc.mem R) (hR : g.st.hlo.toNat ≤ R ∧ R ≤ g.st.hhi.toNat)
    (hA : R - g.st.hlo.toNat ≤ (8 * g.N + 16) * A)
    (hsp1 : g.st.lo.toNat + 8 ≤ sp) (hsp2 : sp ≤ g.st.base.toNat)
    (hacc : g.st.base.toNat - sp ≤ (8 * g.N + 24) * d + 8 * g.N + 16) :
    Out g Ψ mc mc.pc [.CallMem .R9 8] sp R d A (mb + 1)
      { exec mb ((x, va) :: envB) b with depth := (exec mb ((x, va) :: envB) b).depth + 1 } := by
  obtain ⟨hp0, hpR, ⟨k, Q, ⟨cs, hpre, hk⟩, hQ, hw⟩, hf⟩ := hblk
  obtain ⟨Q', next, cb, n1, hQ', hgen, hsubQ, hbndb, hdepb⟩ := hG.codes k x _ hk
  obtain rfl : Q = Q' := Option.some.inj (hQ.symm.trans hQ')
  have := base_lt g; have := hhi_lt g; have hsm := hG.small
  have hlo64 : g.st.lo.toNat < 2 ^ 64 := BitVec.isLt _
  have hD := Proofs.CompilerBound.depth_eq (cc [x] (Closure.remove x (Closure.fv b)) cs b).1 (by omega)
  simp only [List.append_assoc, sub_append, sub_cons, sub_nil, List.length_cons, List.length_nil,
    List.length_append] at hsubQ
  obtain ⟨⟨clab, -⟩, hssc, ⟨cp9, cpax, -⟩, hscb, cadd, cret, -⟩ := hsubQ
  have hsc5 : (Codegen.stack_check (2 + Codegen.depth (cc [x] (Closure.remove x (Closure.fv b)) cs b).1)).length = 5 :=
    rfl
  rw [hsc5] at cp9 cpax hscb cadd cret
  have hQl : Q < g.code.length := Proofs.CompilerLabels.lt_of_get clab
  have hgood := Proofs.Compiler.exec_good mb ((x, va) :: envB) ((x, ta) :: Γ') b tr (.cons hva henvB) htyb
  -- the call and the code's label
  have hrd : read g.st mc (.Mem .R9 8) = some (g.st.addr Q) := by
    rw [read_heap hr9 (imm_lit 8 (by norm_num)) hp0 (by omega)]; exact hw
  have s1 := step_call' hG hc hrsp hsp1 hsp2 hrd hQl
  set m1 : Machine := { setReg mc .RSP (BitVec.ofNat 64 (sp - 8)) with
    mem := upd mc.mem (sp - 8) (g.st.addr (mc.pc + 1)), pc := Q } with hm1
  have s2 := step_label (st := g.st) (m := m1) (by simp only [m1]; exact clab)
  -- the stack check
  have hw2 : imm (8 * (2 + Codegen.depth (cc [x] (Closure.remove x (Closure.fv b)) cs b).1)) =
      BitVec.ofNat 64 (8 * (2 + Proofs.CompilerBound.dep (cc [x] (Closure.remove x (Closure.fv b)) cs b).1)) :=
    imm8 _ _ (by
      rw [Proofs.CompilerCount.toInt_add _ _ (by rw [Proofs.CompilerCount.toInt_lit 2 (by norm_num), hD]; omega),
        Proofs.CompilerCount.toInt_lit 2 (by norm_num), hD]; push_cast; ring) (by omega)
  rcases stack_check_run hG (m := X86.next m1) (sp := sp - 8) hw2 (by omega) (sub_at hssc (by simp [m1]))
      (by simp [m1]) (by simp [m1, hrdi]) (by omega) with ⟨hlt, k3, he⟩ | ⟨hge, m3, hs3, hpc3, hregs3, hmem3⟩
  · refine out_oom (Ends.steps (.step s1 (.one s2)) he) (Or.inl ?_) (good_ne_wrong hgood)
    show g.st.base.toNat - g.st.lo.toNat < (8 * g.N + 24) * (d + ((exec mb ((x, va) :: envB) b).depth + 1) + 1)
    have h1 : (8 * g.N + 24) * (d + 2) ≤
        (8 * g.N + 24) * (d + ((exec mb ((x, va) :: envB) b).depth + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (8 * g.N + 24) * (d + 2) = (8 * g.N + 24) * d + (16 * g.N + 48) := by ring
    omega
  -- the frame: argument and closure pushed
  have hrsp3 : m3.regs .RSP = BitVec.ofNat 64 (sp - 8) := by rw [hregs3 _ (by decide)]; simp [m1]
  have c4 : g.code[m3.pc]? = some (.Push .R9) := by
    rw [hpc3]; simp only [next_pc, m1]; exact get_at cp9 (by omega)
  have s4 := step_pushM (g := g) c4 hrsp3 (by omega) (by omega)
  set m4 := pushM m3 (sp - 8) (m3.regs .R9) with hm4
  have c5 : g.code[m4.pc]? = some (.Push .RAX) := by
    simp only [m4, pushM_pc, hpc3, next_pc, m1]; exact get_at cpax (by omega)
  have s5 := step_pushM (g := g) (sp := sp - 8 - 8) c5 (pushM_rsp _ _ _) (by omega) (by omega)
  set m5 := pushM m4 (sp - 8 - 8) (m4.regs .RAX) with hm5
  have hr3 : ∀ r, r ≠ .RCX → r ≠ .RSP → m3.regs r = mc.regs r := by
    intro r h1 h2; rw [hregs3 r h1]; simp [m1, h2]
  have hr5 : ∀ r, r ≠ .RCX → r ≠ .RSP → m5.regs r = mc.regs r := by
    intro r h1 h2; rw [pushM_regs _ _ _ _ h2, pushM_regs _ _ _ _ h2, hr3 r h1 h2]
  have hmem5 : ∀ a : BitVec 64, a.toNat ≠ sp - 8 → a.toNat ≠ sp - 8 - 8 → a.toNat ≠ sp - 8 - 8 - 8 →
      m5.mem a = mc.mem a := by
    intro a h1 h2 h3
    simp only [m5, m4, pushM, next_mem]
    rw [if_neg (ne_ofNat (by omega) h3), if_neg (ne_ofNat (by omega) h2), hmem3]
    simp only [next_mem, m1]; exact upd_other (by omega) h1
  have hheapm : ∀ a : BitVec 64, g.st.hlo.toNat ≤ a.toNat → a.toNat < g.st.hhi.toNat → m5.mem a = mc.mem a := by
    intro a h0 h1; apply hmem5 <;> rcases hG.disj with h | h <;> omega
  have hk5 : KeepH g R mc.mem m5.mem := fun a h0 h1 => hheapm a h0 (by omega)
  have ctxB : Ctx g Ψ ((x, va) :: envB) [x] (Closure.remove x (Closure.fv b)) [some x, none] (sp - 8 - 8 - 8) m5 R := by
    refine ⟨by simp [m5], by simp; omega, fun y hy => ?_, fun _ => ?_, heapOK_keep hheap hk5 hR.2 (le_refl _),
      by rw [hr5 _ (by decide) (by decide)]; exact hrsi, hR, by rw [hr5 _ (by decide) (by decide)]; exact hr8,
      by rw [hr5 _ (by decide) (by decide)]; exact hrdi⟩
    · simp only [List.mem_singleton] at hy; subst hy
      refine ⟨0, va, wa, by simp [slotN], by simp [List.lookup], ?_, hrel⟩
      rw [show sp - 8 - 8 - 8 + 8 * 0 = sp - 8 - 8 - 8 by omega, pushM_word _ _ _ _ (by omega) (by omega),
        if_pos (by omega), pushM_regs _ _ _ _ (by decide), hr3 _ (by decide) (by decide), hrax]
    · refine ⟨p, by simp, ?_, hp0, hpR, fun i y hy hyL => ?_⟩
      · simp only [List.length_cons, List.length_nil]
        rw [show sp - 8 - 8 - 8 + 8 * (0 + 1 + 1 - 1) = sp - 8 - 8 by omega, pushM_word _ _ _ _ (by omega) (by omega),
          if_neg (by omega), pushM_word _ _ _ _ (by omega) (by omega), if_pos rfl, hr3 _ (by decide) (by decide), hr9]
      · obtain ⟨u, fw, hu, hfw, hr⟩ := hf i y hy
        have hi := (List.getElem?_eq_some_iff.1 hy).1
        have hyx : y ≠ x := fun e => hyL (by simp [e])
        refine ⟨u, fw, by simp only [List.lookup, show (y == x) = false from by simpa using hyx]; exact hu, ?_, hr⟩
        unfold word at hfw ⊢
        rw [hheapm _ (by rw [toNat_ofNat_lt' (by omega)]; omega) (by rw [toNat_ofNat_lt' (by omega)]; omega)]
        exact hfw
  have hm5pc : m5.pc = Q + 1 + 5 + 2 := by simp [m5, m4, hpc3, m1]
  have hout := hsim ((x, ta) :: Γ') b tr htyb ((x, va) :: envB) (.cons hva henvB) [x]
    (Closure.remove x (Closure.fv b)) cs hpre
    (fun y hy => by
      by_cases hyx : y = x
      · exact Or.inl (by simp [hyx])
      · exact Or.inr ((Proofs.CompilerScope.mem_remove y x _).2 ⟨hy, hyx⟩))
    hbndb [some x, none] next cb n1 Ψ m5 (sp - 8 - 8 - 8) R (d + 1) A hgen ctxB
    (sub_at hscb (by rw [hm5pc])) (by have := Proofs.CompilerLabels.lt_of_get cret; rw [hm5pc]; omega)
    (by omega) (by simp; omega) (by simp only [List.length_cons, List.length_nil]; have e : (8 * g.N + 24) * (d + 1) = (8 * g.N + 24) * d + (8 * g.N + 24) := (by ring); omega) hA
  have hpre5 := Steps.step s1 (.step s2 (hs3.trans (.step s4 (.one s5))))
  cases hr : (exec mb ((x, va) :: envB) b).out with
  | val v =>
    rcases out_val hr hout with ⟨k6, m6, Ψ2, R2, hp⟩ | ⟨k6, he, ho⟩
    · obtain ⟨hs6, hpc6, hrel6, hg6, hheap6, hRR6, hR6, hA6, hrsi6, hrsp6, hrdi6, hr86, hst6, hhp6⟩ := hp
      have c7 : g.code[m6.pc]? = some (.Add (.Reg .RSP) (.Imm 16)) := by
        rw [hpc6, hm5pc]; exact get_at cadd (by omega)
      obtain ⟨m7, s7, hpc7, hrsp7, hregs7, hmem7⟩ := step_add_rsp (g := g) (sp := sp - 8) (k := 2) c7
        (imm_lit 16 (by norm_num)) (by rw [hrsp6]; simp only [m5, pushM_rsp]; congr 1 <;> omega) (by omega) (by omega)
      have c8 : g.code[m7.pc]? = some .Ret := by rw [hpc7, hpc6, hm5pc]; exact get_at cret (by omega)
      have hv8 : m7.mem (m7.regs .RSP) = some (g.st.addr (mc.pc + 1)) := by
        rw [hrsp7, hmem7, hst6 _ (by rw [toNat_ofNat_lt' (by omega)]; omega) (by rw [toNat_ofNat_lt' (by omega)]; omega)]
        simp only [m5, m4, pushM, next_mem]
        rw [if_neg (ne_ofNat (by omega) (by rw [toNat_ofNat_lt' (by omega)]; omega)),
          if_neg (ne_ofNat (by omega) (by rw [toNat_ofNat_lt' (by omega)]; omega)), hmem3]
        simp [m1, upd]
      have hne : m7.regs .RSP ≠ g.st.base := by
        rw [hrsp7]; intro e; have := congrArg BitVec.toNat e; rw [toNat_ofNat_lt' (by omega)] at this; omega
      have hin : g.st.lo ≤ m7.regs .RSP ∧ m7.regs .RSP < g.st.base := by
        rw [hrsp7, BitVec.le_def, BitVec.lt_def, toNat_ofNat_lt' (by omega)]; omega
      have s8 : X86.step g.st g.code m7 = .inl { setReg m7 .RSP (m7.regs .RSP + 8) with pc := mc.pc + 1 } := by
        unfold X86.step; rw [c8]
        simp only [hne, ↓reduceIte, hin, decide_true, Bool.and_self, hv8, codeAt_addr hG.inj hpcl]
      have hrsp8 : (setReg m7 .RSP (m7.regs .RSP + 8)).regs .RSP = BitVec.ofNat 64 sp := by
        rw [setReg_same, hrsp7, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ofNat_add_ofNat]; congr 1; omega
      refine out_of_post (v := v) hr ⟨hpre5.trans (hs6.trans (.step s7 (.one s8))), by simp, ?_, hg6, ?_, hRR6,
        hR6, hA6, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show Rel Ψ2 v ((setReg m7 .RSP (m7.regs .RSP + 8)).regs .RAX)
        rw [setReg_other _ _ _ _ (by decide), hregs7 _ (by decide)]; exact hrel6
      · show HeapOK g Ψ2 m7.mem R2
        rw [hmem7]; exact hheap6
      · show (setReg m7 .RSP (m7.regs .RSP + 8)).regs .RSI = _
        rw [setReg_other _ _ _ _ (by decide), hregs7 _ (by decide)]; exact hrsi6
      · show (setReg m7 .RSP (m7.regs .RSP + 8)).regs .RSP = _
        rw [hrsp8, hrsp]
      · show (setReg m7 .RSP (m7.regs .RSP + 8)).regs .RDI = _
        rw [setReg_other _ _ _ _ (by decide), hregs7 _ (by decide), hrdi6, hr5 _ (by decide) (by decide)]
      · show (setReg m7 .RSP (m7.regs .RSP + 8)).regs .R8 = _
        rw [setReg_other _ _ _ _ (by decide), hregs7 _ (by decide), hr86, hr5 _ (by decide) (by decide)]
      · intro a h0 h1
        show m7.mem a = mc.mem a
        rw [hmem7, hst6 a (by omega) h1, hmem5 a (by omega) (by omega) (by omega)]
      · intro a h0 h1
        show m7.mem a = mc.mem a
        rw [hmem7, hhp6 a h0 h1, hheapm a h0 (by omega)]
    · exact out_oom (Ends.steps hpre5 he) (oomC_call ho) (by simp [hr])
  | _ => exact out_call hpre5 hout (by simp [hr]) rfl

end Proofs.CompilerSimH

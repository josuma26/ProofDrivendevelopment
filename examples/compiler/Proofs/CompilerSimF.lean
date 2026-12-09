import Proofs.CompilerSimE
/-!
# Proofs: compiler — C1: allocating closures (milestone 2)
-/
open PDD ml.josc ml.josc.X86 Syntax Spec.Compiler Spec.Compiler.X86 Proofs.CompilerMachine Proofs.CompilerOps
open Closure Proofs.CompilerSim Proofs.CompilerSimA Proofs.CompilerSimB Proofs.CompilerSimC Proofs.CompilerSimD

namespace Proofs.CompilerSimF

/-- A taken jump to the out-of-memory stub ends the run with code 4. -/
theorem oom_ends {g : G} (hG : Glob g) {m : Machine} {c : cond}
    (hc : g.code[m.pc]? = some (.Jcc c Codegen.oom_label)) (hf : holds m.flags c = some true) :
    Ends g.st g.code m 3 (.failed 4) := by
  obtain ⟨q, hq, hl, hf4⟩ := hG.oom
  have s1 := step_jcc_taken (st := g.st) hc hf hq
  have s2 := step_label (st := g.st) (m := { m with pc := q }) hl
  have s3 := step_fail (st := g.st) (m := X86.next { m with pc := q }) (by simpa using hf4)
  have e : ((4 : ML.int).toInt) = 4 := by decide
  have h := Ends.steps (.one s1) (Ends.steps (.one s2) (ends_of_step s3))
  rw [e] at h; exact h

/-- `heap_check w`: out of memory when `w` words do not fit below the heap's end, else on. -/
theorem heap_check_run {g : G} (hG : Glob g) {m : Machine} {R w : Nat} {words : ML.int}
    (hw : imm (8 * words) = BitVec.ofNat 64 (8 * w)) (hw' : 8 * w < 2 ^ 62)
    (hc : Sub g.code m.pc (Codegen.heap_check words)) (hrsi : m.regs .RSI = BitVec.ofNat 64 R)
    (hr8 : m.regs .R8 = g.st.hhi) (hR : R ≤ g.st.hhi.toNat) :
    (g.st.hhi.toNat < R + 8 * w ∧ ∃ k, Ends g.st g.code m k (.failed 4)) ∨
    (R + 8 * w ≤ g.st.hhi.toNat ∧ ∃ m', Steps g.st g.code 5 m m' ∧ m'.pc = m.pc + 5 ∧
      (∀ r, r ≠ .RCX → m'.regs r = m.regs r) ∧ m'.mem = m.mem) := by
  simp only [Codegen.heap_check, sub_cons, sub_nil] at hc
  obtain ⟨c0, c1, c2, c3, c4, -⟩ := hc
  have := hhi_lt g
  have s1 := step_mov_reg (st := g.st) c0 (read_reg .RSI)
  set m1 := X86.next (setReg m .RCX (m.regs .RSI)) with hm1
  have s2 := step_add (st := g.st) (m := m1) (by simpa [m1] using c1) (read_imm _)
  set m2 := X86.next (setReg { m1 with flags := addFlags (m1.regs .RCX) (imm (8 * words)) } .RCX
    (m1.regs .RCX + imm (8 * words))) with hm2
  have hrcx1 : m1.regs .RCX = BitVec.ofNat 64 R := by simp [m1, hrsi]
  have hrcx2 : m2.regs .RCX = BitVec.ofNat 64 (R + 8 * w) := by
    simp only [m2, next_regs, setReg_same, hrcx1, hw, ofNat_add_ofNat]
  have c2' : g.code[m2.pc]? = some (.Jcc .B Codegen.oom_label) := by simpa [m2, m1] using c2
  have hB2 : holds m2.flags .B = some (decide (2 ^ 64 ≤ R + 8 * w)) := by
    simp only [m2, next_flags, setReg_flags, holds, addFlags, hrcx1, hw, toNat_ofNat_lt' (show R < 2 ^ 64 by omega),
      toNat_ofNat_lt' (show 8 * w < 2 ^ 64 by omega), ge_iff_le]
  by_cases hov : 2 ^ 64 ≤ R + 8 * w
  · left
    refine ⟨by omega, _, Ends.steps (.step s1 (.one s2)) (oom_ends hG c2' (by rw [hB2, decide_eq_true hov]))⟩
  · have s3 := step_jcc_not (st := g.st) c2' (by rw [hB2, decide_eq_false hov]) (hG.oom.choose_spec.1)
    have s4 := step_cmp (st := g.st) (m := X86.next m2) (by simpa [m2, m1] using c3) (read_reg .R8)
    set m4 := X86.next { X86.next m2 with flags := subFlags ((X86.next m2).regs .RCX) ((X86.next m2).regs .R8) }
      with hm4
    have c4' : g.code[m4.pc]? = some (.Jcc .A Codegen.oom_label) := by simpa [m4, m2, m1] using c4
    have hr8' : (X86.next m2).regs .R8 = g.st.hhi := by simp [m2, m1, hr8]
    have hA4 : holds m4.flags .A = some (decide (g.st.hhi.toNat < R + 8 * w)) := by
      simp only [m4, next_flags, holds, subFlags, next_regs, hrcx2, hr8', sub_beq_zero,
        toNat_ofNat_lt' (show R + 8 * w < 2 ^ 64 by omega)]
      by_cases h1 : R + 8 * w < g.st.hhi.toNat
      · have h2 : BitVec.ofNat 64 (R + 8 * w) ≠ g.st.hhi := by
          intro e; rw [← e, toNat_ofNat_lt' (show R + 8 * w < 2 ^ 64 by omega)] at h1; omega
        simp [h1, h2]; omega
      · by_cases h3 : R + 8 * w = g.st.hhi.toNat
        · have h2 : BitVec.ofNat 64 (R + 8 * w) = g.st.hhi := by
            apply BitVec.eq_of_toNat_eq; rw [toNat_ofNat_lt' (show R + 8 * w < 2 ^ 64 by omega)]; exact h3
          simp [h1, h2]; omega
        · have h2 : BitVec.ofNat 64 (R + 8 * w) ≠ g.st.hhi := by
            intro e; rw [← e, toNat_ofNat_lt' (show R + 8 * w < 2 ^ 64 by omega)] at h3; exact h3 rfl
          simp [h1, h2]; omega
    by_cases hgt : g.st.hhi.toNat < R + 8 * w
    · left
      exact ⟨hgt, _, Ends.steps (.step s1 (.step s2 (.step s3 (.one s4)))) (oom_ends hG c4' (by rw [hA4]; simp [hgt]))⟩
    · right
      have s5 := step_jcc_not (st := g.st) c4' (by rw [hA4]; simp [hgt]) (hG.oom.choose_spec.1)
      refine ⟨by omega, X86.next m4, .step s1 (.step s2 (.step s3 (.step s4 (.one s5)))), by simp [m4, m2, m1],
        fun r hr => ?_, by simp [m4, m2, m1]⟩
      simp [m4, m2, m1, hr]

/-! ## Writing the heap -/

/-- The memory after writing `v` at address `a`. -/
def upd (mm : BitVec 64 → Option (BitVec 64)) (a : Nat) (v : BitVec 64) : BitVec 64 → Option (BitVec 64) :=
  fun a' => if a' = BitVec.ofNat 64 a then some v else mm a'

theorem upd_other {mm : BitVec 64 → Option (BitVec 64)} {a : Nat} {v : BitVec 64} {a' : BitVec 64}
    (ha : a < 2 ^ 64) (h : a'.toNat ≠ a) : upd mm a v a' = mm a' := by
  unfold upd; rw [if_neg]; intro e; subst e; rw [toNat_ofNat_lt' ha] at h; exact h rfl

theorem word_upd_same {mm : BitVec 64 → Option (BitVec 64)} {a : Nat} {v : BitVec 64} :
    word (upd mm a v) a = some v := by simp [word, upd]

/-- `mov [r + off], s` inside the heap. -/
theorem step_store {g : G} {m : Machine} {r s : reg} {off : ML.int} {P o : Nat}
    (hc : g.code[m.pc]? = some (.Mov (.Mem r off) (.Reg s))) (hr : m.regs r = BitVec.ofNat 64 P)
    (ho : imm off = BitVec.ofNat 64 o) (h1 : g.st.hlo.toNat ≤ P + o) (h2 : P + o + 8 ≤ g.st.hhi.toNat) :
    X86.step g.st g.code m = .inl (X86.next { m with mem := upd m.mem (P + o) (m.regs s) }) := by
  have := hhi_lt g
  have e : m.regs r + imm off = BitVec.ofNat 64 (P + o) := by rw [hr, ho, ofNat_add_ofNat]
  have hs := step_mov_mem (st := g.st) hc (read_reg s) (by
    rw [e]; simp only [valid, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    right; rw [BitVec.le_def, toNat_ofNat_lt' (by omega)]; omega)
  rw [hs, e]; rfl

/-- A frame survives changes of other registers and of memory in the heap at or above `R`. -/
theorem ctx_outside {g : G} (hG : Glob g) {Ψ : Heap} {env : List (String × Val)} {L C : List String}
    {names : List (Option String)} {sp R : Nat} {m m' : Machine} (hctx : Ctx g Ψ env L C names sp m R)
    (hlo : g.st.lo.toNat ≤ sp)
    (hrsp : m'.regs .RSP = m.regs .RSP) (hrsi : m'.regs .RSI = m.regs .RSI) (hr8 : m'.regs .R8 = m.regs .R8)
    (hrdi : m'.regs .RDI = m.regs .RDI)
    (hm : ∀ a : BitVec 64, a.toNat < R ∨ g.st.hhi.toNat ≤ a.toNat → m'.mem a = m.mem a) :
    Ctx g Ψ env L C names sp m' R := by
  have := base_lt g; have := hhi_lt g; have htop := hctx.top; have hR := hctx.hR
  have wst : ∀ i, i < names.length → word m'.mem (sp + 8 * i) = word m.mem (sp + 8 * i) := by
    intro i hi; unfold word; apply hm; rw [toNat_ofNat_lt' (by omega)]; rcases hG.disj with h | h <;> omega
  have hk : KeepH g R m.mem m'.mem := fun a _ h1 => hm a (Or.inl h1)
  refine ⟨by rw [hrsp]; exact hctx.rsp, htop, fun y hy => ?_, fun hC => ?_,
    heapOK_keep hctx.heap hk hR.2 (le_refl _), by rw [hrsi]; exact hctx.rsi, hR, by rw [hr8]; exact hctx.r8,
    by rw [hrdi]; exact hctx.rdi⟩
  · obtain ⟨i, u, w, hi, hu, hw, hr⟩ := hctx.locs y hy
    exact ⟨i, u, w, hi, hu, by rw [wst i (slotN_lt hi)]; exact hw, hr⟩
  · obtain ⟨p, hne, hp, hp0, hpR, hf⟩ := hctx.caps hC
    have hpos : 0 < names.length := by cases names; exact absurd rfl hne; simp
    refine ⟨p, hne, by rw [wst _ (by omega)]; exact hp, hp0, hpR, fun i y hy hyL => ?_⟩
    obtain ⟨u, w, hu, hw, hr⟩ := hf i y hy hyL
    have hi := (List.getElem?_eq_some_iff.1 hy).1
    refine ⟨u, w, hu, ?_, hr⟩
    unfold word at hw ⊢; rw [hm _ (Or.inl (by rw [toNat_ofNat_lt' (by omega)]; omega))]
    exact hw

/-- The block's head: its header word and the address of code `k`. -/
theorem block_head_run {g : G} {m : Machine} {R : Nat} {k n : ML.int} {Q : Nat}
    (hc : Sub g.code m.pc (Codegen.block_head k n)) (hrsi : m.regs .RSI = BitVec.ofNat 64 R)
    (hR1 : g.st.hlo.toNat ≤ R) (hR2 : R + 16 ≤ g.st.hhi.toNat)
    (hQ : labelPos g.code (Codegen.first_label + k) = some Q) :
    ∃ m', Steps g.st g.code 4 m m' ∧ m'.pc = m.pc + 4 ∧ (∀ r, r ≠ .RCX → m'.regs r = m.regs r) ∧
      word m'.mem (R + 8) = some (g.st.addr Q) ∧
      (∀ a : BitVec 64, a.toNat ≠ R → a.toNat ≠ R + 8 → m'.mem a = m.mem a) := by
  simp only [Codegen.block_head, sub_cons, sub_nil] at hc
  obtain ⟨c0, c1, c2, c3, -⟩ := hc
  have := hhi_lt g
  have s1 := step_mov_reg (st := g.st) c0 (read_imm _)
  set m1 := X86.next (setReg m .RCX (imm (Codegen.header (1 + n)))) with hm1
  have s2 := step_store (g := g) (m := m1) (r := .RSI) (P := R) (o := 0) (by simpa [m1] using c1)
    (by simp [m1, hrsi]) (imm_lit 0 (by norm_num)) (by omega) (by omega)
  set m2 := X86.next { m1 with mem := upd m1.mem (R + 0) (m1.regs .RCX) } with hm2
  have s3 := step_lea (st := g.st) (m := m2) (by simpa [m2, m1] using c2) hQ
  set m3 := X86.next (setReg m2 .RCX (g.st.addr Q)) with hm3
  have s4 := step_store (g := g) (m := m3) (r := .RSI) (P := R) (o := 8) (by simpa [m3, m2, m1] using c3)
    (by simp [m3, m2, m1, hrsi]) (imm_lit 8 (by norm_num)) (by omega) (by omega)
  refine ⟨_, .step s1 (.step s2 (.step s3 (.one s4))), by simp [m3, m2, m1], fun r hr => by simp [m3, m2, m1, hr],
    by simp only [next_mem, word_upd_same, m3, next_regs, setReg_same], fun a h1 h2 => ?_⟩
  simp only [next_mem, m3, m2, m1, setReg_mem]
  rw [upd_other (by omega) h2, upd_other (by omega) (by omega)]

theorem off_toInt {jj : ML.int} {j : Nat} (hj : jj.toInt = j) (hb : j < 2 ^ 30) :
    ((16 : ML.int) + 8 * jj).toInt = 16 + 8 * j := by
  have h8 : (8 : ML.int).toInt = 8 := Proofs.CompilerCount.toInt_lit 8 (by norm_num)
  have h16 : (16 : ML.int).toInt = 16 := Proofs.CompilerCount.toInt_lit 16 (by norm_num)
  have hm8 : (8 * jj).toInt = 8 * j := by
    rw [Proofs.CompilerCount.toInt_mul _ _ (by rw [h8, hj]; omega), h8, hj]
  rw [Proofs.CompilerCount.toInt_add _ _ (by rw [h16, hm8]; omega), h16, hm8]

theorem succ_toInt {jj : ML.int} {j : Nat} (hj : jj.toInt = j) (hb : j < 2 ^ 30) :
    (jj + 1).toInt = (j + 1 : Nat) := by
  rw [Proofs.CompilerCount.toInt_add _ _ (by rw [Proofs.CompilerCount.one_toInt, hj]; omega),
    Proofs.CompilerCount.one_toInt, hj]; push_cast; ring

/-- Storing the captured values `ys` into the block at `R`, from field `j` on. -/
theorem store_caps_run {g : G} (hG : Glob g) {Ψ : Heap} {env : List (String × Val)} {L C : List String}
    {names : List (Option String)} {sp R : Nat} (hlo : g.st.lo.toNat ≤ sp) (hn : names.length < 2 ^ 30) :
    ∀ (ys : List String) (j : Nat) (jj : ML.int) (c : List instr) (m : Machine),
    jj.toInt = j → j + ys.length < 2 ^ 30 → (∀ y ∈ ys, y ∈ L ∨ y ∈ C) →
    (∀ y ∈ ys, ∀ i, Closure.var_ref L C y = .CEnv i → i.toInt < 2 ^ 30) →
    Codegen.store_caps names [.Mov (.Reg .RCX) (.Reg .RSI)] jj (ys.map (Closure.var_ref L C)) = .Ok c →
    Ctx g Ψ env L C names sp m R → Sub g.code m.pc c → R + 16 + 8 * (j + ys.length) ≤ g.st.hhi.toNat →
    ∃ k m', Steps g.st g.code k m m' ∧ m'.pc = m.pc + c.length ∧
      m'.regs .RSP = m.regs .RSP ∧ m'.regs .RSI = m.regs .RSI ∧ m'.regs .R8 = m.regs .R8 ∧
      m'.regs .RDI = m.regs .RDI ∧
      (∀ a : BitVec 64, a.toNat < R + 16 + 8 * j ∨ R + 16 + 8 * (j + ys.length) ≤ a.toNat → m'.mem a = m.mem a) ∧
      ∀ i y, ys[i]? = some y → ∃ u fw, env.lookup y = some u ∧ word m'.mem (R + 16 + 8 * (j + i)) = some fw ∧
        Rel Ψ u fw := by
  intro ys
  induction ys with
  | nil =>
    intro j jj c m _ _ _ _ hs _ _ _
    simp only [List.map_nil, Codegen.store_caps, ML.result.Ok.injEq] at hs; subst hs
    exact ⟨0, m, .refl m, by simp, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun i y h => by simp at h⟩
  | cons y ys ih =>
    intro j jj c m hj hlen hmem hbi hs hctx hsub hR
    simp only [List.map_cons, Codegen.store_caps] at hs
    cases hl : Codegen.load names (Closure.var_ref L C y) with
    | Error _ => rw [hl] at hs; cases hs
    | Ok cv =>
    cases hr : Codegen.store_caps names [.Mov (.Reg .RCX) (.Reg .RSI)] (jj + 1) (ys.map (Closure.var_ref L C)) with
    | Error _ => rw [hl, hr] at hs; cases hs
    | Ok cr =>
    rw [hl, hr] at hs; simp only [ML.result.Ok.injEq] at hs; subst hs
    have := hhi_lt g; have hR0 := hctx.hR
    simp only [List.length_cons] at hlen hR
    rw [sub_append] at hsub
    obtain ⟨hsv, hsr⟩ := hsub
    simp only [sub_append, sub_cons, sub_nil, List.length_cons, List.length_nil] at hsr
    obtain ⟨⟨cmov, -⟩, ⟨cst, -⟩, hsr'⟩ := hsr
    obtain ⟨u, w, m1, hu, hrel, hs1, hpc1, hrax1, hregs1, hmem1⟩ :=
      load_run hctx hlo hn (hmem y (by simp)) (hbi y (by simp)) hl hsv
    have s2 := step_mov_reg (st := g.st) (m := m1) (by rw [hpc1]; exact cmov) (read_reg .RSI)
    set m2 := X86.next (setReg m1 .RCX (m1.regs .RSI)) with hm2
    have hrcx2 : m2.regs .RCX = BitVec.ofNat 64 R := by
      simp [m2, hregs1 .RSI (by decide), hctx.rsi]
    have hoff : imm ((16 : ML.int) + 8 * jj) = BitVec.ofNat 64 (16 + 8 * j) :=
      imm_nat _ _ (by rw [off_toInt hj (by omega)]; push_cast; ring)
    have s3 := step_store (g := g) (m := m2) (r := .RCX) (s := .RAX) (P := R) (o := 16 + 8 * j)
      (by simp only [m2, next_pc, setReg_pc, hpc1]; exact get_at cst (by omega)) hrcx2 hoff (by omega) (by omega)
    set m3 := X86.next { m2 with mem := upd m2.mem (R + (16 + 8 * j)) (m2.regs .RAX) } with hm3
    have hr3 : ∀ r, r ≠ .RAX → r ≠ .RCX → m3.regs r = m.regs r := by
      intro r h1 h2; simp [m3, m2, h2, hregs1 r h1]
    have hm3 : ∀ a : BitVec 64, a.toNat ≠ R + (16 + 8 * j) → m3.mem a = m.mem a := by
      intro a h; simp only [m3, m2, next_mem, setReg_mem]; rw [upd_other (by omega) h, hmem1]
    have ctx3 := ctx_outside hG hctx hlo (hr3 _ (by decide) (by decide)) (hr3 _ (by decide) (by decide))
      (hr3 _ (by decide) (by decide)) (hr3 _ (by decide) (by decide)) (fun a ha => hm3 a (by omega))
    obtain ⟨k', m', hs', hpc', hrsp', hrsi', hr8', hrdi', hmem', hf'⟩ :=
      ih (j + 1) (jj + 1) cr m3 (succ_toInt hj (by omega)) (by omega)
        (fun y' hy' => hmem y' (List.mem_cons_of_mem _ hy')) (fun y' hy' => hbi y' (List.mem_cons_of_mem _ hy'))
        hr ctx3 (sub_at hsr' (by simp [m3, m2, hpc1] <;> omega)) (by omega)
    refine ⟨_, m', hs1.trans (.step s2 (.step s3 hs')), ?_, by rw [hrsp', hr3 _ (by decide) (by decide)],
      by rw [hrsi', hr3 _ (by decide) (by decide)], by rw [hr8', hr3 _ (by decide) (by decide)],
      by rw [hrdi', hr3 _ (by decide) (by decide)], fun a ha => ?_, fun i y' hy' => ?_⟩
    · rw [hpc']; simp [m3, m2, hpc1] <;> omega
    · simp only [List.length_cons] at ha
      rw [hmem' a (by omega), hm3 a (by omega)]
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hy'; subst hy'
        refine ⟨u, w, hu, ?_, hrel⟩
        have e : word m'.mem (R + 16 + 8 * (j + 0)) = word m3.mem (R + (16 + 8 * j)) := by
          unfold word; rw [show R + 16 + 8 * (j + 0) = R + (16 + 8 * j) by omega]
          apply hmem'; rw [toNat_ofNat_lt' (by omega)]; omega
        rw [e]; simp only [m3, next_mem, word_upd_same, m2, next_regs]
        rw [setReg_other _ _ _ _ (by decide), hrax1]
      | succ i =>
        simp only [List.getElem?_cons_succ] at hy'
        obtain ⟨u', fw, hu', hw', hr'⟩ := hf' i y' hy'
        exact ⟨u', fw, hu', by rw [show j + (i + 1) = j + 1 + i by omega]; exact hw', hr'⟩

end Proofs.CompilerSimF

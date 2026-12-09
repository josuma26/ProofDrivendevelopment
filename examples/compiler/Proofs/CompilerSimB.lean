import Proofs.CompilerSimA
/-!
# Proofs: compiler — C1: frames, `not`, `let` (milestone 2)
-/
open PDD ml.josc ml.josc.X86 Syntax Spec.Compiler Spec.Compiler.X86 Proofs.CompilerMachine Proofs.CompilerOps
open Closure Proofs.CompilerSim Proofs.CompilerSimA

namespace Proofs.CompilerSimB

/-! ## Pushing a word -/

/-- The machine after pushing `v` with the stack pointer at `sp`. -/
def pushM (m : Machine) (sp : Nat) (v : BitVec 64) : Machine :=
  X86.next { setReg m .RSP (BitVec.ofNat 64 (sp - 8)) with
    mem := fun a => if a = BitVec.ofNat 64 (sp - 8) then some v else m.mem a }

@[simp] theorem pushM_pc (m : Machine) (sp : Nat) (v : BitVec 64) : (pushM m sp v).pc = m.pc + 1 := rfl
@[simp] theorem pushM_rsp (m : Machine) (sp : Nat) (v : BitVec 64) :
    (pushM m sp v).regs .RSP = BitVec.ofNat 64 (sp - 8) := by simp [pushM]
theorem pushM_regs (m : Machine) (sp : Nat) (v : BitVec 64) (r : reg) (h : r ≠ .RSP) :
    (pushM m sp v).regs r = m.regs r := by simp [pushM, h]
@[simp] theorem pushM_flags (m : Machine) (sp : Nat) (v : BitVec 64) : (pushM m sp v).flags = m.flags := rfl

theorem pushM_word (m : Machine) (sp : Nat) (v : BitVec 64) (a : Nat) (ha : a < 2 ^ 64) (hs : sp < 2 ^ 64) :
    word (pushM m sp v).mem a = if a = sp - 8 then some v else word m.mem a := by
  simp only [pushM, word, next_mem]
  by_cases h : a = sp - 8
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro e; exact h ((ofNat_inj ha (by omega)).1 e)

theorem step_pushM {g : G} {m : Machine} {sp : Nat} {r : reg} (hc : g.code[m.pc]? = some (.Push r))
    (hrsp : m.regs .RSP = BitVec.ofNat 64 sp) (h8 : g.st.lo.toNat + 8 ≤ sp) (hb : sp ≤ g.st.base.toNat) :
    X86.step g.st g.code m = .inl (pushM m sp (m.regs r)) := by
  have := base_lt g
  have e : m.regs .RSP - 8 = BitVec.ofNat 64 (sp - 8) := by
    rw [hrsp]; exact ofNat_sub sp 8 (by omega) (by omega)
  rw [step_push hc (by
    rw [e]; simp only [BitVec.le_def, BitVec.lt_def, toNat_ofNat_lt' (show sp - 8 < 2 ^ 64 by omega)]; omega)]
  simp only [e]; rfl

/-- The push writes in the stack, outside the heap. -/
theorem keepH_push {g : G} (hG : Glob g) {m : Machine} {sp R : Nat} {v : BitVec 64} (hR : R ≤ g.st.hhi.toNat)
    (h8 : g.st.lo.toNat + 8 ≤ sp) (hb : sp ≤ g.st.base.toNat) : KeepH g R m.mem (pushM m sp v).mem := by
  intro a h0 h1
  have := base_lt g
  simp only [pushM, next_mem]
  rw [if_neg]
  intro e; subst e
  rw [toNat_ofNat_lt' (by omega)] at h0 h1
  rcases hG.disj with h | h <;> omega

/-- `add rsp, 8` with the stack pointer at `sp - 8`. -/
theorem step_add_rsp {g : G} {m : Machine} {sp k : Nat} {off : ML.int} (hc : g.code[m.pc]? = some (.Add (.Reg .RSP) (.Imm off)))
    (hi : imm off = BitVec.ofNat 64 (8 * k))
    (hrsp : m.regs .RSP = BitVec.ofNat 64 (sp - 8 * k)) (hk : 8 * k ≤ sp) (hsp : sp < 2 ^ 64) :
    ∃ m', X86.step g.st g.code m = .inl m' ∧ m'.pc = m.pc + 1 ∧ m'.regs .RSP = BitVec.ofNat 64 sp ∧
      (∀ r, r ≠ .RSP → m'.regs r = m.regs r) ∧ m'.mem = m.mem := by
  refine ⟨_, step_add hc (read_imm _), by simp, ?_, fun r h => by simp [h], by simp⟩
  simp only [next_regs, setReg_same, hrsp, hi, ofNat_add_ofNat]; congr 1; omega

/-! ## Frames -/

theorem ctx_keep {g : G} {Ψ Ψ1 : Heap} {env : List (String × Val)} {L C : List String}
    {names : List (Option String)} {sp R R1 A k : Nat} {m m1 : Machine} {P : Nat} {c : List instr} {r : Res} {v : Val}
    (hctx : Ctx g Ψ env L C names sp m R) (hp : Post g Ψ m P c sp R A r v k m1 Ψ1 R1) :
    Ctx g Ψ1 env L C names sp m1 R1 := by
  obtain ⟨-, -, -, hg, hh, hRR, hR1, -, hsi, hsp, hdi, hr8, hst, hhp⟩ := hp
  have := base_lt g; have := hhi_lt g; have htop := hctx.top; have hR := hctx.hR
  have wst : ∀ i, i < names.length → word m1.mem (sp + 8 * i) = word m.mem (sp + 8 * i) := by
    intro i hi; unfold word; apply hst <;> rw [toNat_ofNat_lt' (by omega)] <;> omega
  refine ⟨hsp.trans hctx.rsp, htop, fun y hy => ?_, fun hC => ?_, hh, hsi, ⟨by omega, hR1⟩, hr8.trans hctx.r8,
    hdi.trans hctx.rdi⟩
  · obtain ⟨i, u, w, hi, hu, hw, hr⟩ := hctx.locs y hy
    exact ⟨i, u, w, hi, hu, by rw [wst i (slotN_lt hi)]; exact hw, rel_grow hg hr⟩
  · obtain ⟨p, hne, hp, hp0, hpR, hf⟩ := hctx.caps hC
    have hpos : 0 < names.length := by cases names; exact absurd rfl hne; simp
    refine ⟨p, hne, by rw [wst _ (by omega)]; exact hp, hp0, by omega, fun i y hy hyL => ?_⟩
    obtain ⟨u, w, hu, hw, hr⟩ := hf i y hy hyL
    have hi := (List.getElem?_eq_some_iff.1 hy).1
    refine ⟨u, w, hu, ?_, rel_grow hg hr⟩
    unfold word at hw ⊢; rw [hhp _ (by rw [toNat_ofNat_lt' (by omega)]; omega) (by rw [toNat_ofNat_lt' (by omega)]; omega)]
    exact hw

/-- Pushing a pending operand: one more unnamed slot. -/
theorem ctx_push_none {g : G} (hG : Glob g) {Ψ : Heap} {env : List (String × Val)} {L C : List String}
    {names : List (Option String)} {sp R : Nat} {m : Machine} {v : BitVec 64}
    (hctx : Ctx g Ψ env L C names sp m R) (h8 : g.st.lo.toNat + 8 ≤ sp) :
    Ctx g Ψ env L C (none :: names) (sp - 8) (pushM m sp v) R := by
  have := base_lt g; have := hhi_lt g; have htop := hctx.top; have hR := hctx.hR
  have hb : sp ≤ g.st.base.toNat := by omega
  have hk := keepH_push (m := m) (v := v) hG hR.2 h8 hb
  refine ⟨by simp, by simp; omega, fun y hy => ?_, fun hC => ?_, heapOK_keep hctx.heap hk hR.2 (le_refl _),
    by rw [pushM_regs _ _ _ _ (by decide)]; exact hctx.rsi, hR, by rw [pushM_regs _ _ _ _ (by decide)]; exact hctx.r8,
    by rw [pushM_regs _ _ _ _ (by decide)]; exact hctx.rdi⟩
  · obtain ⟨i, u, w, hi, hu, hw, hr⟩ := hctx.locs y hy
    have := slotN_lt hi
    refine ⟨i + 1, u, w, by rw [slotN_none, hi]; rfl, hu, ?_, hr⟩
    rw [pushM_word _ _ _ _ (by omega) (by omega), if_neg (by omega), show sp - 8 + 8 * (i + 1) = sp + 8 * i by omega]
    exact hw
  · obtain ⟨p, hne, hp, hp0, hpR, hf⟩ := hctx.caps hC
    have hpos : 0 < names.length := by cases names; exact absurd rfl hne; simp
    refine ⟨p, by simp, ?_, hp0, hpR, fun i y hy hyL => ?_⟩
    · rw [pushM_word _ _ _ _ (by simp; omega) (by omega), if_neg (by simp; omega)]
      simp only [List.length_cons]
      rw [show sp - 8 + 8 * (names.length + 1 - 1) = sp + 8 * (names.length - 1) by omega]; exact hp
    · obtain ⟨u, w, hu, hw, hr⟩ := hf i y hy hyL
      have hi := (List.getElem?_eq_some_iff.1 hy).1
      refine ⟨u, w, hu, ?_, hr⟩
      unfold word at hw ⊢; rw [hk _ (by rw [toNat_ofNat_lt' (by omega)]; omega) (by rw [toNat_ofNat_lt' (by omega)]; omega)]
      exact hw

/-- Pushing a let's value: a new local. -/
theorem ctx_push_some {g : G} (hG : Glob g) {Ψ : Heap} {env : List (String × Val)} {L C : List String}
    {names : List (Option String)} {sp R : Nat} {m : Machine} {x : String} {v : Val}
    (hctx : Ctx g Ψ env L C names sp m R) (h8 : g.st.lo.toNat + 8 ≤ sp) (hv : Rel Ψ v (m.regs .RAX)) :
    Ctx g Ψ ((x, v) :: env) (x :: L) C (some x :: names) (sp - 8) (pushM m sp (m.regs .RAX)) R := by
  have := base_lt g; have := hhi_lt g; have htop := hctx.top; have hR := hctx.hR
  have hb : sp ≤ g.st.base.toNat := by omega
  have hk := keepH_push (m := m) (v := m.regs .RAX) hG hR.2 h8 hb
  refine ⟨by simp, by simp; omega, fun y hy => ?_, fun hC => ?_, heapOK_keep hctx.heap hk hR.2 (le_refl _),
    by rw [pushM_regs _ _ _ _ (by decide)]; exact hctx.rsi, hR, by rw [pushM_regs _ _ _ _ (by decide)]; exact hctx.r8,
    by rw [pushM_regs _ _ _ _ (by decide)]; exact hctx.rdi⟩
  · by_cases hxy : x = y
    · subst hxy
      refine ⟨0, v, m.regs .RAX, by simp [slotN], by simp [List.lookup], ?_, hv⟩
      rw [pushM_word _ _ _ _ (by omega) (by omega), if_pos (by omega)]
    · have hyL : y ∈ L := by rcases List.mem_cons.1 hy with h | h; exact absurd h.symm hxy; exact h
      obtain ⟨i, u, w, hi, hu, hw, hr⟩ := hctx.locs y hyL
      have := slotN_lt hi
      refine ⟨i + 1, u, w, by rw [slotN_some, if_neg hxy, hi]; rfl, ?_, ?_, hr⟩
      · simp only [List.lookup, show (y == x) = false from by simpa using Ne.symm hxy]; exact hu
      · rw [pushM_word _ _ _ _ (by omega) (by omega), if_neg (by omega),
          show sp - 8 + 8 * (i + 1) = sp + 8 * i by omega]
        exact hw
  · obtain ⟨p, hne, hp, hp0, hpR, hf⟩ := hctx.caps hC
    have hpos : 0 < names.length := by cases names; exact absurd rfl hne; simp
    refine ⟨p, by simp, ?_, hp0, hpR, fun i y hy hyL => ?_⟩
    · rw [pushM_word _ _ _ _ (by simp; omega) (by omega), if_neg (by simp; omega)]
      simp only [List.length_cons]
      rw [show sp - 8 + 8 * (names.length + 1 - 1) = sp + 8 * (names.length - 1) by omega]; exact hp
    · have hxy : y ≠ x := fun h => hyL (by simp [h])
      have hyL' : y ∉ L := fun h => hyL (List.mem_cons_of_mem _ h)
      obtain ⟨u, w, hu, hw, hr⟩ := hf i y hy hyL'
      have hi := (List.getElem?_eq_some_iff.1 hy).1
      refine ⟨u, w, by simp only [List.lookup, show (y == x) = false from by simpa using hxy]; exact hu, ?_, hr⟩
      unfold word at hw ⊢; rw [hk _ (by rw [toNat_ofNat_lt' (by omega)]; omega) (by rw [toNat_ofNat_lt' (by omega)]; omega)]
      exact hw

/-! ## Common facts -/

theorem good_ne_wrong {t : ty} {o : Outcome} (h : Proofs.Compiler.Good t o) : o ≠ .wrong := by
  intro e; subst e; exact h

theorem good_val {t : ty} {o : Outcome} {v : Val} (g : Proofs.Compiler.Good t o) (h : o = .val v) : ValType v t := by
  subst h; exact g

theorem pre_cc {L C : List String} {cs codes : List Closure.code} {e : expr}
    (h : (cc L C cs e).2 <+: codes) : cs <+: codes := by
  obtain ⟨new, hn, -⟩ := Proofs.CompilerScope.cc_grows L C cs e
  rw [hn] at h; exact (List.prefix_append cs new).trans h

/-- A value continuation that changes only registers other than the stack pointer, heap pointer,
limit and heap end, and no memory. -/
theorem post_regs {g : G} {Ψ1 : Heap} {m1 m2 : Machine} {P : Nat} {c : List instr} {sp R1 A' k : Nat} {r : Res}
    {u : Val} (hs : Steps g.st g.code k m1 m2) (hpc : m2.pc = P + c.length) (hrel : Rel Ψ1 u (m2.regs .RAX))
    (hregs : ∀ r, r ≠ .RAX → r ≠ .RCX → r ≠ .RDX → m2.regs r = m1.regs r) (hmem : m2.mem = m1.mem)
    (hheap : HeapOK g Ψ1 m1.mem R1) (hR1 : R1 ≤ g.st.hhi.toNat) (hA : R1 - g.st.hlo.toNat ≤ (8 * g.N + 16) * A')
    (hrsi : m1.regs .RSI = BitVec.ofNat 64 R1) (h0 : r.allocs = 0) :
    Post g Ψ1 m1 P c sp R1 A' r u k m2 Ψ1 R1 :=
  ⟨hs, hpc, hrel, grows_refl Ψ1, by rw [hmem]; exact hheap, le_refl _, hR1, by rw [h0]; simpa using hA,
    by rw [hregs _ (by decide) (by decide) (by decide)]; exact hrsi, hregs _ (by decide) (by decide) (by decide),
    hregs _ (by decide) (by decide) (by decide), hregs _ (by decide) (by decide) (by decide),
    fun a _ _ => by rw [hmem], fun a _ _ => by rw [hmem]⟩

/-! ## `not` -/

theorem goal_not {g : G} (hG : Glob g) {n : Nat} {Γ : List (String × ty)} {a : expr} (ha : HasType Γ a .TBool)
    (iha : Goal g n Γ a) : Goal g n Γ (.Not a) := by
  intro env henv L C cs hpre hfv hbnd names next out n' Ψ m sp R d A hg hctx hsub hlen hroom hnl hacc hA
  simp only [cc] at hpre hbnd hg hroom hnl
  simp only [Proofs.CompilerBound.Bnd] at hbnd
  simp only [Proofs.CompilerBound.dep] at hroom hnl
  simp only [Codegen.gen] at hg
  cases hga : Codegen.gen names next (cc L C cs a).1 with
  | Error _ => rw [hga] at hg; cases hg
  | Ok r1 =>
  obtain ⟨ca, n1⟩ := r1
  rw [hga] at hg; simp only [ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, -⟩ := hg
  rw [sub_append] at hsub
  have h1 := iha env henv L C cs hpre (fun y hy => hfv y (by simpa [Closure.fv] using hy)) hbnd names next ca n1 Ψ m
    sp R d A hga hctx hsub.1 (by simp at hlen; omega) hroom hnl hacc hA
  have hw := good_ne_wrong (Proofs.Compiler.exec_good n env Γ (.Not a) .TBool henv (.not ha))
  simp only [exec] at hw ⊢
  have hgood := Proofs.Compiler.exec_good n env Γ a .TBool henv ha
  refine out_bind hw h1 (fun v k m1 Ψ1 R1 hv hp => ?_)
  obtain ⟨b, rfl⟩ := Proofs.Compiler.valType_bool (good_val hgood hv)
  obtain ⟨hs, hpc, hrel, -, hheap, -, hR1, hA1, hrsi, -⟩ := hp
  have hc : g.code[m1.pc]? = some (.Xor (.Reg .RAX) (.Imm 2)) := by
    have := hsub.2 0 (by simp); rw [hpc]; simpa using this
  have s1 := step_xor (st := g.st) hc (read_imm 2)
  simp only [CompilerSim.Rel] at hrel
  refine out_of_post (v := .bool (!b)) rfl (post_regs (.one s1) (by simp [hpc]) ?_ (fun r h1 _ _ => by simp [h1])
    (by simp) hheap hR1 hA1 hrsi rfl)
  simp only [CompilerSim.Rel, next_regs, setReg_same, hrel]
  cases b <;> rfl

/-! ## `let` -/

theorem goal_let {g : G} (hG : Glob g) {n : Nat} {Γ : List (String × ty)} {x : String} {t t' : ty} {a b : expr}
    (ha : HasType Γ a t) (hb : HasType ((x, t) :: Γ) b t')
    (iha : Goal g n Γ a) (ihb : Goal g n ((x, t) :: Γ) b) : Goal g n Γ (.Let x t a b) := by
  intro env henv L C cs hpre hfv hbnd names next out n' Ψ m sp R d A hg hctx hsub hlen hroom hnl hacc hA
  simp only [cc] at hpre hbnd hg hroom hnl
  simp only [Proofs.CompilerBound.Bnd] at hbnd
  simp only [Proofs.CompilerBound.dep] at hroom hnl
  simp only [Codegen.gen] at hg
  cases hga : Codegen.gen names next (cc L C cs a).1 with
  | Error _ => rw [hga] at hg; cases hg
  | Ok r1 =>
  obtain ⟨ca, n1⟩ := r1
  rw [hga] at hg; simp only at hg
  cases hgb : Codegen.gen (some x :: names) n1 (cc (x :: L) C (cc L C cs a).2 b).1 with
  | Error _ => rw [hgb] at hg; cases hg
  | Ok r2 =>
  obtain ⟨cb, n2⟩ := r2
  rw [hgb] at hg; simp only [ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, -⟩ := hg
  have htop := hctx.top; have := base_lt g
  rw [sub_append] at hsub
  obtain ⟨hsa, hsr⟩ := hsub
  rw [sub_append, sub_append] at hsr
  obtain ⟨hsp, hsb, hsadd⟩ := hsr
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen hsb hsadd
  have h1 := iha env henv L C cs (pre_cc hpre)
    (fun y hy => hfv y (by simp only [Closure.fv, Proofs.CompilerScope.mem_union]; exact Or.inl hy)) hbnd.1
    names next ca n1 Ψ m sp R d A hga hctx hsa (by omega) (by omega) (by omega) hacc hA
  have hw := good_ne_wrong (Proofs.Compiler.exec_good n env Γ (.Let x t a b) t' henv (.let_ ha hb))
  rw [exec] at hw ⊢
  have hgood := Proofs.Compiler.exec_good n env Γ a t henv ha
  refine out_bind hw h1 (fun v k m1 Ψ1 R1 hv hp => ?_)
  have hvt := good_val hgood hv
  have ctx1 := ctx_keep hctx hp
  obtain ⟨hs1, hpc1, hrel1, hg1, hheap1, hRR1, hR1, hA1, hrsi1, hsp1, hdi1, hr81, hst1, hhp1⟩ := hp
  -- push the value
  have h8 : g.st.lo.toNat + 8 ≤ sp := by omega
  have hcp : g.code[m1.pc]? = some (.Push .RAX) := by
    have := hsp 0 (by simp); rw [hpc1]; simpa using this
  have sp1 := step_pushM hcp ctx1.rsp h8 (by omega)
  set m2 := pushM m1 sp (m1.regs .RAX)
  have ctx2 := ctx_push_some (x := x) hG ctx1 h8 hrel1
  have h2 := ihb ((x, v) :: env) (.cons hvt henv) (x :: L) C (cc L C cs a).2 hpre
    (fun y hy => by
      by_cases hyx : y = x
      · exact Or.inl (by simp [hyx])
      · have hm : y ∈ Closure.fv (.Let x t a b) := by
          simp only [Closure.fv, Proofs.CompilerScope.mem_union, Proofs.CompilerScope.mem_remove]
          exact Or.inr ⟨hy, hyx⟩
        rcases hfv y hm with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h)
    hbnd.2 (some x :: names) n1 cb n2 Ψ1 m2 (sp - 8) R1 d (A + (exec n env a).allocs) hgb ctx2
    (by simp only [m2, pushM_pc, hpc1]; exact hsb) (by simp only [m2, pushM_pc, hpc1]; omega)
    (by omega) (by simp; omega) (by simp; omega) hA1
  -- the result
  have hm2pc : m2.pc = m.pc + ca.length + 1 := by simp [m2, hpc1]
  cases hr2 : (exec n ((x, v) :: env) b).out with
  | val u =>
    rcases out_val hr2 h2 with ⟨k2, m3, Ψ2, R2, hp2⟩ | ⟨k2, he, ho⟩
    · obtain ⟨hs2, hpc2, hrel2, hg2, hheap2, hRR2, hR2, hA2, hrsi2, hsp2, hdi2, hr82, hst2, hhp2⟩ := hp2
      have hca : g.code[m3.pc]? = some (.Add (.Reg .RSP) (.Imm 8)) := by
        have := hsadd 0 (by simp); rw [hpc2, hm2pc]; simpa using this
      obtain ⟨m4, s4, hpc4, hrsp4, hregs4, hmem4⟩ := step_add_rsp (g := g) (sp := sp) (k := 1) hca
        (imm_lit 8 (by norm_num)) (by rw [hsp2]; simp [m2]) (by omega) (by omega)
      refine out_of_post (v := u) hr2 ⟨.step sp1 (hs2.trans (.one s4)), ?_, by rw [hregs4 _ (by decide)]; exact hrel2,
        hg2, by rw [hmem4]; exact hheap2, hRR2, hR2, hA2, by rw [hregs4 _ (by decide)]; exact hrsi2,
        by rw [hrsp4, hsp1, hctx.rsp], ?_, ?_, ?_, ?_⟩
      · rw [hpc4, hpc2, hm2pc]; simp; omega
      · rw [hregs4 _ (by decide), hdi2, pushM_regs _ _ _ _ (by decide)]
      · rw [hregs4 _ (by decide), hr82, pushM_regs _ _ _ _ (by decide)]
      · intro a h0 h1
        rw [hmem4, hst2 a (by omega) h1]
        simp only [m2, pushM, next_mem]
        rw [if_neg]; intro e; subst e; rw [toNat_ofNat_lt' (by omega)] at h0; omega
      · intro a h0 h1
        rw [hmem4, hhp2 a h0 (by omega)]
        exact keepH_push hG hR1 h8 (by omega) a h0 h1
    · exact out_oom (Ends.steps (.one sp1) he) ho (by simp [hr2])
  | _ => exact out_after (.one sp1) h2 (by simp [hr2]) rfl id

end Proofs.CompilerSimB

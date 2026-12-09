import Proofs.CompilerSimF
/-!
# Proofs: compiler — C1: `fun` (milestone 2)
-/
open PDD ml.josc ml.josc.X86 Syntax Spec.Compiler Spec.Compiler.X86 Proofs.CompilerMachine Proofs.CompilerOps
open Closure Proofs.CompilerSim Proofs.CompilerSimA Proofs.CompilerSimB Proofs.CompilerSimC Proofs.CompilerSimD
open Proofs.CompilerSimF

namespace Proofs.CompilerSimG

theorem blkOf_lt {g : G} {Ψ : Heap} {mm : BitVec 64 → Option (BitVec 64)} {R p : Nat} {v : Val}
    (h : BlkOf g Ψ mm R p v) : p + 16 ≤ R := by
  cases v with
  | clo env x b => have := h.2.1; omega
  | recClo env defs f => obtain ⟨_, _, _, _, hb⟩ := h; have := hb.2.1; omega
  | _ => exact h.elim

/-- The ghost heap with a new block at `R`. -/
def ext (Ψ : Heap) (R : Nat) (v : Val) : Heap := fun p => if p = R then some v else Ψ p

theorem grows_ext {g : G} {Ψ : Heap} {mm : BitVec 64 → Option (BitVec 64)} {R : Nat} (h : HeapOK g Ψ mm R)
    (v : Val) : Grows Ψ (ext Ψ R v) := by
  intro p u hp
  unfold ext; rw [if_neg]; exact hp
  intro e; subst e; have := blkOf_lt (h p u hp); omega

theorem goal_fun {g : G} (hG : Glob g) {n : Nat} {Γ : List (String × ty)} {x : String} {a : ty} {b : expr} :
    Goal g n Γ (.Fun x a b) := by
  intro env henv L C cs hpre hfv hbnd names next out n' Ψ m sp R d A hg hctx hsub hlen hroom hnl hacc hA
  simp only [cc] at hpre hbnd hg hroom hnl
  simp only [Proofs.CompilerBound.Bnd, List.length_map] at hbnd
  obtain ⟨hcl, hcb⟩ := hbnd
  simp only [Proofs.CompilerBound.dep] at hroom hnl
  simp only [Codegen.gen] at hg
  cases hsc : Codegen.store_caps names [.Mov (.Reg .RCX) (.Reg .RSI)] 0
      ((Closure.remove x (Closure.fv b)).map (Closure.var_ref L C)) with
  | Error _ => rw [hsc] at hg; cases hg
  | Ok csc =>
  rw [hsc] at hg; simp only [ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, -⟩ := hg
  have htop := hctx.top; have := base_lt g; have := hhi_lt g; have hR := hctx.hR; have hsm := hG.small
  have hlo : g.st.lo.toNat ≤ sp := by omega
  have hn30 : names.length < 2 ^ 30 := by omega
  set ys := Closure.remove x (Closure.fv b) with hys
  have hnn : (ML.List.length (ys.map (Closure.var_ref L C))).toInt = ys.length := by
    rw [Proofs.CompilerScope.length_toInt _ (by simp; omega), List.length_map]
  have hw8 : imm (8 * (2 + ML.List.length (ys.map (Closure.var_ref L C)))) = BitVec.ofNat 64 (8 * (2 + ys.length)) :=
    imm8 _ _ (by rw [Proofs.CompilerCount.toInt_add _ _ (by rw [Proofs.CompilerCount.toInt_lit 2 (by norm_num), hnn]; omega),
      Proofs.CompilerCount.toInt_lit 2 (by norm_num), hnn]; push_cast; ring) (by omega)
  have hexec : exec n env (.Fun x a b) = ⟨.val (.clo env x b), 1, 0⟩ := by rw [exec]
  rw [hexec]
  rw [sub_append] at hsub; obtain ⟨hshc, hsr⟩ := hsub
  rw [sub_append] at hsr; obtain ⟨hsbh, hsr⟩ := hsr
  rw [sub_append] at hsr; obtain ⟨hscs, hsr⟩ := hsr
  simp only [sub_cons, sub_nil] at hsr; obtain ⟨cmov, cadd, -⟩ := hsr
  have hl5 : (Codegen.heap_check (2 + ML.List.length (ys.map (Closure.var_ref L C)))).length = 5 := by
    simp [Codegen.heap_check]
  have hl4 : (Codegen.block_head (ML.List.length (cc [x] ys cs b).2) (ML.List.length (ys.map (Closure.var_ref L C)))).length = 4 := by
    simp [Codegen.block_head]
  rw [hl5] at hsbh hscs cmov cadd
  rw [hl4] at hscs cmov cadd
  rcases heap_check_run hG hw8 (by omega) hshc hctx.rsi hctx.r8 hR.2 with
    ⟨hgt, k, he⟩ | ⟨hle, m1, hs1, hpc1, hregs1, hmem1⟩
  · refine out_oom he (Or.inr ?_) (by simp)
    show g.st.hhi.toNat - g.st.hlo.toNat < (8 * g.N + 16) * (A + 1)
    rw [Nat.mul_add, Nat.mul_one]; omega
  -- the code of the function
  obtain ⟨t, ht⟩ := hpre
  have hidx : g.codes[(cc [x] ys cs b).2.length]? = some (x, (cc [x] ys cs b).1) := by
    rw [← ht]; simp
  obtain ⟨Q, -, -, -, hQ, -⟩ := hG.codes _ _ _ hidx
  have hlab : Codegen.first_label + ML.List.length (cc [x] ys cs b).2 =
      ML.int.ofInt (3 + ((cc [x] ys cs b).2.length : Int)) := by
    apply ML.int.ext'
    simp only [Codegen.first_label, ML.List.length, ML.int.bv_add]
    show BitVec.ofInt 63 ((3 : Nat) : Int) + BitVec.ofInt 63 _ = BitVec.ofInt 63 _
    rw [← BitVec.ofInt_add]; push_cast; rfl
  have ctx1 := ctx_outside hG hctx hlo (hregs1 _ (by decide)) (hregs1 _ (by decide)) (hregs1 _ (by decide))
    (hregs1 _ (by decide)) (fun a _ => by rw [hmem1])
  obtain ⟨m2, hs2, hpc2, hregs2, hw2, hmem2⟩ := block_head_run (g := g) (m := m1) (R := R)
    (sub_at hsbh (by rw [hpc1])) (by rw [hregs1 _ (by decide)]; exact hctx.rsi) hR.1 (by omega)
    (by rw [hlab]; exact hQ)
  have ctx2 := ctx_outside hG ctx1 hlo (hregs2 _ (by decide)) (hregs2 _ (by decide)) (hregs2 _ (by decide))
    (hregs2 _ (by decide)) (fun a ha => hmem2 a (by omega) (by omega))
  obtain ⟨k3, m3, hs3, hpc3, hrsp3, hrsi3, hr83, hrdi3, hmem3, hf3⟩ := store_caps_run hG hlo hn30 ys 0 0 csc m2
    Proofs.CompilerCount.zero_toInt (by omega) (fun y hy => hfv y (by simpa [Closure.fv] using hy))
    (fun y hy i hi => by
      have := hcb _ (List.mem_map_of_mem hy) i hi; omega)
    hsc ctx2 (sub_at hscs (by rw [hpc2, hpc1])) (by omega)
  have hrsi3' : m3.regs .RSI = BitVec.ofNat 64 R := by
    rw [hrsi3, hregs2 _ (by decide), hregs1 _ (by decide)]; exact hctx.rsi
  have s4 := step_mov_reg (st := g.st) (m := m3) (by rw [hpc3, hpc2, hpc1]; exact get_at cmov (by omega))
    (read_reg .RSI)
  set m4 := X86.next (setReg m3 .RAX (m3.regs .RSI)) with hm4
  have c5 : g.code[m4.pc]? = some (.Add (.Reg .RSI) (.Imm (8 * (2 + ML.List.length (ys.map (Closure.var_ref L C)))))) := by
    simp only [m4, next_pc, setReg_pc]; rw [hpc3, hpc2, hpc1]; exact get_at cadd (by omega)
  have s5 := step_add (st := g.st) (m := m4) c5 (read_imm _)
  set m5 := X86.next (setReg { m4 with flags := addFlags (m4.regs .RSI) (imm (8 * (2 + ML.List.length
    (ys.map (Closure.var_ref L C))))) } .RSI (m4.regs .RSI + imm (8 * (2 + ML.List.length
    (ys.map (Closure.var_ref L C)))))) with hm5
  set R' := R + 8 * (2 + ys.length) with hR'
  have hmem5 : ∀ a : BitVec 64, a.toNat < R ∨ R' ≤ a.toNat → m5.mem a = m.mem a := by
    intro a ha
    show m3.mem a = m.mem a
    rw [hmem3 a (by omega), hmem2 a (by omega) (by omega), hmem1]
  have hr5 : ∀ r, r ≠ .RAX → r ≠ .RSI → m5.regs r = m3.regs r := by
    intro r h1 h2
    simp only [m5, m4, next_regs, setReg_other _ _ _ _ h2, setReg_other _ _ _ _ h1]
  have hrsp5 : m5.regs .RSP = m.regs .RSP := by
    rw [hr5 _ (by decide) (by decide), hrsp3, hregs2 _ (by decide), hregs1 _ (by decide)]
  have hr85 : m5.regs .R8 = m.regs .R8 := by
    rw [hr5 _ (by decide) (by decide), hr83, hregs2 _ (by decide), hregs1 _ (by decide)]
  have hrdi5 : m5.regs .RDI = m.regs .RDI := by
    rw [hr5 _ (by decide) (by decide), hrdi3, hregs2 _ (by decide), hregs1 _ (by decide)]
  have hrax5 : m5.regs .RAX = BitVec.ofNat 64 R := by
    simp only [m5, m4, next_regs, setReg_other _ _ _ _ (show reg.RAX ≠ reg.RSI by decide), setReg_same, hrsi3']
  have hrsi5 : m5.regs .RSI = BitVec.ofNat 64 R' := by
    simp only [m5, next_regs, setReg_same, m4, setReg_other _ _ _ _ (show reg.RSI ≠ reg.RAX by decide), hrsi3', hw8,
      ofNat_add_ofNat]
    rfl
  have hk : KeepH g R m.mem m5.mem := fun a _ h1 => hmem5 a (Or.inl h1)
  have hgr := grows_ext hctx.heap (.clo env x b)
  refine out_of_post (v := .clo env x b) rfl ⟨hs1.trans (hs2.trans (hs3.trans (.step s4 (.one s5)))), ?_, ?_, hgr,
    ?_, by omega, by omega, ?_, hrsi5, hrsp5, hrdi5, hr85, ?_, ?_⟩
  · simp only [m5, m4, next_pc, setReg_pc, hpc3, hpc2, hpc1, List.length_append, List.length_cons, List.length_nil,
      hl5, hl4]
    omega
  · show ext Ψ R (.clo env x b) (m5.regs .RAX).toNat = some _
    rw [hrax5, toNat_ofNat_lt' (by omega)]; simp [ext]
  · intro p v hp
    by_cases hpR : p = R
    · subst hpR
      simp [ext] at hp; subst hp
      refine ⟨hR.1, by rw [← hys]; omega, ⟨(cc [x] ys cs b).2.length, Q, ⟨cs, (List.prefix_append _ _).trans ⟨t, ht⟩, hidx⟩, hQ, ?_⟩,
        fun i y hy => ?_⟩
      · unfold word; show m3.mem _ = _
        rw [hmem3 _ (by rw [toNat_ofNat_lt' (by omega)]; omega)]; exact hw2
      · obtain ⟨u, fw, hu, hfw, hr⟩ := hf3 i y hy
        have hi := (List.getElem?_eq_some_iff.1 hy).1
        refine ⟨u, fw, hu, ?_, rel_grow hgr hr⟩
        unfold word at hfw ⊢; show m3.mem _ = _; rw [show p + 16 + 8 * i = p + 16 + 8 * (0 + i) by omega]; exact hfw
    · simp only [ext, if_neg hpR] at hp
      exact blkOf_keep hgr hk hR.2 (by omega) (hctx.heap p v hp)
  · show R' - g.st.hlo.toNat ≤ (8 * g.N + 16) * (A + 1)
    rw [Nat.mul_add, Nat.mul_one]; omega
  · intro a h0 h1; apply hmem5; rcases hG.disj with h | h <;> omega
  · intro a h0 h1; exact hmem5 a (Or.inl h1)

end Proofs.CompilerSimG

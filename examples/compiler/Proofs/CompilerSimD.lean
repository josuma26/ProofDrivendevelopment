import Proofs.CompilerSimC
/-!
# Proofs: compiler — C1: strict operators (milestone 2)
-/
open PDD ml.josc ml.josc.X86 Syntax Spec.Compiler Spec.Compiler.X86 Proofs.CompilerMachine Proofs.CompilerOps
open Closure Proofs.CompilerSim Proofs.CompilerSimA Proofs.CompilerSimB Proofs.CompilerSimC

namespace Proofs.CompilerSimD

theorem gen_strict {op : binop} (hop : op ≠ .And ∧ op ≠ .Or) (names : List (Option String)) (next : ML.int)
    (a b : cexpr) : Codegen.gen names next (.CBinop op a b) = (match Codegen.gen names next a with
      | .Error m => .Error m
      | .Ok (ca, n1) => match Codegen.gen (none :: names) n1 b with
        | .Error m => .Error m
        | .Ok (cb, n2) => .Ok (ca ++ ([.Push .RAX] ++ (cb ++ ([.Mov (.Reg .RCX) (.Reg .RAX), .Pop .RAX] ++
            (Codegen.operate op n2).1))), (Codegen.operate op n2).2)) := by
  cases op <;> first | (exfalso; simp_all; done) | (simp only [Codegen.gen]; rfl)

theorem dep_strict {op : binop} (hop : op ≠ .And ∧ op ≠ .Or) (a b : cexpr) :
    Proofs.CompilerBound.dep (.CBinop op a b) = max (Proofs.CompilerBound.dep a) (1 + Proofs.CompilerBound.dep b) := by
  cases op <;> first | rfl | (exfalso; simp_all)

/-- A base value's word is its encoding. -/
theorem rel_base {Ψ : Heap} {v : Val} {t : ty} {w : BitVec 64} (ht : isBase t = true) (hv : ValType v t)
    (hr : Rel Ψ v w) : w = encode v ∧ Bnd v := by
  cases t with
  | TNat => obtain ⟨k, rfl⟩ := Proofs.Compiler.valType_nat hv; exact ⟨hr.2, hr.1⟩
  | TBool => obtain ⟨k, rfl⟩ := Proofs.Compiler.valType_bool hv; exact ⟨hr, trivial⟩
  | TUnit => rw [Proofs.Compiler.valType_unit hv] at hr ⊢; exact ⟨hr, trivial⟩
  | TFun _ _ => simp [isBase] at ht

theorem base_noclo {v : Val} {t : ty} (ht : isBase t = true) (hv : ValType v t) :
    (∀ env x b, v ≠ .clo env x b) ∧ (∀ env defs f, v ≠ .recClo env defs f) := by
  cases t with
  | TNat => obtain ⟨k, rfl⟩ := Proofs.Compiler.valType_nat hv; exact ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | TBool => obtain ⟨k, rfl⟩ := Proofs.Compiler.valType_bool hv; exact ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | TUnit => rw [Proofs.Compiler.valType_unit hv]; exact ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | TFun _ _ => simp [isBase] at ht

theorem lbl_of_D {code : List instr} {P : Nat} {c : List instr} (hD : Proofs.CompilerLabels.D code) (h : Sub code P c) :
    Lbl code P c := fun i l hi =>
  Proofs.CompilerLabels.labelPos_D hD (by rw [h i (Proofs.CompilerLabels.lt_of_get hi)]; exact hi)

theorem goal_strict {g : G} (hG : Glob g) {n : Nat} {Γ : List (String × ty)} {op : binop} {a b : expr}
    {ta tb tr : ty} (hop : op ≠ .And ∧ op ≠ .Or) (hba : isBase ta = true) (hbb : isBase tb = true)
    (hbr : isBase tr = true) (hty : HasType Γ (.Binop op a b) tr) (hta : HasType Γ a ta) (htb : HasType Γ b tb)
    (iha : Goal g n Γ a) (ihb : Goal g n Γ b)
    (hopres : ∀ va vb, ValType va ta → ValType vb tb → ∀ (m : Machine) Q nx sp,
      OpPre g.st g.code m Q (Codegen.operate op nx).1 va vb →
      Res g.st g.code m Q (Codegen.operate op nx).1 sp (applyOp op va vb)) :
    Goal g n Γ (.Binop op a b) := by
  intro env henv L C cs hpre hfv hbnd names next out n' Ψ m sp R d A hg hctx hsub hlen hroom hnl hacc hA
  simp only [cc] at hpre hbnd hg hroom hnl
  simp only [Proofs.CompilerBound.Bnd] at hbnd
  rw [dep_strict hop] at hroom hnl
  rw [gen_strict hop] at hg
  cases hga : Codegen.gen names next (cc L C cs a).1 with
  | Error _ => rw [hga] at hg; cases hg
  | Ok r1 =>
  obtain ⟨ca, n1⟩ := r1
  rw [hga] at hg; simp only at hg
  cases hgb : Codegen.gen (none :: names) n1 (cc L C (cc L C cs a).2 b).1 with
  | Error _ => rw [hgb] at hg; cases hg
  | Ok r2 =>
  obtain ⟨cb, n2⟩ := r2
  rw [hgb] at hg; simp only [ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, -⟩ := hg
  have htop := hctx.top; have := base_lt g
  have hm1 := le_max_left (Proofs.CompilerBound.dep (cc L C cs a).1) (1 + Proofs.CompilerBound.dep (cc L C (cc L C cs a).2 b).1)
  have hm2 := le_max_right (Proofs.CompilerBound.dep (cc L C cs a).1) (1 + Proofs.CompilerBound.dep (cc L C (cc L C cs a).2 b).1)
  rw [sub_append] at hsub
  obtain ⟨hsa, hsr⟩ := hsub
  simp only [sub_append, sub_cons, sub_nil, List.length_append, List.length_cons, List.length_nil] at hsr
  obtain ⟨⟨cpush, -⟩, hsb, ⟨cmov, cpop, -⟩, hso⟩ := hsr
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hfva : ∀ y ∈ Closure.fv a, y ∈ L ∨ y ∈ C := fun y hy => hfv y (by
    simp only [Closure.fv, Proofs.CompilerScope.mem_union]; exact Or.inl hy)
  have hfvb : ∀ y ∈ Closure.fv b, y ∈ L ∨ y ∈ C := fun y hy => hfv y (by
    simp only [Closure.fv, Proofs.CompilerScope.mem_union]; exact Or.inr hy)
  have h1 := iha env henv L C cs (pre_cc hpre) hfva hbnd.1 names next ca n1 Ψ m sp R d A hga hctx hsa
    (by omega) (by omega) (by omega) hacc hA
  have gw := Proofs.Compiler.exec_good n env Γ _ tr henv hty
  have hw := good_ne_wrong gw
  rw [Proofs.Compiler.exec_strict n env op a b hop] at hw gw ⊢
  have ga := Proofs.Compiler.exec_good n env Γ a ta henv hta
  have gb := Proofs.Compiler.exec_good n env Γ b tb henv htb
  refine out_bind hw h1 (fun va k m1 Ψ1 R1 hva hp => ?_)
  have vta := good_val ga hva
  have ctx1 := ctx_keep hctx hp
  obtain ⟨-, hpc1, hrel1, -, -, -, hR1, hA1, -⟩ := hp
  obtain ⟨henc1, hbnd1⟩ := rel_base hba vta hrel1
  have h8 : g.st.lo.toNat + 8 ≤ sp := by omega
  have sp1 := step_pushM (g := g) (m := m1) (r := .RAX) (by rw [hpc1]; exact cpush) ctx1.rsp h8 (by omega)
  have ctx2 := ctx_push_none (v := m1.regs .RAX) hG ctx1 h8
  set m2 := pushM m1 sp (m1.regs .RAX) with hm2
  have hm2pc : m2.pc = m.pc + ca.length + 1 := by simp [m2, hpc1]
  have h2 := ihb env henv L C (cc L C cs a).2 hpre hfvb hbnd.2 (none :: names) n1 cb n2 Ψ1 m2 (sp - 8) R1 d
    (A + (exec n env a).allocs) hgb ctx2 (sub_at hsb (by rw [hm2pc])) (by rw [hm2pc]; omega) (by omega)
    (by simp; omega) (by simp; omega) hA1
  cases hr2 : (exec n env b).out with
  | val vb =>
    have hb2 : (exec n env b).bind (fun vb => Res.done (applyOp op va vb)) =
        ⟨applyOp op va vb, (exec n env b).allocs, (exec n env b).depth⟩ := by
      simp [Res.bind, hr2, Res.done]
    have gw2 : Proofs.Compiler.Good tr (applyOp op va vb) := by
      have := gw; simp only [Res.bind, hva, hr2, Res.done] at this; exact this
    rw [hb2]
    have vtb := good_val gb hr2
    rcases out_val hr2 h2 with ⟨k2, m3, Ψ2, R2, hp2⟩ | ⟨k2, he, ho⟩
    swap
    · exact out_oom (Ends.steps (.one sp1) he) (oomC_mono ho (Nat.le_refl _) (Nat.le_refl _))
        (good_ne_wrong gw2)
    obtain ⟨hs2, hpc2, hrel2, hg2, hheap2, hRR2, hR2, hA2, hrsi2, hsp2, hdi2, hr82, hst2, hhp2⟩ := hp2
    obtain ⟨henc2, hbnd2⟩ := rel_base hbb vtb hrel2
    have s4 := step_mov_reg (st := g.st) (m := m3) (by rw [hpc2, hm2pc]; exact get_at cmov (by omega)) (read_reg .RAX)
    set m4 := X86.next (setReg m3 .RCX (m3.regs .RAX)) with hm4
    have hrsp4 : m4.regs .RSP = BitVec.ofNat 64 (sp - 8) := by
      simp only [m4, next_regs, setReg_other _ _ _ _ (show reg.RSP ≠ reg.RCX by decide), hsp2, m2, pushM_rsp]
    have hv4 : m4.mem (m4.regs .RSP) = some (encode va) := by
      rw [hrsp4]
      show m3.mem (BitVec.ofNat 64 (sp - 8)) = some (encode va)
      rw [hst2 _ (by rw [toNat_ofNat_lt' (by omega)]) (by rw [toNat_ofNat_lt' (by omega)]; omega)]
      simp [m2, pushM, henc1]
    have hval4 : valid g.st m4 (m4.regs .RSP) = true := by
      rw [hrsp4]
      simp only [valid, hrsp4, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      left
      simp only [BitVec.le_def, BitVec.lt_def, toNat_ofNat_lt' (show sp - 8 < 2 ^ 64 by omega)]
      omega
    have hlt4 : m4.regs .RSP < g.st.base := by
      rw [hrsp4, BitVec.lt_def, toNat_ofNat_lt' (by omega)]; omega
    have s5 := step_pop (st := g.st) (m := m4) (r := .RAX)
      (by show g.code[m3.pc + 1]? = _; rw [hpc2, hm2pc]; exact get_at cpop (by omega)) hval4 hlt4 hv4
    set m5 := X86.next (setReg (setReg m4 .RSP (m4.regs .RSP + 8)) .RAX (encode va)) with hm5
    have hpc5 : m5.pc = m.pc + ca.length + 1 + cb.length + 2 := by
      simp only [m5, m4, next_pc, setReg_pc, hpc2, hm2pc]
    have hrsp5 : m5.regs .RSP = BitVec.ofNat 64 sp := by
      simp only [m5, next_regs, setReg_other _ _ _ _ (show reg.RSP ≠ reg.RAX by decide), setReg_same, hrsp4]
      rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ofNat_add_ofNat]; congr 1; omega
    have hreg5 : ∀ r, r ≠ .RAX → r ≠ .RCX → r ≠ .RSP → m5.regs r = m3.regs r := by
      intro r h1 h2 h3; simp [m5, m4, h1, h2, h3]
    have hsub5 : Sub g.code m5.pc (Codegen.operate op n2).1 := sub_at hso (by rw [hpc5] <;> omega)
    have hres := hopres va vb vta vtb m5 m5.pc n2 0
      ⟨rfl, hsub5, lbl_of_D hG.dl hsub5, hG.stubs, by simp [m5], by simp [m5, m4, henc2], hbnd1, hbnd2⟩
    have hsteps := Steps.step sp1 (hs2.trans (.step s4 (.one s5)))
    cases happ : applyOp op va vb with
    | val v =>
      rw [happ] at hres gw2
      obtain ⟨k3, m6, -, hs6, hpc6, hrax6, hregs6, hmem6, hb6⟩ := hres
      have hmem6' : m6.mem = m5.mem := funext fun a => hmem6 a (Nat.zero_le _)
      obtain ⟨nc1, nc2⟩ := base_noclo hbr gw2
      have hr6 : ∀ r, r ≠ .RAX → r ≠ .RCX → r ≠ .RDX → r ≠ .RSP → m6.regs r = m3.regs r := by
        intro r h1 h2 h3 h4; rw [hregs6 r h1 h2 h3, hreg5 r h1 h2 h4]
      refine out_of_post (v := v) rfl ⟨hsteps.trans hs6, ?_, by rw [hrax6]; exact rel_encode Ψ2 hb6 nc1 nc2, hg2,
        by rw [hmem6']; exact hheap2, hRR2, hR2, hA2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hpc6, hpc5]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · rw [hr6 _ (by decide) (by decide) (by decide) (by decide)]; exact hrsi2
      · rw [hregs6 _ (by decide) (by decide) (by decide), hrsp5, ctx1.rsp]
      · rw [hr6 _ (by decide) (by decide) (by decide) (by decide), hdi2]; simp [m2, pushM_regs]
      · rw [hr6 _ (by decide) (by decide) (by decide) (by decide), hr82]; simp [m2, pushM_regs]
      · intro a h0 h1
        rw [hmem6']
        show m3.mem a = m1.mem a
        rw [hst2 a (by omega) h1]
        simp only [m2, pushM, next_mem]
        rw [if_neg]; intro e; subst e; rw [toNat_ofNat_lt' (by omega)] at h0; omega
      · intro a h0 h1
        rw [hmem6']
        show m3.mem a = m1.mem a
        rw [hhp2 a h0 (by omega)]
        exact keepH_push hG hR1 h8 (by omega) a h0 h1
    | err e =>
      rw [happ] at hres
      exact ⟨_, Or.inl (Ends.steps hsteps hres)⟩
    | wrong => rw [happ] at hres; exact hres.elim
    | timeout => rw [happ] at hres; exact hres.elim
  | _ =>
    exact out_after (.one sp1) h2 (by simp [hr2]) (by simp [Res.bind, hr2])
      (fun ho => oomC_mono ho (by simp [Res.bind, hr2]) (by simp [Res.bind, hr2]))

end Proofs.CompilerSimD

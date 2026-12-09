import Proofs.CompilerSimH
/-!
# Proofs: compiler — C1: application (milestone 2)
-/
open PDD ml.josc ml.josc.X86 Syntax Spec.Compiler Spec.Compiler.X86 Proofs.CompilerMachine Proofs.CompilerOps
open Closure Proofs.CompilerSim Proofs.CompilerSimA Proofs.CompilerSimB Proofs.CompilerSimC Proofs.CompilerSimD
open Proofs.CompilerSimF Proofs.CompilerSimG Proofs.CompilerSimH

namespace Proofs.CompilerSimI

/-- What a call of `vf` on `va` gives, with budget `mb` for the body. -/
def callRes (mb : Nat) (va vf : Val) : Res :=
  match vf with
  | .clo env' x b => let r := exec mb ((x, va) :: env') b; { r with depth := r.depth + 1 }
  | .recClo env' defs g => match lookupDef g defs with
    | some (.Fun x _ b) => let r := exec mb ((x, va) :: recEnv env' defs) b; { r with depth := r.depth + 1 }
    | _ => .done .wrong
  | _ => .done .wrong

theorem exec_app (n : Nat) (env : List (String × Val)) (f a : expr) :
    exec n env (.App f a) = (exec n env f).bind (fun vf => (exec n env a).bind (fun va =>
      match n with
      | 0 => .done .timeout
      | mb + 1 => callRes mb va vf)) := by
  rw [exec]; cases n <;> rfl

theorem bind_of_val {r : Res} {v : Val} (h : r.out = .val v) (k : Val → Res) :
    r.bind k = ⟨(k v).out, r.allocs + (k v).allocs, max r.depth (k v).depth⟩ := by
  simp [Res.bind, h]

theorem bind_of_nonval {r : Res} (h : ∀ v, r.out ≠ .val v) (k : Val → Res) :
    r.bind k = ⟨r.out, r.allocs, r.depth⟩ := by
  unfold Res.bind; split
  · next v hv => exact absurd hv (h v)
  · rfl

/-- A function value's block: its body, typed, and what calling it gives. -/
theorem clo_data {g : G} {Ψ : Heap} {mm : BitVec 64 → Option (BitVec 64)} {R p : Nat} {vf : Val} {ta tr : ty}
    (hv : ValType vf (.TFun ta tr)) (hb : BlkOf g Ψ mm R p vf) :
    ∃ envB x b Γ', Blk g Ψ mm R p envB x b ∧ EnvType envB Γ' ∧ HasType ((x, ta) :: Γ') b tr ∧
      ∀ mb va, callRes mb va vf =
        { exec mb ((x, va) :: envB) b with depth := (exec mb ((x, va) :: envB) b).depth + 1 } := by
  cases hv with
  | clo henv hb' => exact ⟨_, _, _, _, hb, henv, hb', fun _ _ => rfl⟩
  | @recClo env Γ defs f t henv hnd hfun hty hl =>
    obtain ⟨x, a, b, hld, hblk⟩ := hb
    obtain ⟨u, hm, hlu⟩ := Proofs.Compiler.lookupDef_mem hld
    rw [hl] at hlu; cases hlu
    have hty' := hty _ hm
    simp only at hty'
    cases hty' with
    | fun_ hbody =>
      exact ⟨_, _, _, _, hblk, Proofs.Compiler.recEnv_type henv hnd hfun hty, hbody,
        fun _ _ => by simp only [callRes, hld]⟩

theorem ofNat_toNat' (w : BitVec 64) : BitVec.ofNat 64 w.toNat = w :=
  BitVec.eq_of_toNat_eq (by simp)

theorem goal_app {g : G} (hG : Glob g) {n : Nat} {Γ : List (String × ty)} {f a : expr} {ta t : ty}
    (hcall : ∀ mb, n = mb + 1 → SimAt g mb) (hty : HasType Γ (.App f a) t)
    (htf : HasType Γ f (.TFun ta t)) (hta : HasType Γ a ta)
    (ihf : Goal g n Γ f) (iha : Goal g n Γ a) : Goal g n Γ (.App f a) := by
  intro env henv L C cs hpre hfv hbnd names next out n' Ψ m sp R d A hg hctx hsub hlen hroom hnl hacc hA
  simp only [cc] at hpre hbnd hg hroom hnl
  simp only [Proofs.CompilerBound.Bnd] at hbnd
  simp only [Proofs.CompilerBound.dep] at hroom hnl
  simp only [Codegen.gen] at hg
  cases hgf : Codegen.gen names next (cc L C cs f).1 with
  | Error _ => rw [hgf] at hg; cases hg
  | Ok r1 =>
  obtain ⟨cf, n1⟩ := r1
  rw [hgf] at hg; simp only at hg
  cases hga : Codegen.gen (none :: names) n1 (cc L C (cc L C cs f).2 a).1 with
  | Error _ => rw [hga] at hg; cases hg
  | Ok r2 =>
  obtain ⟨ca, n2⟩ := r2
  rw [hga] at hg; simp only [ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, -⟩ := hg
  have htop := hctx.top; have := base_lt g; have := hhi_lt g
  have hm1 := le_max_left (Proofs.CompilerBound.dep (cc L C cs f).1) (1 + Proofs.CompilerBound.dep (cc L C (cc L C cs f).2 a).1)
  have hm2 := le_max_right (Proofs.CompilerBound.dep (cc L C cs f).1) (1 + Proofs.CompilerBound.dep (cc L C (cc L C cs f).2 a).1)
  rw [sub_append] at hsub
  obtain ⟨hsf, hsr⟩ := hsub
  simp only [sub_append, sub_cons, sub_nil, List.length_append, List.length_cons, List.length_nil] at hsr
  obtain ⟨⟨cpush, -⟩, hsa, cpop, ccall, -⟩ := hsr
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hfvf : ∀ y ∈ Closure.fv f, y ∈ L ∨ y ∈ C := fun y hy => hfv y (by
    simp only [Closure.fv, Proofs.CompilerScope.mem_union]; exact Or.inl hy)
  have hfva : ∀ y ∈ Closure.fv a, y ∈ L ∨ y ∈ C := fun y hy => hfv y (by
    simp only [Closure.fv, Proofs.CompilerScope.mem_union]; exact Or.inr hy)
  have h1 := ihf env henv L C cs (pre_cc hpre) hfvf hbnd.1 names next cf n1 Ψ m sp R d A hgf hctx hsf
    (by omega) (by omega) (by omega) hacc hA
  have hw := good_ne_wrong (Proofs.Compiler.exec_good n env Γ _ t henv hty)
  rw [exec_app] at hw ⊢
  have gf := Proofs.Compiler.exec_good n env Γ f _ henv htf
  have ga := Proofs.Compiler.exec_good n env Γ a ta henv hta
  refine out_bind hw h1 (fun vf k m1 Ψ1 R1 hvf hp => ?_)
  have vtf := good_val gf hvf
  have hw1 := hw; rw [bind_of_val hvf] at hw1
  have ctx1 := ctx_keep hctx hp
  obtain ⟨-, hpc1, hrel1, -, -, -, hR1, hA1, -⟩ := hp
  have hψ : Ψ1 (m1.regs .RAX).toNat = some vf := by cases vtf <;> exact hrel1
  have h8 : g.st.lo.toNat + 8 ≤ sp := by omega
  have sp1 := step_pushM (g := g) (m := m1) (r := .RAX) (by rw [hpc1]; exact cpush) ctx1.rsp h8 (by omega)
  have ctx2 := ctx_push_none (v := m1.regs .RAX) hG ctx1 h8
  set m2 := pushM m1 sp (m1.regs .RAX) with hm2
  have hm2pc : m2.pc = m.pc + cf.length + 1 := by simp [m2, hpc1]
  have h2 := iha env henv L C (cc L C cs f).2 hpre hfva hbnd.2 (none :: names) n1 ca n2 Ψ1 m2 (sp - 8) R1 d
    (A + (exec n env f).allocs) hga ctx2 (sub_at hsa (by rw [hm2pc])) (by rw [hm2pc]; omega) (by omega)
    (by simp; omega) (by simp; omega) hA1
  cases hr2 : (exec n env a).out with
  | val va =>
    have vta := good_val ga hr2
    cases n with
    | zero =>
      have e : ((exec 0 env a).bind (fun va => match 0 with
          | 0 => Res.done .timeout
          | mb + 1 => callRes mb va vf)).out = .timeout := by
        rw [bind_of_val hr2]; rfl
      unfold Out; rw [e]; exact Or.inl rfl
    | succ mb =>
    rw [bind_of_val hr2] at hw1 ⊢
    rcases out_val hr2 h2 with ⟨k2, m3, Ψ2, R2, hp2⟩ | ⟨k2, he, ho⟩
    swap
    · exact out_oom (Ends.steps (.one sp1) he) (oomC_mono ho (le_max_left _ _) (Nat.le_add_right _ _)) hw1
    obtain ⟨hs2, hpc2, hrel2, hg2, hheap2, hRR2, hR2, hA2, hrsi2, hsp2, hdi2, hr82, hst2, hhp2⟩ := hp2
    -- pop the closure into r9
    have hrsp3 : m3.regs .RSP = BitVec.ofNat 64 (sp - 8) := by rw [hsp2]; simp [m2]
    have hv3 : m3.mem (m3.regs .RSP) = some (m1.regs .RAX) := by
      rw [hrsp3, hst2 _ (by rw [toNat_ofNat_lt' (by omega)]) (by rw [toNat_ofNat_lt' (by omega)]; omega)]
      simp [m2, pushM]
    have hval3 : valid g.st m3 (m3.regs .RSP) = true := by
      rw [hrsp3]
      simp only [valid, hrsp3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      left
      simp only [BitVec.le_def, BitVec.lt_def, toNat_ofNat_lt' (show sp - 8 < 2 ^ 64 by omega)]
      omega
    have hlt3 : m3.regs .RSP < g.st.base := by
      rw [hrsp3, BitVec.lt_def, toNat_ofNat_lt' (by omega)]; omega
    have s4 := step_pop (st := g.st) (m := m3) (r := .R9)
      (by rw [hpc2, hm2pc]; exact get_at cpop (by omega)) hval3 hlt3 hv3
    set m4 := X86.next (setReg (setReg m3 .RSP (m3.regs .RSP + 8)) .R9 (m1.regs .RAX)) with hm4
    have hrsp4 : m4.regs .RSP = BitVec.ofNat 64 sp := by
      simp only [m4, next_regs, setReg_other _ _ _ _ (show reg.RSP ≠ reg.R9 by decide), setReg_same, hrsp3]
      rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ofNat_add_ofNat]; congr 1; omega
    have hr4 : ∀ r, r ≠ .R9 → r ≠ .RSP → m4.regs r = m3.regs r := by
      intro r h1 h2; simp [m4, h1, h2]
    have hpc4 : m4.pc = m.pc + cf.length + 1 + ca.length + 1 := by simp [m4, hpc2, hm2pc]
    -- the call
    obtain ⟨envB, x, b, Γ', hblk, henvB, htyb, hcr⟩ := clo_data vtf (hheap2 _ _ (hg2 _ _ hψ))
    have hcallo := call_blk hG (hcall mb rfl) (mc := m4) (sp := sp) (R := R2) (d := d)
      (A := A + (exec (mb + 1) env f).allocs + (exec (mb + 1) env a).allocs) hblk henvB htyb vta hrel2
      (by rw [hpc4]; exact get_at ccall (by omega)) (by rw [hpc4]; omega)
      (by simp [m4, ofNat_toNat']) (by rw [hr4 _ (by decide) (by decide)])
      hrsp4 (by rw [hr4 _ (by decide) (by decide)]; exact hrsi2)
      (by rw [hr4 _ (by decide) (by decide), hr82, pushM_regs _ _ _ _ (by decide)]; exact ctx1.r8)
      (by rw [hr4 _ (by decide) (by decide), hdi2, pushM_regs _ _ _ _ (by decide)]; exact ctx1.rdi)
      hheap2 ⟨by have := ctx1.hR; omega, hR2⟩ hA2 h8 (by omega)
      (by omega)
    rw [← hcr mb va] at hcallo
    refine out_chain (.step sp1 (hs2.trans (.one s4))) hg2 hRR2 (by rw [hrsp4, ctx1.rsp])
      (by rw [hr4 _ (by decide) (by decide), hdi2, pushM_regs _ _ _ _ (by decide)])
      (by rw [hr4 _ (by decide) (by decide), hr82, pushM_regs _ _ _ _ (by decide)]) ?_ ?_ hcallo
      (by rw [hpc4]; simp only [List.length_append, List.length_cons, List.length_nil]; omega) rfl rfl
      (le_max_right _ _)
    · intro a' h0 h1
      show m3.mem a' = m1.mem a'
      rw [hst2 a' (by omega) h1]
      simp only [m2, pushM, next_mem]
      rw [if_neg]; intro e; subst e; rw [toNat_ofNat_lt' (by omega)] at h0; omega
    · intro a' h0 h1
      show m3.mem a' = m1.mem a'
      rw [hhp2 a' h0 (by omega)]
      exact keepH_push hG hR1 h8 (by omega) a' h0 h1
  | _ =>
    have hne : ∀ v, (exec n env a).out ≠ .val v := by simp [hr2]
    rw [bind_of_nonval hne]
    exact out_after (.one sp1) h2 hne rfl id

end Proofs.CompilerSimI

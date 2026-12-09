import Proofs.CompilerSimB
/-!
# Proofs: compiler — C1: `if` (milestone 2)
-/
open PDD ml.josc ml.josc.X86 Syntax Spec.Compiler Spec.Compiler.X86 Proofs.CompilerMachine Proofs.CompilerOps
open Closure Proofs.CompilerSim Proofs.CompilerSimA Proofs.CompilerSimB

namespace Proofs.CompilerSimC

/-! ## Composition with plain steps -/

theorem sub_at {code : List instr} {P Q : Nat} {c : List instr} (h : Sub code P c) (e : P = Q) : Sub code Q c :=
  e ▸ h

theorem get_at {code : List instr} {P Q : Nat} {i : instr} (h : code[P]? = some i) (e : P = Q) : code[Q]? = some i :=
  e ▸ h

/-- A machine that differs only in `pc` and flags keeps the frame. -/
theorem ctx_same {g : G} {Ψ : Heap} {env : List (String × Val)} {L C : List String} {names : List (Option String)}
    {sp R : Nat} {m m' : Machine} (h : Ctx g Ψ env L C names sp m R) (hr : m'.regs = m.regs) (hm : m'.mem = m.mem) :
    Ctx g Ψ env L C names sp m' R :=
  ⟨by rw [hr]; exact h.rsp, h.top, by rw [hm]; exact h.locs, by rw [hm]; exact h.caps, by rw [hm]; exact h.heap,
    by rw [hr]; exact h.rsi, h.hR, by rw [hr]; exact h.r8, by rw [hr]; exact h.rdi⟩

/-- Steps that change neither registers nor memory, before some code. -/
theorem out_pre {g : G} {Ψ : Heap} {m m1 : Machine} {P P1 : Nat} {out c : List instr} {sp R d A n k : Nat} {r : Res}
    (hs : Steps g.st g.code k m m1) (hr : m1.regs = m.regs) (hm : m1.mem = m.mem)
    (h : Out g Ψ m1 P1 c sp R d A n r) (hpc : P1 + c.length = P + out.length) :
    Out g Ψ m P out sp R d A n r := by
  cases ho : r.out with
  | val v =>
    rcases out_val ho h with ⟨k1, m', Ψ', R', hs1, hpc1, hrel, hg, hh, h1, h2, h3, hrsi, hrsp, hrdi, hr8, hst, hhp⟩ |
      ⟨k1, he, hoo⟩
    · exact out_of_post ho ⟨hs.trans hs1, by rw [hpc1, hpc], hrel, hg, hh, h1, h2, h3, hrsi, by rw [hrsp, hr],
        by rw [hrdi, hr], by rw [hr8, hr], fun a h0 h1 => by rw [hst a h0 h1, hm],
        fun a h0 h1 => by rw [hhp a h0 h1, hm]⟩
    · exact out_oom (Ends.steps hs he) hoo (by simp [ho])
  | _ => exact out_after hs h (by simp [ho]) rfl id

/-- Steps that change neither registers nor memory, after some code. -/
theorem out_suf {g : G} {Ψ : Heap} {m : Machine} {P : Nat} {c out : List instr} {sp R d A n : Nat} {r : Res}
    (h : Out g Ψ m P c sp R d A n r)
    (hext : ∀ m' : Machine, m'.pc = P + c.length → ∃ k m'', Steps g.st g.code k m' m'' ∧ m''.pc = P + out.length ∧
      m''.regs = m'.regs ∧ m''.mem = m'.mem) :
    Out g Ψ m P out sp R d A n r := by
  cases ho : r.out with
  | val v =>
    rcases out_val ho h with ⟨k1, m', Ψ', R', hs1, hpc1, hrel, hg, hh, h1, h2, h3, hrsi, hrsp, hrdi, hr8, hst, hhp⟩ |
      ⟨k1, he, hoo⟩
    · obtain ⟨k2, m'', hs2, hpc2, hr, hm⟩ := hext m' hpc1
      exact out_of_post ho ⟨hs1.trans hs2, hpc2, by rw [hr]; exact hrel, hg, by rw [hm]; exact hh, h1, h2, h3,
        by rw [hr]; exact hrsi, by rw [hr, hrsp], by rw [hr, hrdi], by rw [hr, hr8],
        fun a h0 h1 => by rw [hm, hst a h0 h1], fun a h0 h1 => by rw [hm, hhp a h0 h1]⟩
    · exact out_oom he hoo (by simp [ho])
  | _ => exact out_after (.refl m) h (by simp [ho]) rfl id

/-! ## `if` -/

theorem goal_if {g : G} (hG : Glob g) {n : Nat} {Γ : List (String × ty)} {c a b : expr} {t : ty}
    (htc : HasType Γ c .TBool) (hta : HasType Γ a t) (htb : HasType Γ b t)
    (ihc : Goal g n Γ c) (iha : Goal g n Γ a) (ihb : Goal g n Γ b) : Goal g n Γ (.If c a b) := by
  intro env henv L C cs hpre hfv hbnd names next out n' Ψ m sp R d A hg hctx hsub hlen hroom hnl hacc hA
  simp only [cc] at hpre hbnd hg hroom hnl
  simp only [Proofs.CompilerBound.Bnd] at hbnd
  simp only [Proofs.CompilerBound.dep] at hroom hnl
  simp only [Codegen.gen] at hg
  cases hgc : Codegen.gen names (next + 2) (cc L C cs c).1 with
  | Error _ => rw [hgc] at hg; cases hg
  | Ok r0 =>
  obtain ⟨ccd, n1⟩ := r0
  rw [hgc] at hg; simp only at hg
  cases hga : Codegen.gen names n1 (cc L C (cc L C cs c).2 a).1 with
  | Error _ => rw [hga] at hg; cases hg
  | Ok r1 =>
  obtain ⟨ca, n2⟩ := r1
  rw [hga] at hg; simp only at hg
  cases hgb : Codegen.gen names n2 (cc L C (cc L C (cc L C cs c).2 a).2 b).1 with
  | Error _ => rw [hgb] at hg; cases hg
  | Ok r2 =>
  obtain ⟨cb, n3⟩ := r2
  rw [hgb] at hg; simp only [ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, -⟩ := hg
  have htop := hctx.top; have := base_lt g
  have hmax1 := le_max_left (Proofs.CompilerBound.dep (cc L C cs c).1)
    (max (Proofs.CompilerBound.dep (cc L C (cc L C cs c).2 a).1) (Proofs.CompilerBound.dep (cc L C (cc L C (cc L C cs c).2 a).2 b).1))
  have hmax2 := le_max_right (Proofs.CompilerBound.dep (cc L C cs c).1)
    (max (Proofs.CompilerBound.dep (cc L C (cc L C cs c).2 a).1) (Proofs.CompilerBound.dep (cc L C (cc L C (cc L C cs c).2 a).2 b).1))
  have hmax3 := le_max_left (Proofs.CompilerBound.dep (cc L C (cc L C cs c).2 a).1) (Proofs.CompilerBound.dep (cc L C (cc L C (cc L C cs c).2 a).2 b).1)
  have hmax4 := le_max_right (Proofs.CompilerBound.dep (cc L C (cc L C cs c).2 a).1) (Proofs.CompilerBound.dep (cc L C (cc L C (cc L C cs c).2 a).2 b).1)
  rw [sub_append] at hsub
  obtain ⟨hsc, hsr⟩ := hsub
  simp only [sub_append, sub_cons, sub_nil, List.length_append, List.length_cons, List.length_nil] at hsr
  obtain ⟨⟨ccmp, cjcc, -⟩, hsa, ⟨cjmp, celse, -⟩, hsb, cend, -⟩ := hsr
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hfvc : ∀ y ∈ Closure.fv c, y ∈ L ∨ y ∈ C := fun y hy => hfv y (by
    simp only [Closure.fv, Proofs.CompilerScope.mem_union]; exact Or.inl (Or.inl hy))
  have hfva : ∀ y ∈ Closure.fv a, y ∈ L ∨ y ∈ C := fun y hy => hfv y (by
    simp only [Closure.fv, Proofs.CompilerScope.mem_union]; exact Or.inl (Or.inr hy))
  have hfvb : ∀ y ∈ Closure.fv b, y ∈ L ∨ y ∈ C := fun y hy => hfv y (by
    simp only [Closure.fv, Proofs.CompilerScope.mem_union]; exact Or.inr hy)
  have h1 := ihc env henv L C cs (pre_cc (pre_cc hpre)) hfvc hbnd.1 names (next + 2) ccd n1 Ψ m sp R d A hgc hctx hsc
    (by omega) (by omega) (by omega) hacc hA
  have hw := good_ne_wrong (Proofs.Compiler.exec_good n env Γ (.If c a b) t henv (.if_ htc hta htb))
  rw [exec] at hw ⊢
  have hgood := Proofs.Compiler.exec_good n env Γ c .TBool henv htc
  refine out_bind hw h1 (fun v k m1 Ψ1 R1 hv hp => ?_)
  obtain ⟨x, rfl⟩ := Proofs.Compiler.valType_bool (good_val hgood hv)
  have ctx1 := ctx_keep hctx hp
  obtain ⟨-, hpc1, hrel1, -, -, -, hR1, hA1, -⟩ := hp
  simp only [CompilerSim.Rel] at hrel1
  have s2 := step_cmp (st := g.st) (m := m1) (by rw [hpc1]; exact ccmp) (read_imm 3)
  set m2 := X86.next { m1 with flags := subFlags (m1.regs .RAX) (imm 3) } with hm2
  have f2 : holds m2.flags .NE = some (!x) := by
    simp only [m2, next_flags, holds, subFlags, hrel1, imm_lit 3 (by norm_num), sub_beq_zero]
    cases x <;> decide
  have c2 : g.code[m2.pc]? = some (.Jcc .NE next) := by
    simp only [m2, next_pc, hpc1]; exact get_at cjcc (by omega)
  have ctx2 := ctx_same ctx1 (m' := m2) (by simp [m2]) (by simp [m2])
  have hle : labelPos g.code next = some (m.pc + ccd.length + 2 + ca.length + 1) :=
    Proofs.CompilerLabels.labelPos_D hG.dl (get_at celse (by omega))
  have hlend : labelPos g.code (next + 1) = some (m.pc + ccd.length + 2 + ca.length + 2 + cb.length) :=
    Proofs.CompilerLabels.labelPos_D hG.dl (get_at cend (by omega))
  cases x
  · -- false: the else branch
    dsimp only
    have s3 := step_jcc_taken (st := g.st) c2 (by simpa using f2) hle
    set m3 : Machine := { m2 with pc := m.pc + ccd.length + 2 + ca.length + 1 } with hm3
    have s4 := step_label (st := g.st) (m := m3) (by simp only [m3]; exact get_at celse (by omega))
    have ctx4 := ctx_same ctx2 (m' := X86.next m3) (by simp [m3]) (by simp [m3])
    have h4 := ihb env henv L C (cc L C (cc L C cs c).2 a).2 hpre hfvb hbnd.2.2 names n2 cb n3 Ψ1 (X86.next m3) sp R1 d
      (A + (exec n env c).allocs) hgb ctx4 (sub_at hsb (by simp [m3] <;> omega)) (by simp [m3] <;> omega) (by omega)
      (by omega) hacc hA1
    refine out_pre (.step s2 (.step s3 (.one s4))) (by simp [m3, m2]) (by simp [m3, m2])
      (out_suf (out := cb ++ [.Label (next + 1)]) h4 fun m' hm' =>
        ⟨1, X86.next m', .one (step_label (by rw [hm']; exact get_at cend (by simp [m3] <;> omega))),
          by simp [hm'] <;> omega, by simp, by simp⟩) (by simp [m3] <;> omega)
  · -- true: the then branch, then over the else branch
    dsimp only
    have s3 := step_jcc_not (st := g.st) c2 (by simpa using f2) hle
    have ctx3 := ctx_same ctx2 (m' := X86.next m2) (by simp) (by simp)
    have h3 := iha env henv L C (cc L C cs c).2 (pre_cc hpre) hfva hbnd.2.1 names n1 ca n2 Ψ1 (X86.next m2) sp R1 d
      (A + (exec n env c).allocs) hga ctx3 (sub_at hsa (by simp [m2] <;> omega)) (by simp [m2] <;> omega) (by omega)
      (by omega) hacc hA1
    refine out_pre (.step s2 (.one s3)) (by simp [m2]) (by simp [m2])
      (out_suf (out := ca ++ ([.Jmp (next + 1), .Label next] ++ (cb ++ [.Label (next + 1)]))) h3 fun m' hm' => by
        have j1 := step_jmp (st := g.st) (m := m') (by rw [hm']; exact get_at cjmp (by simp [m2] <;> omega)) hlend
        have j2 := step_label (st := g.st) (m := { m' with pc := m.pc + ccd.length + 2 + ca.length + 2 + cb.length })
          (by dsimp only; exact get_at cend (by omega))
        exact ⟨2, _, .step j1 (.one j2), by simp [m2] <;> omega, by simp, by simp⟩) (by simp [m2] <;> omega)

end Proofs.CompilerSimC

import Proofs.CompilerSimD
/-!
# Proofs: compiler — C1: `and`, `or` (milestone 2)
-/
open PDD ml.josc ml.josc.X86 Syntax Spec.Compiler Spec.Compiler.X86 Proofs.CompilerMachine Proofs.CompilerOps
open Closure Proofs.CompilerSim Proofs.CompilerSimA Proofs.CompilerSimB Proofs.CompilerSimC Proofs.CompilerSimD

namespace Proofs.CompilerSimE

/-- What follows the left operand of a short-circuit operator stopping at `sb`. -/
def scK (sb : Bool) (rb : Res) : Val → Res
  | .bool x => if x = sb then .done (.val (.bool x)) else rb.bind (fun
      | .bool c => .done (.val (.bool c))
      | _ => .done .wrong)
  | _ => .done .wrong

theorem exec_and (n : Nat) (env : List (String × Val)) (a b : expr) :
    exec n env (.Binop .And a b) = (exec n env a).bind (scK false (exec n env b)) := by
  rw [exec]; congr 1; funext v
  cases v with
  | bool x => cases x <;> rfl
  | _ => rfl

theorem exec_or (n : Nat) (env : List (String × Val)) (a b : expr) :
    exec n env (.Binop .Or a b) = (exec n env a).bind (scK true (exec n env b)) := by
  rw [exec]; congr 1; funext v
  cases v with
  | bool x => cases x <;> rfl
  | _ => rfl

theorem goal_sc {g : G} (hG : Glob g) {n : Nat} {Γ : List (String × ty)} {op : binop} {a b : expr}
    {sb : Bool} {stop : ML.int} (hstop : imm stop = encode (.bool sb))
    (hgen : ∀ (names : List (Option String)) (next : ML.int) (a' b' : cexpr),
      Codegen.gen names next (.CBinop op a' b') = (match Codegen.gen names (next + 1) a' with
        | .Error m => .Error m
        | .Ok (ca, n1) => match Codegen.gen names n1 b' with
          | .Error m => .Error m
          | .Ok (cb, n2) => .Ok (ca ++ ([.Cmp (.Reg .RAX) (.Imm stop), .Jcc .E next] ++ (cb ++ [.Label next])), n2)))
    (hexec : ∀ env, exec n env (.Binop op a b) = (exec n env a).bind (scK sb (exec n env b)))
    (hdep : ∀ a' b', Proofs.CompilerBound.dep (.CBinop op a' b') =
      max (Proofs.CompilerBound.dep a') (Proofs.CompilerBound.dep b'))
    (hty : HasType Γ (.Binop op a b) .TBool) (hta : HasType Γ a .TBool) (htb : HasType Γ b .TBool)
    (iha : Goal g n Γ a) (ihb : Goal g n Γ b) : Goal g n Γ (.Binop op a b) := by
  intro env henv L C cs hpre hfv hbnd names next out n' Ψ m sp R d A hg hctx hsub hlen hroom hnl hacc hA
  simp only [cc] at hpre hbnd hg hroom hnl
  simp only [Proofs.CompilerBound.Bnd] at hbnd
  rw [hdep] at hroom hnl
  rw [hgen] at hg
  cases hga : Codegen.gen names (next + 1) (cc L C cs a).1 with
  | Error _ => rw [hga] at hg; cases hg
  | Ok r1 =>
  obtain ⟨ca, n1⟩ := r1
  rw [hga] at hg; simp only at hg
  cases hgb : Codegen.gen names n1 (cc L C (cc L C cs a).2 b).1 with
  | Error _ => rw [hgb] at hg; cases hg
  | Ok r2 =>
  obtain ⟨cb, n2⟩ := r2
  rw [hgb] at hg; simp only [ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, -⟩ := hg
  have htop := hctx.top; have := base_lt g
  have hm1 := le_max_left (Proofs.CompilerBound.dep (cc L C cs a).1) (Proofs.CompilerBound.dep (cc L C (cc L C cs a).2 b).1)
  have hm2 := le_max_right (Proofs.CompilerBound.dep (cc L C cs a).1) (Proofs.CompilerBound.dep (cc L C (cc L C cs a).2 b).1)
  rw [sub_append] at hsub
  obtain ⟨hsa, hsr⟩ := hsub
  simp only [sub_append, sub_cons, sub_nil, List.length_append, List.length_cons, List.length_nil] at hsr
  obtain ⟨⟨ccmp, cjcc, -⟩, hsb, clab, -⟩ := hsr
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hfva : ∀ y ∈ Closure.fv a, y ∈ L ∨ y ∈ C := fun y hy => hfv y (by
    simp only [Closure.fv, Proofs.CompilerScope.mem_union]; exact Or.inl hy)
  have hfvb : ∀ y ∈ Closure.fv b, y ∈ L ∨ y ∈ C := fun y hy => hfv y (by
    simp only [Closure.fv, Proofs.CompilerScope.mem_union]; exact Or.inr hy)
  have h1 := iha env henv L C cs (pre_cc hpre) hfva hbnd.1 names (next + 1) ca n1 Ψ m sp R d A hga hctx hsa
    (by omega) (by omega) (by omega) hacc hA
  have hw := good_ne_wrong (Proofs.Compiler.exec_good n env Γ _ .TBool henv hty)
  rw [hexec env] at hw ⊢
  have ga := Proofs.Compiler.exec_good n env Γ a .TBool henv hta
  have gb := Proofs.Compiler.exec_good n env Γ b .TBool henv htb
  refine out_bind hw h1 (fun va k m1 Ψ1 R1 hva hp => ?_)
  obtain ⟨x, rfl⟩ := Proofs.Compiler.valType_bool (good_val ga hva)
  have ctx1 := ctx_keep hctx hp
  obtain ⟨-, hpc1, hrel1, -, hheap1, -, hR1, hA1, hrsi1, -⟩ := hp
  simp only [CompilerSim.Rel] at hrel1
  have s2 := step_cmp (st := g.st) (m := m1) (by rw [hpc1]; exact ccmp) (read_imm stop)
  set m2 := X86.next { m1 with flags := subFlags (m1.regs .RAX) (imm stop) } with hm2
  have f2 : holds m2.flags .E = some (decide (x = sb)) := by
    simp only [m2, next_flags, holds, subFlags, hrel1, hstop, sub_beq_zero]
    cases x <;> cases sb <;> decide
  have c2 : g.code[m2.pc]? = some (.Jcc .E next) := by
    simp only [m2, next_pc, hpc1]; exact get_at cjcc (by omega)
  have hlab : labelPos g.code next = some (m.pc + ca.length + 2 + cb.length) :=
    Proofs.CompilerLabels.labelPos_D hG.dl (get_at clab (by omega))
  by_cases hx : x = sb
  · subst hx
    have s3 := step_jcc_taken (st := g.st) c2 (by simpa using f2) hlab
    have s4 := step_label (st := g.st) (m := { m2 with pc := m.pc + ca.length + 2 + cb.length })
      (by dsimp only; exact get_at clab (by omega))
    simp only [scK, if_pos rfl]
    exact out_of_post (v := .bool x) rfl (post_regs (.step s2 (.step s3 (.one s4)))
      (by simp only [next_pc, List.length_append, List.length_cons, List.length_nil]; omega)
      (by simp [m2, CompilerSim.Rel, hrel1]) (fun r _ _ _ => by simp [m2]) (by simp [m2]) hheap1 hR1 hA1 hrsi1 rfl)
  · have s3 := step_jcc_not (st := g.st) c2 (by simpa [hx] using f2) hlab
    have hwb : ((exec n env b).bind (fun
        | .bool c => .done (.val (.bool c))
        | _ => .done .wrong)).out ≠ .wrong := by
      intro e; apply hw; simp only [Res.bind, hva]; simp only [scK, if_neg hx]; exact e
    simp only [scK, if_neg hx]
    have ctx3 := ctx_same ctx1 (m' := X86.next m2) (by simp [m2]) (by simp [m2])
    have h3 := ihb env henv L C (cc L C cs a).2 hpre hfvb hbnd.2 names n1 cb n2 Ψ1 (X86.next m2) sp R1 d
      (A + (exec n env a).allocs) hgb ctx3 (sub_at hsb (by simp [m2, hpc1] <;> omega))
      (by simp [m2, hpc1] <;> omega) (by omega) (by omega) hacc hA1
    refine out_pre (.step s2 (.one s3)) (by simp [m2]) (by simp [m2])
      (out_bind (rest := [.Label next]) hwb h3 (fun vb k2 m3 Ψ2 R2 hvb hp2 => ?_)) (by simp [m2, hpc1] <;> omega)
    obtain ⟨c, rfl⟩ := Proofs.Compiler.valType_bool (good_val gb hvb)
    obtain ⟨-, hpc3, hrel3, -, hheap3, -, hR3, hA3, hrsi3, -⟩ := hp2
    have s5 := step_label (st := g.st) (m := m3) (by rw [hpc3]; exact get_at clab (by simp [m2, hpc1] <;> omega))
    exact out_of_post (v := .bool c) rfl (post_regs (.one s5) (by simp [hpc3]) (by simpa using hrel3)
      (fun r _ _ _ => by simp) (by simp) hheap3 hR3 hA3 hrsi3 rfl)

theorem goal_and {g : G} (hG : Glob g) {n : Nat} {Γ : List (String × ty)} {a b : expr}
    (hty : HasType Γ (.Binop .And a b) .TBool) (hta : HasType Γ a .TBool) (htb : HasType Γ b .TBool)
    (iha : Goal g n Γ a) (ihb : Goal g n Γ b) : Goal g n Γ (.Binop .And a b) :=
  goal_sc hG (sb := false) (stop := 1) (by rw [imm_lit 1 (by norm_num)]; decide)
    (fun _ _ _ _ => by simp only [Codegen.gen]; rfl) (fun env => exec_and n env a b) (fun _ _ => rfl)
    hty hta htb iha ihb

theorem goal_or {g : G} (hG : Glob g) {n : Nat} {Γ : List (String × ty)} {a b : expr}
    (hty : HasType Γ (.Binop .Or a b) .TBool) (hta : HasType Γ a .TBool) (htb : HasType Γ b .TBool)
    (iha : Goal g n Γ a) (ihb : Goal g n Γ b) : Goal g n Γ (.Binop .Or a b) :=
  goal_sc hG (sb := true) (stop := 3) (by rw [imm_lit 3 (by norm_num)]; decide)
    (fun _ _ _ _ => by simp only [Codegen.gen]; rfl) (fun env => exec_or n env a b) (fun _ _ => rfl)
    hty hta htb iha ihb

end Proofs.CompilerSimE

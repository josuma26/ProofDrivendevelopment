import Proofs.CompilerSimK
/-!
# Proofs: compiler — C1: the simulation at every budget (milestone 2)

By induction on the budget (a call runs its body with one unit less) and, inside, on the typing
derivation: every construct's case is one of the `goal_*` lemmas.
-/
open PDD ml.josc ml.josc.X86 Syntax Spec.Compiler Spec.Compiler.X86 Proofs.CompilerMachine Proofs.CompilerOps
open Closure Proofs.CompilerSim Proofs.CompilerSimA Proofs.CompilerSimB Proofs.CompilerSimC Proofs.CompilerSimD
open Proofs.CompilerSimE Proofs.CompilerSimF Proofs.CompilerSimG Proofs.CompilerSimH Proofs.CompilerSimI
open Proofs.CompilerSimJ Proofs.CompilerSimK

namespace Proofs.CompilerSimL

theorem applyOp_cmp_val {op : binop} {va vb : Val} {t : ty} (hop : op ∈ [binop.Lt, .Le, .Gt, .Ge, .Eq, .Ne])
    (hcase : (op ∈ [binop.Lt, .Le, .Gt, .Ge] ∧ ValType va .TNat ∧ ValType vb .TNat) ∨
      (op ∈ [binop.Eq, .Ne] ∧ isBase t = true ∧ ValType va t ∧ ValType vb t)) :
    ∃ r, applyOp op va vb = .val (.bool r) := by
  rcases hcase with ⟨h, ha, hb⟩ | ⟨h, hbt, ha, hb⟩
  · obtain ⟨a, rfl⟩ := Proofs.Compiler.valType_nat ha; obtain ⟨b, rfl⟩ := Proofs.Compiler.valType_nat hb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    cases t with
    | TNat =>
      obtain ⟨a, rfl⟩ := Proofs.Compiler.valType_nat ha; obtain ⟨b, rfl⟩ := Proofs.Compiler.valType_nat hb
      rcases h with rfl | rfl <;> exact ⟨_, rfl⟩
    | TBool =>
      obtain ⟨a, rfl⟩ := Proofs.Compiler.valType_bool ha; obtain ⟨b, rfl⟩ := Proofs.Compiler.valType_bool hb
      rcases h with rfl | rfl <;> exact ⟨_, rfl⟩
    | TUnit =>
      rw [Proofs.Compiler.valType_unit ha, Proofs.Compiler.valType_unit hb]
      rcases h with rfl | rfl <;> exact ⟨_, rfl⟩
    | TFun _ _ => simp [isBase] at hbt

/-- The simulation holds at every budget. -/
theorem sim_all {g : G} (hG : Glob g) : ∀ n, SimAt g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro Γ e t hty
  show Goal g n Γ e
  induction hty with
  | nat hn => exact goal_nat hn
  | bool => exact goal_bool
  | unit => exact goal_unit
  | var _ => exact goal_var hG
  | @arith Γ op a b hop hta htb iha ihb =>
    have hne : op ≠ .And ∧ op ≠ .Or := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
      constructor <;> rcases hop with rfl | rfl | rfl | rfl | rfl <;> decide
    refine goal_strict hG hne rfl rfl rfl (.arith hop hta htb) hta htb iha ihb
      (fun va vb ha hb m Q nx sp pre => ?_)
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
    refine goal_strict hG hne rfl rfl rfl (.cmp hop hta htb) hta htb iha ihb
      (fun va vb ha hb m Q nx sp pre => ?_)
    obtain ⟨r, hr⟩ := applyOp_cmp_val (t := .TNat) hop' (Or.inl ⟨hop, ha, hb⟩)
    exact op_cmp hop' hr pre sp
  | @eq Γ op a b t hop hbt hta htb iha ihb =>
    have hop' : op ∈ [binop.Lt, .Le, .Gt, .Ge, .Eq, .Ne] := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop ⊢; tauto
    have hne : op ≠ .And ∧ op ≠ .Or := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
      constructor <;> rcases hop with rfl | rfl <;> decide
    refine goal_strict hG hne hbt hbt rfl (.eq hop hbt hta htb) hta htb iha ihb
      (fun va vb ha hb m Q nx sp pre => ?_)
    obtain ⟨r, hr⟩ := applyOp_cmp_val hop' (Or.inr ⟨hop, hbt, ha, hb⟩)
    exact op_cmp hop' hr pre sp
  | @logic Γ op a b hop hta htb iha ihb =>
    have hty := HasType.logic hop hta htb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl | rfl
    · exact goal_and hG hty hta htb iha ihb
    · exact goal_or hG hty hta htb iha ihb
    · refine goal_strict hG (by decide) rfl rfl rfl hty hta htb iha ihb (fun va vb ha hb m Q nx sp pre => ?_)
      obtain ⟨x, rfl⟩ := Proofs.Compiler.valType_bool ha; obtain ⟨y, rfl⟩ := Proofs.Compiler.valType_bool hb
      exact op_xor pre sp
  | not hta iha => exact goal_not hG hta iha
  | let_ hta htb iha ihb => exact goal_let hG hta htb iha ihb
  | if_ htc hta htb ihc iha ihb => exact goal_if hG htc hta htb ihc iha ihb
  | fun_ _ _ => exact goal_fun hG
  | app htf hta ihf iha =>
    exact goal_app hG (fun mb h => ihn mb (by omega)) (.app htf hta) htf hta ihf iha
  | letrec hnd hfun hdty hbt _ ihb => exact goal_letrec hG hnd hfun hdty hbt ihb

end Proofs.CompilerSimL

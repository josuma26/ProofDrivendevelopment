import Proofs.CompilerTop
/-!
# Proofs: compiler — W1, every instruction of the compiled code can be encoded
-/
open PDD ml.josc ml.josc.X86 Syntax Spec.Compiler Proofs.CompilerMachine Proofs.CompilerC1 Proofs.CompilerTop

namespace Proofs.CompilerW1

def Enc (c : List Instr) : Prop := ∀ i ∈ c, Spec.Compiler.Encodable i

theorem enc_append {c1 c2 : List Instr} (h1 : Enc c1) (h2 : Enc c2) : Enc (c1 ++ c2) := by
  intro i hi; rcases List.mem_append.1 hi with h | h
  · exact h1 i h
  · exact h2 i h

theorem enc_cons {x : Instr} {c : List Instr} (hx : Spec.Compiler.Encodable x) (h : Enc c) : Enc (x :: c) := by
  intro i hi; rcases List.mem_cons.1 hi with rfl | h'
  · exact hx
  · exact h i h'
theorem enc_nil : Enc [] := by intro i hi; simp at hi

@[simp] theorem lit0 : (0 : ML.int).toInt = 0 := by decide
@[simp] theorem lit1 : (1 : ML.int).toInt = 1 := by decide
@[simp] theorem lit2 : (2 : ML.int).toInt = 2 := by decide
@[simp] theorem lit3 : (3 : ML.int).toInt = 3 := by decide
@[simp] theorem lit8 : (8 : ML.int).toInt = 8 := by decide

/-- Prove `Enc` of a concrete list: each instruction separately. -/
macro "enc_tac" : tactic => `(tactic| simp [Enc, Spec.Compiler.Encodable, Spec.Compiler.Encodable.OkSrc,
  Spec.Compiler.Encodable.OkDst, Spec.Compiler.Encodable.Disp, isMem])

theorem enc_operate (op : binop) (nx : ML.int) : Enc (Codegen.operate op nx).1 := by
  cases op <;> simp (config := {decide := true}) only [Codegen.operate, List.cons_append, List.nil_append,
    ite_true, ite_false, reduceCtorEq, beq_self_eq_true] <;> enc_tac

theorem enc_app {a b : List Instr} : Enc (a ++ b) ↔ Enc a ∧ Enc b := by
  simp only [Enc, List.mem_append]; constructor
  · intro h; exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨h1, h2⟩ i (hi | hi); exacts [h1 i hi, h2 i hi]

theorem enc_nat (n : ML.int) : Enc (Codegen.nat_const n) := by
  unfold Codegen.nat_const; split <;> enc_tac

theorem gen_enc : ∀ (e : expr) (names : List (Option String)) (next n' : ML.int) (c : List Instr),
    Codegen.gen names next e = .Ok (c, n') → names.length + constructs e < 2 ^ 28 → Enc c := by
  intro e
  induction e with
  | Nat n =>
    intro names next n' c hg _
    simp only [Codegen.gen, ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, -⟩ := hg
    exact enc_nat n
  | Bool b =>
    intro names next n' c hg _
    simp only [Codegen.gen, ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, -⟩ := hg
    enc_tac
  | Unit =>
    intro names next n' c hg _
    simp only [Codegen.gen, ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, -⟩ := hg
    enc_tac
  | Var x =>
    intro names next n' c hg hs
    simp only [Codegen.gen] at hg
    cases hsl : Codegen.slot x names with
    | none => simp [hsl] at hg
    | some i =>
      simp only [hsl, ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, -⟩ := hg
      simp only [constructs] at hs
      obtain ⟨j, hj, hij⟩ := slot_rel (by omega) hsl
      have := slotN_lt hj
      have h8 : ((8 : ML.int) * i).toInt = 8 * j := by
        rw [Proofs.Compiler.toInt_mul _ _ (by rw [lit8, hij]; omega), lit8, hij]
      simp [Enc, Spec.Compiler.Encodable, Spec.Compiler.Encodable.OkSrc, Spec.Compiler.Encodable.Disp, h8]
      omega
  | Not a iha =>
    intro names next n' c hg hs
    simp only [Codegen.gen] at hg
    cases ha : Codegen.gen names next a with
    | Error _ => simp [ha] at hg
    | Ok r1 =>
    obtain ⟨ca, n1⟩ := r1
    simp only [ha, ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, -⟩ := hg
    simp only [constructs] at hs
    rw [enc_app]; exact ⟨iha _ _ _ _ ha (by omega), by enc_tac⟩
  | Let x t a b iha ihb =>
    intro names next n' c hg hs
    simp only [Codegen.gen] at hg
    cases ha : Codegen.gen names next a with
    | Error _ => simp [ha] at hg
    | Ok r1 =>
    obtain ⟨ca, n1⟩ := r1
    cases hb : Codegen.gen (some x :: names) n1 b with
    | Error _ => simp [ha, hb] at hg
    | Ok r2 =>
    obtain ⟨cb, n2⟩ := r2
    simp only [ha, hb, ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, -⟩ := hg
    simp only [constructs] at hs
    simp only [enc_app]
    exact ⟨iha _ _ _ _ ha (by omega), by enc_tac, ihb _ _ _ _ hb (by simp; omega), by enc_tac⟩
  | If cnd a b ihc iha ihb =>
    intro names next n' c hg hs
    simp only [Codegen.gen] at hg
    cases hc : Codegen.gen names (next + 2) cnd with
    | Error _ => simp [hc] at hg
    | Ok r0 =>
    obtain ⟨cc, n1⟩ := r0
    cases ha : Codegen.gen names n1 a with
    | Error _ => simp [hc, ha] at hg
    | Ok r1 =>
    obtain ⟨ca, n2⟩ := r1
    cases hb : Codegen.gen names n2 b with
    | Error _ => simp [hc, ha, hb] at hg
    | Ok r2 =>
    obtain ⟨cb, n3⟩ := r2
    simp only [hc, ha, hb, ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, -⟩ := hg
    simp only [constructs] at hs
    simp only [enc_app]
    exact ⟨ihc _ _ _ _ hc (by omega), by enc_tac, iha _ _ _ _ ha (by omega), by enc_tac,
      ihb _ _ _ _ hb (by omega), by enc_tac⟩
  | Binop op a b iha ihb =>
    intro names next n' c hg hs
    simp only [constructs] at hs
    by_cases hlog : op = .And ∨ op = .Or
    · have hg' : Codegen.gen names next (.Binop op a b) = (match Codegen.gen names (next + 1) a with
          | .Error m => .Error m
          | .Ok (ca, n1) => match Codegen.gen names n1 b with
            | .Error m => .Error m
            | .Ok (cb, n2) => .Ok (ca ++ ([.Cmp (.Reg .RAX) (.Imm (if op = .And then 1 else 3)), .Jcc .E next] ++
                (cb ++ [.Label next])), n2)) := by
        rcases hlog with rfl | rfl <;> rfl
      rw [hg'] at hg
      cases ha : Codegen.gen names (next + 1) a with
      | Error _ => simp [ha] at hg
      | Ok r1 =>
      obtain ⟨ca, n1⟩ := r1
      cases hb : Codegen.gen names n1 b with
      | Error _ => simp [ha, hb] at hg
      | Ok r2 =>
      obtain ⟨cb, n2⟩ := r2
      simp only [ha, hb, ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, -⟩ := hg
      simp only [enc_app]
      refine ⟨iha _ _ _ _ ha (by omega), ?_, ihb _ _ _ _ hb (by omega), by enc_tac⟩
      split <;> enc_tac
    · have hne : op ≠ .And ∧ op ≠ .Or := by tauto
      rw [gen_strict_eq hne] at hg
      cases ha : Codegen.gen names next a with
      | Error _ => simp [ha] at hg
      | Ok r1 =>
      obtain ⟨ca, n1⟩ := r1
      cases hb : Codegen.gen (none :: names) n1 b with
      | Error _ => simp [ha, hb] at hg
      | Ok r2 =>
      obtain ⟨cb, n2⟩ := r2
      simp only [ha, hb, ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, -⟩ := hg
      simp only [enc_app]
      exact ⟨iha _ _ _ _ ha (by omega), by enc_tac, ihb _ _ _ _ hb (by simp; omega), by enc_tac,
        enc_operate op n2⟩

theorem _root_.Spec.Compiler.W1_proof : Spec.Compiler.W1 := by
  intro e code tc hc
  simp only [Codegen.compile] at hc
  cases ht : Typecheck.type_of [] e with
  | Error _ => simp [ht] at hc
  | Ok t =>
  simp only [ht] at hc
  split_ifs at hc with hbig
  have hsize := (Proofs.Compiler.small_iff e).1 hbig
  have hp : Codegen.program e = .Ok code := by
    cases t <;> (simp only at hc; split at hc <;> simp_all)
  obtain ⟨c, n', hg, rfl⟩ := program_eq hp
  have hdep := depth_eq e hsize
  have hdl := dep_lt e
  have h8 : ((8 : ML.int) * Codegen.depth e).toInt = 8 * dep e := by
    rw [Proofs.Compiler.toInt_mul _ _ (by rw [lit8, hdep]; omega), lit8, hdep]
  show Enc _
  simp only [enc_app]
  refine ⟨?_, gen_enc e [] _ _ c hg (by simpa using hsize), by simp [post]; enc_tac⟩
  simp [pre, Enc, Spec.Compiler.Encodable, Spec.Compiler.Encodable.OkSrc, Spec.Compiler.Encodable.OkDst,
    Spec.Compiler.Encodable.Disp, isMem, h8]
  omega

end Proofs.CompilerW1

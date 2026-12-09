import Proofs.CompilerBound
/-!
# Proofs: compiler — W1, every instruction of the compiled code can be encoded
-/
open PDD ml.josc ml.josc.X86 Syntax Spec.Compiler Closure Proofs.CompilerScope Proofs.CompilerBound
open Proofs.CompilerCount (toInt_mul add_fits one_toInt)

namespace Proofs.CompilerW1

abbrev Instr := ml.josc.X86.instr

def Enc (c : List Instr) : Prop := ∀ i ∈ c, Spec.Compiler.Encodable i

theorem enc_app {a b : List Instr} : Enc (a ++ b) ↔ Enc a ∧ Enc b := by
  simp only [Enc, List.mem_append]; constructor
  · intro h; exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨h1, h2⟩ i (hi | hi); exacts [h1 i hi, h2 i hi]

theorem enc_cons {x : Instr} {c : List Instr} : Enc (x :: c) ↔ Spec.Compiler.Encodable x ∧ Enc c := by
  simp [Enc]

theorem enc_nil : Enc [] := by intro i hi; simp at hi

@[simp] theorem lit0 : (0 : ML.int).toInt = 0 := by decide
@[simp] theorem lit1 : (1 : ML.int).toInt = 1 := by decide
@[simp] theorem lit2 : (2 : ML.int).toInt = 2 := by decide
@[simp] theorem lit3 : (3 : ML.int).toInt = 3 := by decide
@[simp] theorem lit8 : (8 : ML.int).toInt = 8 := by decide
@[simp] theorem lit16 : (16 : ML.int).toInt = 16 := by decide

/-- Prove `Enc` of a concrete list: each instruction separately. -/
macro "enc_tac" : tactic => `(tactic| simp [Enc, Spec.Compiler.Encodable, Spec.Compiler.Encodable.OkSrc,
  Spec.Compiler.Encodable.OkDst, Spec.Compiler.Encodable.Disp, isMem])

theorem enc_operate (op : binop) (nx : ML.int) : Enc (Codegen.operate op nx).1 := by
  cases op <;> simp (config := {decide := true}) only [Codegen.operate, List.cons_append, List.nil_append,
    ite_true, ite_false, reduceCtorEq, beq_self_eq_true] <;> enc_tac

theorem enc_nat (n : ML.int) : Enc (Codegen.nat_const n) := by
  unfold Codegen.nat_const; split <;> enc_tac

/-! Small numbers. -/

theorem mul8 (x : ML.int) (k : Int) (hx : x.toInt = k) (h : 0 ≤ k ∧ k < 2 ^ 28) : (8 * x).toInt = 8 * k := by
  rw [toInt_mul _ _ (by rw [lit8, hx]; omega), lit8, hx]

theorem add16 (x : ML.int) (k : Int) (hx : x.toInt = k) (h : 0 ≤ k ∧ k < 2 ^ 31) : (16 + x).toInt = 16 + k := by
  rw [add_fits _ _ 16 k lit16 hx (by omega)]

theorem add2 (x : ML.int) (k : Int) (hx : x.toInt = k) (h : 0 ≤ k ∧ k < 2 ^ 28) : (2 + x).toInt = 2 + k := by
  rw [add_fits _ _ 2 k lit2 hx (by omega)]

/-- The code reading a local or captured variable. -/
theorem enc_load {names : List (Option String)} {v : cexpr} {c : List Instr} {N : Nat} (hN : N < 2 ^ 27)
    (hl : names.length ≤ N + 2) (hv : ∀ i, v = .CEnv i → 0 ≤ i.toInt ∧ i.toInt < N)
    (h : Codegen.load names v = .Ok c) : Enc c := by
  unfold Codegen.load at h
  split at h
  · rename_i x
    cases hs : Codegen.slot x names with
    | none => rw [hs] at h; cases h
    | some i =>
      rw [hs] at h; cases h
      have hb := slot_bnd (by omega) hs
      have := mul8 i i.toInt rfl (by omega)
      enc_tac; rw [this]; omega
  · rename_i i
    split at h
    · cases h
    · cases h
      have hi := hv i rfl
      have hlen := length_toInt names (by omega)
      have h1 : ((ML.List.length names) - 1).toInt = names.length - 1 := by
        rw [Proofs.CompilerCount.toInt_sub _ _ (by rw [hlen, one_toInt]; omega), hlen, one_toInt]
      rename_i hne
      have hpos : 1 ≤ names.length := by cases names <;> simp_all
      have m1 := mul8 _ _ h1 (by omega)
      have m2 := add16 _ _ (mul8 i i.toInt rfl (by omega)) (by omega)
      enc_tac; rw [m1, m2]; omega
  · cases h

theorem enc_store_caps {names : List (Option String)} {addr : List Instr} {N : Nat} (hN : N < 2 ^ 27)
    (hl : names.length ≤ N + 2) (ha : Enc addr) :
    ∀ (caps : List cexpr) (j : ML.int) (c : List Instr), 0 ≤ j.toInt → j.toInt + caps.length ≤ N →
      CapsBnd N caps → Codegen.store_caps names addr j caps = .Ok c → Enc c
  | [], _, c, _, _, _, h => by simp [Codegen.store_caps] at h; subst h; exact enc_nil
  | v :: rest, j, c, hj, hjl, hc, h => by
    simp only [List.length_cons] at hjl
    unfold Codegen.store_caps at h
    cases h1 : Codegen.load names v <;> cases h2 : Codegen.store_caps names addr (j + 1) rest <;>
      simp only [h1, h2] at h <;> try (cases h; done)
    rename_i cv cr
    cases h
    have hj1 : (j + 1).toInt = j.toInt + 1 := ML.int.toInt_add_one _ (by omega)
    have e1 := enc_load hN hl (hc v (List.mem_cons_self ..)) h1
    have e2 := enc_store_caps hN hl ha rest (j + 1) cr (by omega) (by omega)
      (fun c hm => hc c (List.mem_cons_of_mem _ hm)) h2
    have m := add16 _ _ (mul8 j j.toInt rfl (by omega)) (by omega)
    rw [enc_app, enc_app, enc_app]
    refine ⟨e1, ha, ?_, e2⟩
    simp [Enc, Spec.Compiler.Encodable, Spec.Compiler.Encodable.OkSrc, Spec.Compiler.Encodable.Disp, isMem, m]; omega

theorem enc_heap_check (w : ML.int) (h : 0 ≤ w.toInt ∧ w.toInt < 2 ^ 27 + 2) : Enc (Codegen.heap_check w) := by
  have := mul8 w w.toInt rfl (by omega)
  unfold Codegen.heap_check; enc_tac; rw [this]; omega

theorem enc_block_head (k n : ML.int) : Enc (Codegen.block_head k n) := by
  unfold Codegen.block_head; enc_tac

theorem enc_alloc (N : Nat) (hN : N < 2 ^ 27) :
    ∀ defs : List (String × ML.int × List cexpr), (∀ d ∈ defs, d.2.2.length < N ∧ CapsBnd N d.2.2) →
      Enc (Codegen.alloc defs)
  | [], _ => by simp [Codegen.alloc]; exact enc_nil
  | (f, k, caps) :: rest, h => by
    have hm := h _ (List.mem_cons_self ..)
    simp only at hm
    have hn := length_toInt caps (by omega)
    have m := mul8 _ _ (add2 _ _ hn (by omega)) (by omega)
    simp only [Codegen.alloc]
    rw [enc_app, enc_app, enc_app]
    exact ⟨enc_heap_check _ (by rw [add2 _ _ hn (by omega)]; omega), enc_block_head _ _,
      by enc_tac; rw [m]; omega, enc_alloc N hN rest (fun d hd => h d (List.mem_cons_of_mem _ hd))⟩

theorem enc_fill (N : Nat) (hN : N < 2 ^ 27) (names : List (Option String)) (hl : names.length ≤ N + 2) :
    ∀ (defs : List (String × ML.int × List cexpr)) (c : List Instr),
      (∀ d ∈ defs, d.2.2.length < N ∧ CapsBnd N d.2.2) → Codegen.fill names defs = .Ok c → Enc c
  | [], c, _, h => by simp [Codegen.fill] at h; subst h; exact enc_nil
  | (f, k, caps) :: rest, c, hd, h => by
    have hm := hd _ (List.mem_cons_self ..)
    simp only at hm
    unfold Codegen.fill at h
    split_ifs at h
    cases hs : Codegen.slot f names with
    | none => simp [hs] at h
    | some i =>
    simp only [hs] at h
    cases h1 : Codegen.store_caps names [.Mov (.Reg .RCX) (.Mem .RSP (8 * i))] 0 caps <;>
      cases h2 : Codegen.fill names rest <;> simp only [h1, h2] at h <;> try (cases h; done)
    rename_i cs cr
    cases h
    have hb := slot_bnd (by omega) hs
    have m := mul8 i i.toInt rfl (by omega)
    have ea : Enc [.Mov (.Reg .RCX) (.Mem .RSP (8 * i))] := by enc_tac; rw [m]; omega
    rw [enc_app]
    exact ⟨enc_store_caps hN hl ea caps 0 cs (by simp) (by simp; omega) hm.2 h1,
      enc_fill N hN names hl rest cr (fun d hd' => hd d (List.mem_cons_of_mem _ hd')) h2⟩

/-- Every instruction `gen` emits is encodable, when the closure indices and counts are below `N`
and the stack slots in use stay below `N + 2`. -/
theorem gen_enc (N : Nat) (hN : N < 2 ^ 27) : ∀ (c : cexpr) (names : List (Option String)) (next n' : ML.int)
    (out : List Instr), Codegen.gen names next c = .Ok (out, n') → Bnd N c → names.length + dep c ≤ N + 2 →
    Enc out
  | .CNat k, names, next, n', out, h, _, _ => by
    simp only [Codegen.gen, ML.result.Ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact enc_nat k
  | .CBool b, names, next, n', out, h, _, _ => by
    simp only [Codegen.gen, ML.result.Ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; enc_tac
  | .CUnit, names, next, n', out, h, _, _ => by
    simp only [Codegen.gen, ML.result.Ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; enc_tac
  | .CVar x, names, next, n', out, h, _, hl => by
    simp only [Codegen.gen] at h
    cases hl' : Codegen.load names (.CVar x) with
    | Error _ => simp [hl'] at h
    | Ok c => simp only [hl', ML.result.Ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
              exact enc_load hN (by simp [dep] at hl; omega) (by intro i hi; cases hi) hl'
  | .CEnv j, names, next, n', out, h, hb, hl => by
    simp only [Codegen.gen] at h
    cases hl' : Codegen.load names (.CEnv j) with
    | Error _ => simp [hl'] at h
    | Ok c => simp only [hl', ML.result.Ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
              exact enc_load hN (by simp [dep] at hl; omega) (by intro i hi; cases hi; exact hb) hl'
  | .CBinop op a b, names, next, n', out, h, hb, hl => by
    cases op
    case And | Or =>
      simp only [Codegen.gen] at h
      cases ha : Codegen.gen names (next + 1) a with
      | Error _ => simp [ha] at h
      | Ok r1 =>
      obtain ⟨ca, n1⟩ := r1
      cases hbb : Codegen.gen names n1 b with
      | Error _ => simp [ha, hbb] at h
      | Ok r2 =>
      obtain ⟨cb, n2⟩ := r2
      simp only [ha, hbb, ML.result.Ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
      simp only [dep] at hl; simp only [Bnd] at hb
      have e1 := gen_enc N hN a names _ _ ca ha hb.1 (by omega)
      have e2 := gen_enc N hN b names _ _ cb hbb hb.2 (by omega)
      rw [enc_app, enc_app, enc_app]; exact ⟨e1, by enc_tac, e2, by enc_tac⟩
    all_goals
      simp only [Codegen.gen] at h
      cases ha : Codegen.gen names next a with
      | Error _ => simp [ha] at h
      | Ok r1 =>
      obtain ⟨ca, n1⟩ := r1
      cases hbb : Codegen.gen (none :: names) n1 b with
      | Error _ => simp [ha, hbb] at h
      | Ok r2 =>
      obtain ⟨cb, n2⟩ := r2
      simp only [ha, hbb, ML.result.Ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
      simp only [dep] at hl; simp only [Bnd] at hb
      have e1 := gen_enc N hN a names _ _ ca ha hb.1 (by omega)
      have e2 := gen_enc N hN b (none :: names) _ _ cb hbb hb.2 (by simp; omega)
      rw [enc_app, enc_app, enc_app, enc_app]
      exact ⟨e1, by enc_tac, e2, by enc_tac, enc_operate _ _⟩
  | .CApp a b, names, next, n', out, h, hb, hl => by
    simp only [Codegen.gen] at h
    cases ha : Codegen.gen names next a with
    | Error _ => simp [ha] at h
    | Ok r1 =>
    obtain ⟨ca, n1⟩ := r1
    cases hbb : Codegen.gen (none :: names) n1 b with
    | Error _ => simp [ha, hbb] at h
    | Ok r2 =>
    obtain ⟨cb, n2⟩ := r2
    simp only [ha, hbb, ML.result.Ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
    simp only [dep] at hl; simp only [Bnd] at hb
    have e1 := gen_enc N hN a names _ _ ca ha hb.1 (by omega)
    have e2 := gen_enc N hN b (none :: names) _ _ cb hbb hb.2 (by simp; omega)
    rw [enc_app, enc_app]; exact ⟨e1, by enc_tac, by rw [enc_app]; exact ⟨e2, by enc_tac⟩⟩
  | .CNot a, names, next, n', out, h, hb, hl => by
    simp only [Codegen.gen] at h
    cases ha : Codegen.gen names next a with
    | Error _ => simp [ha] at h
    | Ok r1 =>
    obtain ⟨ca, n1⟩ := r1
    simp only [ha, ML.result.Ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
    simp only [dep] at hl; simp only [Bnd] at hb
    rw [enc_app]; exact ⟨gen_enc N hN a names _ _ ca ha hb (by omega), by enc_tac⟩
  | .CLet x a b, names, next, n', out, h, hb, hl => by
    simp only [Codegen.gen] at h
    cases ha : Codegen.gen names next a with
    | Error _ => simp [ha] at h
    | Ok r1 =>
    obtain ⟨ca, n1⟩ := r1
    cases hbb : Codegen.gen (some x :: names) n1 b with
    | Error _ => simp [ha, hbb] at h
    | Ok r2 =>
    obtain ⟨cb, n2⟩ := r2
    simp only [ha, hbb, ML.result.Ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
    simp only [dep] at hl; simp only [Bnd] at hb
    have e1 := gen_enc N hN a names _ _ ca ha hb.1 (by omega)
    have e2 := gen_enc N hN b (some x :: names) _ _ cb hbb hb.2 (by simp; omega)
    rw [enc_app, enc_app, enc_app]; exact ⟨e1, by enc_tac, e2, by enc_tac⟩
  | .CIf c a b, names, next, n', out, h, hb, hl => by
    simp only [Codegen.gen] at h
    cases hc : Codegen.gen names (next + 2) c with
    | Error _ => simp [hc] at h
    | Ok r0 =>
    obtain ⟨cc, n1⟩ := r0
    cases ha : Codegen.gen names n1 a with
    | Error _ => simp [hc, ha] at h
    | Ok r1 =>
    obtain ⟨ca, n2⟩ := r1
    cases hbb : Codegen.gen names n2 b with
    | Error _ => simp [hc, ha, hbb] at h
    | Ok r2 =>
    obtain ⟨cb, n3⟩ := r2
    simp only [hc, ha, hbb, ML.result.Ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
    simp only [dep] at hl; simp only [Bnd] at hb
    have e0 := gen_enc N hN c names _ _ cc hc hb.1 (by omega)
    have e1 := gen_enc N hN a names _ _ ca ha hb.2.1 (by omega)
    have e2 := gen_enc N hN b names _ _ cb hbb hb.2.2 (by omega)
    rw [enc_app, enc_app, enc_app, enc_app, enc_app]; exact ⟨e0, by enc_tac, e1, by enc_tac, e2, by enc_tac⟩
  | .CClo k caps, names, next, n', out, h, hb, hl => by
    simp only [Codegen.gen] at h
    cases hs : Codegen.store_caps names [.Mov (.Reg .RCX) (.Reg .RSI)] 0 caps with
    | Error _ => simp [hs] at h
    | Ok cs =>
    simp only [hs, ML.result.Ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
    simp only [dep] at hl; simp only [Bnd] at hb
    have hn := length_toInt caps (by omega)
    have e1 := enc_store_caps hN (by omega) (by enc_tac) caps 0 cs (by simp) (by simp; omega) hb.2 hs
    have m := mul8 _ _ (add2 _ _ hn (by omega)) (by omega)
    rw [enc_app, enc_app, enc_app]
    exact ⟨enc_heap_check _ (by rw [add2 _ _ hn (by omega)]; omega), enc_block_head _ _, e1, by enc_tac; rw [m]; omega⟩
  | .CLetrec defs b, names, next, n', out, h, hb, hl => by
    simp only [Codegen.gen] at h
    cases hf : Codegen.fill (Codegen.bind_names defs names) defs with
    | Error _ => simp [hf] at h
    | Ok cf =>
    cases hbb : Codegen.gen (Codegen.bind_names defs names) next b with
    | Error _ => simp [hf, hbb] at h
    | Ok r2 =>
    obtain ⟨cb, n1⟩ := r2
    simp only [hf, hbb, ML.result.Ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
    simp only [dep] at hl; simp only [Bnd] at hb
    have hlen2 : (Codegen.bind_names defs names).length = defs.length + names.length := by
      rw [bind_names_eq]; simp
    have e2 := gen_enc N hN b _ _ _ cb hbb hb.2.2 (by rw [hlen2]; omega)
    have hd := length_toInt defs (by omega)
    have m := mul8 _ _ hd (by omega)
    rw [enc_app, enc_app, enc_app]
    exact ⟨enc_alloc N hN defs hb.2.1, enc_fill N hN _ (by rw [hlen2]; omega) defs cf hb.2.1 hf, e2,
      by enc_tac; rw [m]; omega⟩

theorem enc_stack_check (c : cexpr) (k : Int) (hk : 0 ≤ k ∧ k ≤ 2) (h : dep c < 2 ^ 27) (x : ML.int)
    (hx : x.toInt = k + dep c) : Enc (Codegen.stack_check x) := by
  have m := mul8 x _ hx (by omega)
  unfold Codegen.stack_check; enc_tac; rw [m]; omega

theorem enc_gen_codes (N : Nat) (hN : N < 2 ^ 27) : ∀ (codes : List code) (k next n' : ML.int) (out : List Instr),
    CodesBnd N codes → Codegen.gen_codes k next codes = .Ok (out, n') → Enc out
  | [], _, _, _, out, _, h => by
    simp only [Codegen.gen_codes, ML.result.Ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact enc_nil
  | (arg, body) :: rest, k, next, n', out, hc, h => by
    obtain ⟨hb, hd⟩ := hc _ (List.mem_cons_self ..)
    simp only at hb hd
    simp only [Codegen.gen_codes] at h
    cases h1 : Codegen.gen [some arg, none] next body with
    | Error _ => simp [h1] at h
    | Ok r1 =>
    obtain ⟨cb, n1⟩ := r1
    cases h2 : Codegen.gen_codes (k + 1) n1 rest with
    | Error _ => simp [h1, h2] at h
    | Ok r2 =>
    obtain ⟨cr, n2⟩ := r2
    simp only [h1, h2, ML.result.Ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
    have e1 := gen_enc N hN body _ _ _ cb h1 hb (by simp; omega)
    have e2 := enc_gen_codes N hN rest _ _ _ cr (fun c hm => hc c (List.mem_cons_of_mem _ hm)) h2
    have hx := add2 _ _ (depth_eq body (by omega)) (by omega)
    rw [enc_app, enc_app, enc_app, enc_app, enc_app]
    exact ⟨by enc_tac, enc_stack_check body 2 (by omega) (by omega) _ hx, by enc_tac, e1, by enc_tac, e2⟩

theorem _root_.Spec.Compiler.W1_proof : Spec.Compiler.W1 := by
  intro e code tc hcomp
  unfold Codegen.compile at hcomp
  split at hcomp
  · cases hcomp
  rename_i t ht
  split_ifs at hcomp with hbig
  have hs := (Proofs.CompilerCount.small_iff e).1 hbig
  generalize hN : constructs e = N at hs
  have r := cc_bnd e [] [] [] N (by simp) (by omega) (by omega) (fun c hc => by simp at hc)
  revert hcomp
  cases hp : Codegen.program e with
  | Error _ => intro h; cases t <;> simp at h
  | Ok pc =>
  intro hcomp
  have hpc : pc = code := by cases t <;> simp at hcomp <;> exact hcomp.1
  subst hpc
  unfold Codegen.program at hp
  simp only [Closure.convert] at hp
  cases h1 : Codegen.gen [] (Codegen.first_label + ML.List.length (cc [] [] [] e).2) (cc [] [] [] e).1 with
  | Error _ => simp [h1] at hp
  | Ok r1 =>
  obtain ⟨cm, n1⟩ := r1
  cases h2 : Codegen.gen_codes 0 n1 (cc [] [] [] e).2 with
  | Error _ => simp [h1, h2] at hp
  | Ok r2 =>
  obtain ⟨cc', n2⟩ := r2
  simp only [h1, h2, ML.result.Ok.injEq] at hp
  rw [← hp]
  have e1 := gen_enc N (by omega) _ _ _ _ cm h1 r.1 (by simp; omega)
  have e2 := enc_gen_codes N (by omega) _ _ _ _ cc' r.2.2 h2
  have hx := depth_eq (cc [] [] [] e).1 (by omega)
  have es := enc_stack_check (cc [] [] [] e).1 0 (by omega) (by omega) _ (by rw [hx]; simp)
  change Enc _
  rw [enc_app, enc_app, enc_app, enc_app]
  exact ⟨by enc_tac, es, e1, by enc_tac, e2⟩

end Proofs.CompilerW1

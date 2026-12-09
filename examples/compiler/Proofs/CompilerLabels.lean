import Proofs.CompilerOps
import Proofs.CompilerBound
/-!
# Proofs: compiler — C1: the labels of the compiled program are distinct (milestone 2)
-/
open PDD ml.josc ml.josc.X86 Syntax Spec.Compiler Spec.Compiler.X86 Proofs.CompilerMachine Proofs.CompilerOps
open Closure

namespace Proofs.CompilerLabels

/-! ## Labels -/

/-- The labels `c` defines satisfy `S`. -/
def B (c : List ml.josc.X86.instr) (S : Int → Prop) : Prop := ∀ (i : Nat) (l : ML.int), c[i]? = some (.Label l) → S l.toInt

/-- `c` defines each label at most once. -/
def D (c : List ml.josc.X86.instr) : Prop := ∀ (i j : Nat) (l : ML.int), c[i]? = some (.Label l) → c[j]? = some (.Label l) → i = j

/-- `c` defines no label. -/
def NL (c : List ml.josc.X86.instr) : Prop := ∀ (i : Nat) (l : ML.int), c[i]? ≠ some (.Label l)

theorem nl_nil : NL [] := by intro i l; simp
theorem nl_cons {x : ml.josc.X86.instr} {c : List ml.josc.X86.instr} (hx : ∀ l, x ≠ .Label l) (h : NL c) : NL (x :: c) := by
  intro i l; cases i with
  | zero => simpa using hx l
  | succ i => simpa using h i l

theorem NL.b {c : List ml.josc.X86.instr} (h : NL c) (S : Int → Prop) : B c S := fun i l hi' => absurd hi' (h i l)
theorem NL.d {c : List ml.josc.X86.instr} (h : NL c) : D c := fun i _ l hi' => absurd hi' (h i l)

theorem single_b (l : ML.int) : B [.Label l] (fun x => x = l.toInt) := by
  intro i l' h; cases i with
  | zero => simp at h; subst h; rfl
  | succ i => simp at h
theorem single_d (l : ML.int) : D [.Label l] := by
  intro i j l' hi hj; cases i <;> cases j <;> simp_all

theorem B.mono {c : List ml.josc.X86.instr} {S S' : Int → Prop} (h : B c S) (h1 : ∀ x, S x → S' x) : B c S' :=
  fun i l hl => h1 _ (h i l hl)

theorem b_append {c1 c2 : List ml.josc.X86.instr} {S : Int → Prop} (h1 : B c1 S) (h2 : B c2 S) : B (c1 ++ c2) S := by
  intro i l h
  by_cases hi' : i < c1.length
  · rw [List.getElem?_append_left hi'] at h; exact h1 i l h
  · rw [List.getElem?_append_right (by omega)] at h; exact h2 _ l h

theorem lt_of_get {c : List ml.josc.X86.instr} {i : Nat} {x : ml.josc.X86.instr} (h : c[i]? = some x) : i < c.length := by
  by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h

/-- Two pieces with disjoint label ranges, each defining its labels once, define them once together. -/
theorem d_append {c1 c2 : List ml.josc.X86.instr} {S1 S2 : Int → Prop} (d1 : D c1) (d2 : D c2) (b1 : B c1 S1)
    (b2 : B c2 S2) (hsep : ∀ x, S1 x → S2 x → False) : D (c1 ++ c2) := by
  intro i j l hi hj
  by_cases ii : i < c1.length <;> by_cases jj : j < c1.length
  · rw [List.getElem?_append_left ii] at hi; rw [List.getElem?_append_left jj] at hj; exact d1 i j l hi hj
  · rw [List.getElem?_append_left ii] at hi; rw [List.getElem?_append_right (by omega)] at hj
    exact (hsep _ (b1 i l hi) (b2 _ l hj)).elim
  · rw [List.getElem?_append_right (by omega)] at hi; rw [List.getElem?_append_left jj] at hj
    exact (hsep _ (b1 j l hj) (b2 _ l hi)).elim
  · rw [List.getElem?_append_right (by omega)] at hi; rw [List.getElem?_append_right (by omega)] at hj
    have := d2 _ _ l hi hj; omega

/-- What code generation gives for labels: fresh ones from `next` on, each defined once. -/
def LabOK (next n' : ML.int) (c : List ml.josc.X86.instr) (k : Nat) : Prop :=
  next.toInt ≤ n'.toInt ∧ n'.toInt ≤ next.toInt + 2 * k ∧ B c (fun x => next.toInt ≤ x ∧ x < n'.toInt) ∧ D c

theorem add_toInt (a : ML.int) (k : Nat) (h : a.toInt + k < 2 ^ 62) (h0 : 0 ≤ a.toInt) :
    (a + (OfNat.ofNat k : ML.int)).toInt = a.toInt + k := by
  have hk := ML.int.toInt_lt a
  rw [Proofs.CompilerCount.toInt_add _ _ (by rw [Proofs.CompilerCount.toInt_lit k (by omega)]; omega),
    Proofs.CompilerCount.toInt_lit k (by omega)]

theorem nl_operate (op : binop) (nx : ML.int) (h : op ∈ [binop.Add, .Sub, .Mul, .Div, .Mod, .Xor]) :
    NL (Codegen.operate op nx).1 := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Codegen.operate] <;>
    (try simp only [List.cons_append, List.nil_append]) <;>
    repeat (first | apply nl_nil | apply nl_cons (by intro l; simp))
  all_goals (split <;> simp only [List.cons_append, List.nil_append] <;>
    repeat (first | apply nl_nil | apply nl_cons (by intro l; simp)))


theorem nl_nat (n : ML.int) : NL (Codegen.nat_const n) := by
  unfold Codegen.nat_const; split <;> repeat (first | apply nl_nil | apply nl_cons (by intro l; simp))

theorem nl_app {p c : List ml.josc.X86.instr} {S : Int → Prop} (hp : NL p) (d : D c) (b : B c S) :
    D (p ++ c) ∧ B (p ++ c) S :=
  ⟨d_append hp.d d (hp.b (fun _ => False)) b (fun _ h _ => h), b_append (hp.b S) b⟩

theorem app_nl {p c : List ml.josc.X86.instr} {S : Int → Prop} (d : D c) (b : B c S) (hp : NL p) :
    D (c ++ p) ∧ B (c ++ p) S :=
  ⟨d_append d hp.d b (hp.b (fun _ => False)) (fun _ _ h => h), b_append b (hp.b S)⟩

theorem nls {l : List ml.josc.X86.instr} (h : ∀ x ∈ l, ∀ k, x ≠ .Label k) : NL l := by
  induction l with
  | nil => exact nl_nil
  | cons x l ih => exact nl_cons (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem one_add (a : ML.int) (h : 0 ≤ a.toInt) (h' : a.toInt + 2 < 2 ^ 62) : (a + 1).toInt = a.toInt + 1 :=
  add_toInt a 1 (by omega) h
theorem two_add (a : ML.int) (h : 0 ≤ a.toInt) (h' : a.toInt + 2 < 2 ^ 62) : (a + 2).toInt = a.toInt + 2 :=
  add_toInt a 2 (by omega) h

theorem cmp_labels (op : binop) (n : ML.int) (h0 : 0 ≤ n.toInt) (h1 : n.toInt + 2 < 2 ^ 62) :
    D (cmpCode op n) ∧ B (cmpCode op n) (fun x => x = n.toInt ∨ x = n.toInt + 1) := by
  have e : cmpCode op n = [.Cmp (.Reg .RAX) (.Reg .RCX), .Jcc (Codegen.cond_of op) n, .Mov (.Reg .RAX) (.Imm 1),
      .Jmp (n + 1)] ++ ([.Label n] ++ ([.Mov (.Reg .RAX) (.Imm 3)] ++ [.Label (n + 1)])) := rfl
  rw [e]
  have hn1 := one_add n h0 h1
  have r := app_nl (single_d (n + 1)) (single_b (n + 1)) (p := []) nl_nil
  have r2 := nl_app (p := [.Mov (.Reg .RAX) (.Imm 3)]) (nls (by simp)) (single_d (n + 1)) (single_b (n + 1))
  have d3 := d_append (single_d n) r2.1 (single_b n) r2.2 (fun x h h' => by rw [hn1] at h'; omega)
  have b3 := b_append ((single_b n).mono (fun x h => Or.inl h)) (r2.2.mono (fun x h => Or.inr (by rw [hn1] at h; exact h)))
  exact nl_app (nls (by simp)) d3 b3


/-- The size of a core expression (a closure and a letrec's definitions count nothing: they define
no labels). -/
def csize : cexpr → Nat
  | .CBinop _ a b => 1 + csize a + csize b
  | .CLet _ a b => 1 + csize a + csize b
  | .CApp a b => 1 + csize a + csize b
  | .CNot a => 1 + csize a
  | .CIf c a b => 1 + csize c + csize a + csize b
  | .CLetrec _ b => 1 + csize b
  | _ => 1

theorem cpos (c : cexpr) : 1 ≤ csize c := by cases c <;> simp [csize] <;> omega

theorem nl_load {names : List (Option String)} {v : cexpr} {c : List ml.josc.X86.instr}
    (h : Codegen.load names v = .Ok c) : NL c := by
  unfold Codegen.load at h
  split at h
  · split at h <;> cases h; exact nls (by simp)
  · split at h <;> cases h; exact nls (by simp)
  · cases h

theorem nl_append {a b : List ml.josc.X86.instr} (ha : NL a) (hb : NL b) : NL (a ++ b) := by
  intro i l h
  by_cases hi : i < a.length
  · rw [List.getElem?_append_left hi] at h; exact ha i l h
  · rw [List.getElem?_append_right (by omega)] at h; exact hb _ l h

theorem nl_store_caps {names : List (Option String)} {addr : List ml.josc.X86.instr} (ha : NL addr) :
    ∀ (caps : List cexpr) (j : ML.int) (c : List ml.josc.X86.instr),
      Codegen.store_caps names addr j caps = .Ok c → NL c
  | [], _, c, h => by simp [Codegen.store_caps] at h; subst h; exact nl_nil
  | v :: rest, j, c, h => by
    unfold Codegen.store_caps at h
    cases h1 : Codegen.load names v <;> cases h2 : Codegen.store_caps names addr (j + 1) rest <;>
      simp only [h1, h2] at h <;> try (cases h; done)
    cases h
    exact nl_append (nl_load h1) (nl_append ha (nl_append (nls (by simp)) (nl_store_caps ha rest _ _ h2)))

theorem nl_alloc : ∀ defs : List (String × ML.int × List cexpr), NL (Codegen.alloc defs)
  | [] => by simp [Codegen.alloc]; exact nl_nil
  | (f, k, caps) :: rest => by
    simp only [Codegen.alloc]
    exact nl_append (nls (by simp [Codegen.heap_check])) (nl_append (nls (by simp [Codegen.block_head]))
      (nl_append (nls (by simp)) (nl_alloc rest)))

theorem nl_fill (names : List (Option String)) :
    ∀ (defs : List (String × ML.int × List cexpr)) (c : List ml.josc.X86.instr),
      Codegen.fill names defs = .Ok c → NL c
  | [], c, h => by simp [Codegen.fill] at h; subst h; exact nl_nil
  | (f, k, caps) :: rest, c, h => by
    unfold Codegen.fill at h
    split_ifs at h
    cases hs : Codegen.slot f names with
    | none => simp [hs] at h
    | some i =>
    simp only [hs] at h
    cases h1 : Codegen.store_caps names [.Mov (.Reg .RCX) (.Mem .RSP (8 * i))] 0 caps <;>
      cases h2 : Codegen.fill names rest <;> simp only [h1, h2] at h <;> try (cases h; done)
    cases h
    exact nl_append (nl_store_caps (nls (by simp)) caps 0 _ h1) (nl_fill names rest _ h2)

/-- Code generation defines fresh labels, from `next` on, each once. -/
theorem gen_labels : ∀ (e : cexpr) (names : List (Option String)) (next n' : ML.int) (c : List ml.josc.X86.instr),
    Codegen.gen names next e = .Ok (c, n') → 0 ≤ next.toInt → next.toInt + 2 * csize e < 2 ^ 62 →
    LabOK next n' c (csize e)
  | .CNat n, names, next, n', c, hg, _, _ => by
    simp only [Codegen.gen, ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
    exact ⟨le_refl _, by simp [csize], (nl_nat n).b _, (nl_nat n).d⟩
  | .CBool b, names, next, n', c, hg, _, _ => by
    simp only [Codegen.gen, ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
    exact ⟨le_refl _, by simp [csize], (nls (by simp)).b _, (nls (by simp)).d⟩
  | .CUnit, names, next, n', c, hg, _, _ => by
    simp only [Codegen.gen, ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
    exact ⟨le_refl _, by simp [csize], (nls (by simp)).b _, (nls (by simp)).d⟩
  | .CVar x, names, next, n', c, hg, _, _ => by
    simp only [Codegen.gen] at hg
    cases hl : Codegen.load names (.CVar x) with
    | Error _ => simp [hl] at hg
    | Ok c' =>
      simp only [hl, ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
      exact ⟨le_refl _, by simp [csize], (nl_load hl).b _, (nl_load hl).d⟩
  | .CEnv i, names, next, n', c, hg, _, _ => by
    simp only [Codegen.gen] at hg
    cases hl : Codegen.load names (.CEnv i) with
    | Error _ => simp [hl] at hg
    | Ok c' =>
      simp only [hl, ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
      exact ⟨le_refl _, by simp [csize], (nl_load hl).b _, (nl_load hl).d⟩
  | .CClo k caps, names, next, n', c, hg, _, _ => by
    simp only [Codegen.gen] at hg
    cases hs : Codegen.store_caps names [.Mov (.Reg .RCX) (.Reg .RSI)] 0 caps with
    | Error _ => simp [hs] at hg
    | Ok cs =>
      simp only [hs, ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
      have hn : NL (Codegen.heap_check (2 + ML.List.length caps) ++ (Codegen.block_head k (ML.List.length caps) ++
          (cs ++ [.Mov (.Reg .RAX) (.Reg .RSI), .Add (.Reg .RSI) (.Imm (8 * (2 + ML.List.length caps)))]))) :=
        nl_append (nls (by simp [Codegen.heap_check])) (nl_append (nls (by simp [Codegen.block_head]))
          (nl_append (nl_store_caps (nls (by simp)) caps 0 cs hs) (nls (by simp))))
      exact ⟨le_refl _, by simp [csize], hn.b _, hn.d⟩
  | .CNot a, names, next, n', c, hg, h0, hb => by
    simp only [Codegen.gen] at hg
    cases ha : Codegen.gen names next a with
    | Error _ => simp [ha] at hg
    | Ok r1 =>
    obtain ⟨ca, n1⟩ := r1
    simp only [ha, ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
    simp only [csize] at hb
    obtain ⟨l1, l2, b1, d1⟩ := gen_labels a names next n1 ca ha h0 (by omega)
    have r := app_nl d1 b1 (p := [.Xor (.Reg .RAX) (.Imm 2)]) (nls (by simp))
    exact ⟨l1, by simp only [csize]; omega, r.2, r.1⟩
  | .CLet x a b, names, next, n', c, hg, h0, hb => by
    simp only [Codegen.gen] at hg
    cases ha : Codegen.gen names next a with
    | Error _ => simp [ha] at hg
    | Ok r1 =>
    obtain ⟨ca, n1⟩ := r1
    cases hb' : Codegen.gen (some x :: names) n1 b with
    | Error _ => simp [ha, hb'] at hg
    | Ok r2 =>
    obtain ⟨cb, n2⟩ := r2
    simp only [ha, hb', ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
    simp only [csize] at hb ⊢
    have := cpos a; have := cpos b
    obtain ⟨l1, l2, b1, d1⟩ := gen_labels a names next n1 ca ha h0 (by omega)
    obtain ⟨l3, l4, b2, d2⟩ := gen_labels b (some x :: names) n1 n2 cb hb' (by omega) (by omega)
    have r := app_nl d2 b2 (p := [.Add (.Reg .RSP) (.Imm 8)]) (nls (by simp))
    have r2 := nl_app (p := [.Push .RAX]) (nls (by simp)) r.1 r.2
    refine ⟨by omega, by omega, b_append (b1.mono fun _ h => by omega) (r2.2.mono fun _ h => by omega),
      d_append d1 r2.1 b1 r2.2 fun _ h h' => by omega⟩
  | .CApp a b, names, next, n', c, hg, h0, hb => by
    simp only [Codegen.gen] at hg
    cases ha : Codegen.gen names next a with
    | Error _ => simp [ha] at hg
    | Ok r1 =>
    obtain ⟨ca, n1⟩ := r1
    cases hb' : Codegen.gen (none :: names) n1 b with
    | Error _ => simp [ha, hb'] at hg
    | Ok r2 =>
    obtain ⟨cb, n2⟩ := r2
    simp only [ha, hb', ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
    simp only [csize] at hb ⊢
    have := cpos a; have := cpos b
    obtain ⟨l1, l2, b1, d1⟩ := gen_labels a names next n1 ca ha h0 (by omega)
    obtain ⟨l3, l4, b2, d2⟩ := gen_labels b (none :: names) n1 n2 cb hb' (by omega) (by omega)
    have r := app_nl d2 b2 (p := [.Pop .R9, .CallMem .R9 8]) (nls (by simp))
    have r2 := nl_app (p := [.Push .RAX]) (nls (by simp)) r.1 r.2
    refine ⟨by omega, by omega, b_append (b1.mono fun _ h => by omega) (r2.2.mono fun _ h => by omega),
      d_append d1 r2.1 b1 r2.2 fun _ h h' => by omega⟩
  | .CLetrec defs b, names, next, n', c, hg, h0, hb => by
    simp only [Codegen.gen] at hg
    cases hf : Codegen.fill (Codegen.bind_names defs names) defs with
    | Error _ => simp [hf] at hg
    | Ok cf =>
    cases hb' : Codegen.gen (Codegen.bind_names defs names) next b with
    | Error _ => simp [hf, hb'] at hg
    | Ok r2 =>
    obtain ⟨cb, n1⟩ := r2
    simp only [hf, hb', ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
    simp only [csize] at hb ⊢
    obtain ⟨l1, l2, b1, d1⟩ := gen_labels b _ next n1 cb hb' h0 (by omega)
    have r := app_nl d1 b1 (p := [.Add (.Reg .RSP) (.Imm (8 * ML.List.length defs))]) (nls (by simp))
    have r2 := nl_app (nl_append (nl_alloc defs) (nl_fill _ defs cf hf)) r.1 r.2
    simp only [List.append_assoc] at r2 ⊢
    exact ⟨l1, by omega, r2.2, r2.1⟩
  | .CIf cnd a b, names, next, n', c, hg, h0, hb => by
    simp only [Codegen.gen] at hg
    cases hc : Codegen.gen names (next + 2) cnd with
    | Error _ => simp [hc] at hg
    | Ok r0 =>
    obtain ⟨cc, n1⟩ := r0
    cases ha : Codegen.gen names n1 a with
    | Error _ => simp [hc, ha] at hg
    | Ok r1 =>
    obtain ⟨ca, n2⟩ := r1
    cases hb' : Codegen.gen names n2 b with
    | Error _ => simp [hc, ha, hb'] at hg
    | Ok r2 =>
    obtain ⟨cb, n3⟩ := r2
    simp only [hc, ha, hb', ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
    simp only [csize] at hb ⊢
    have := cpos a; have := cpos b; have := cpos cnd
    have h2 := two_add next h0 (by omega); have h1 := one_add next h0 (by omega)
    obtain ⟨l1, l2, b0, d0⟩ := gen_labels cnd names (next + 2) n1 cc hc (by omega) (by omega)
    obtain ⟨l3, l4, b1, d1⟩ := gen_labels a names n1 n2 ca ha (by omega) (by omega)
    obtain ⟨l5, l6, b2, d2⟩ := gen_labels b names n2 n3 cb hb' (by omega) (by omega)
    have dB := d_append d2 (single_d (next + 1)) b2 (single_b (next + 1)) (fun _ h h' => by omega)
    have bB := b_append (b2.mono (fun x h => show n2.toInt ≤ x ∧ x < n3.toInt ∨ x = next.toInt + 1 from Or.inl h))
      ((single_b (next + 1)).mono (fun x h => Or.inr (by omega)))
    have dE := d_append (single_d next) dB (single_b next) bB (fun _ h h' => by omega)
    have bE := b_append ((single_b next).mono (fun x h => show (n2.toInt ≤ x ∧ x < n3.toInt ∨
      x = next.toInt + 1) ∨ x = next.toInt from Or.inr h)) (bB.mono fun x h => Or.inl h)
    have rJ := nl_app (p := [.Jmp (next + 1)]) (nls (by simp)) dE bE
    have dA := d_append d1 rJ.1 b1 rJ.2 (fun _ h h' => by omega)
    have bA := b_append (b1.mono (fun x h => show n1.toInt ≤ x ∧ x < n3.toInt ∨ x = next.toInt ∨
      x = next.toInt + 1 from Or.inl (by omega))) (rJ.2.mono fun x h => by omega)
    have rC := nl_app (p := [.Cmp (.Reg .RAX) (.Imm 3), .Jcc .NE next]) (nls (by simp)) dA bA
    have dAll := d_append d0 rC.1 b0 rC.2 (fun _ h h' => by omega)
    have bAll := b_append (b0.mono fun x h => show next.toInt ≤ x ∧ x < n3.toInt by omega)
      (rC.2.mono fun x h => by omega)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at dAll bAll ⊢
    exact ⟨by omega, by omega, bAll, dAll⟩
  | .CBinop op a b, names, next, n', c, hg, h0, hb => by
    simp only [csize] at hb
    have := cpos a; have := cpos b
    by_cases hlog : op = .And ∨ op = .Or
    · have hg' : Codegen.gen names next (.CBinop op a b) = (match Codegen.gen names (next + 1) a with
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
      cases hb' : Codegen.gen names n1 b with
      | Error _ => simp [ha, hb'] at hg
      | Ok r2 =>
      obtain ⟨cb, n2⟩ := r2
      simp only [ha, hb', ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
      have h1 := one_add next h0 (by omega)
      obtain ⟨l1, l2, b1, d1⟩ := gen_labels a names (next + 1) n1 ca ha (by omega) (by omega)
      obtain ⟨l3, l4, b2, d2⟩ := gen_labels b names n1 n2 cb hb' (by omega) (by omega)
      have dB := d_append d2 (single_d next) b2 (single_b next) (fun _ h h' => by omega)
      have bB := b_append (b2.mono (fun x h => show n1.toInt ≤ x ∧ x < n2.toInt ∨ x = next.toInt from Or.inl h))
        ((single_b next).mono (fun x h => Or.inr h))
      have rC := nl_app (p := [.Cmp (.Reg .RAX) (.Imm (if op = .And then 1 else 3)), .Jcc .E next])
        (nls (by simp)) dB bB
      have dAll := d_append d1 rC.1 b1 rC.2 (fun _ h h' => by omega)
      have bAll := b_append (b1.mono fun x h => show next.toInt ≤ x ∧ x < n2.toInt by omega)
        (rC.2.mono fun x h => by omega)
      simp only [csize]
      exact ⟨by omega, by omega, bAll, dAll⟩
    · have hne : op ≠ .And ∧ op ≠ .Or := by tauto
      have hg' : Codegen.gen names next (.CBinop op a b) = (match Codegen.gen names next a with
          | .Error m => .Error m
          | .Ok (ca, n1) => match Codegen.gen (none :: names) n1 b with
            | .Error m => .Error m
            | .Ok (cb, n2) => .Ok (ca ++ ([.Push .RAX] ++ (cb ++ ([.Mov (.Reg .RCX) (.Reg .RAX), .Pop .RAX] ++
                (Codegen.operate op n2).1))), (Codegen.operate op n2).2)) := by
        cases op <;> first | rfl | (exfalso; simp_all)
      rw [hg'] at hg
      cases ha : Codegen.gen names next a with
      | Error _ => simp [ha] at hg
      | Ok r1 =>
      obtain ⟨ca, n1⟩ := r1
      cases hb' : Codegen.gen (none :: names) n1 b with
      | Error _ => simp [ha, hb'] at hg
      | Ok r2 =>
      obtain ⟨cb, n2⟩ := r2
      simp only [ha, hb', ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
      obtain ⟨l1, l2, b1, d1⟩ := gen_labels a names next n1 ca ha h0 (by omega)
      obtain ⟨l3, l4, b2, d2⟩ := gen_labels b (none :: names) n1 n2 cb hb' (by omega) (by omega)
      obtain ⟨S, hS, hle, hle2, dO, bO, hlt⟩ : ∃ S : Int → Prop, (∀ x, S x → n2.toInt ≤ x ∧ x < n2.toInt + 2) ∧
          n2.toInt ≤ (Codegen.operate op n2).2.toInt ∧ (Codegen.operate op n2).2.toInt ≤ n2.toInt + 2 ∧
          D (Codegen.operate op n2).1 ∧ B (Codegen.operate op n2).1 S ∧
          (∀ x, S x → x < (Codegen.operate op n2).2.toInt) := by
        by_cases hc : op ∈ [binop.Lt, .Le, .Gt, .Ge, .Eq, .Ne]
        · have h2 := two_add n2 (by omega) (by omega)
          have hr := cmp_labels op n2 (by omega) (by omega)
          have e2 : (Codegen.operate op n2).2 = n2 + 2 := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          refine ⟨fun x => x = n2.toInt ∨ x = n2.toInt + 1, fun x h => by omega, by rw [e2]; omega, by rw [e2]; omega, ?_, ?_, fun x h => by rw [e2]; omega⟩
          · rw [operate_cmp hc]; exact hr.1
          · rw [operate_cmp hc]; exact hr.2
        · have hs : op ∈ [binop.Add, .Sub, .Mul, .Div, .Mod, .Xor] := by
            cases op <;> simp_all
          have e2 : (Codegen.operate op n2).2 = n2 := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
            rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          exact ⟨fun _ => False, fun _ h => h.elim, by rw [e2], by rw [e2]; omega, (nl_operate op n2 hs).d,
            (nl_operate op n2 hs).b _, fun _ h => h.elim⟩
      have r1 := nl_app (p := [.Mov (.Reg .RCX) (.Reg .RAX), .Pop .RAX]) (nls (by simp)) dO bO
      have d2' := d_append d2 r1.1 b2 r1.2 (fun x h h' => by have := hS x h'; omega)
      have b2' := b_append (b2.mono fun x h => show n1.toInt ≤ x ∧ x < (Codegen.operate op n2).2.toInt by omega)
        (r1.2.mono fun x h => by have := hS x h; have := hlt x h; omega)
      have r3 := nl_app (p := [.Push .RAX]) (nls (by simp)) d2' b2'
      have dAll := d_append d1 r3.1 b1 r3.2 (fun x h h' => by omega)
      have bAll := b_append (b1.mono fun x h => show next.toInt ≤ x ∧ x < (Codegen.operate op n2).2.toInt by omega)
        (r3.2.mono fun x h => by omega)
      simp only [csize]
      exact ⟨by omega, by omega, bAll, dAll⟩

/-! ## The core program is no larger than the program -/

/-- The sizes of codes' bodies, added. -/
def csum (codes : List code) : Nat := (codes.map fun c => csize c.2).sum

theorem csum_append (a b : List code) : csum (a ++ b) = csum a + csum b := by simp [csum]

mutual
theorem cc_size (locals captured : List String) (codes : List code) (e : expr) :
    ∃ new, (cc locals captured codes e).2 = codes ++ new ∧
      csize (cc locals captured codes e).1 + csum new ≤ constructs e := by
  match e with
  | .Nat _ | .Bool _ | .Unit => exact ⟨[], by simp [cc], by simp [cc, csize, csum, constructs]⟩
  | .Var x =>
    refine ⟨[], by simp [cc], ?_⟩
    simp only [cc, csum, List.map_nil, List.sum_nil, constructs]
    unfold Closure.var_ref; split_ifs
    · simp [csize]
    · split <;> simp [csize]
  | .Binop _ a b | .App a b | .Let _ _ a b =>
    obtain ⟨na, ha, sa⟩ := cc_size locals captured codes a
    first
    | (obtain ⟨nb, hb, sb⟩ := cc_size locals captured (cc locals captured codes a).2 b
       refine ⟨na ++ nb, by simp only [cc]; rw [hb, ha, List.append_assoc], ?_⟩
       simp only [cc, csize, constructs, csum_append]; omega)
    | (rename_i x _
       obtain ⟨nb, hb, sb⟩ := cc_size (x :: locals) captured (cc locals captured codes a).2 b
       refine ⟨na ++ nb, by simp only [cc]; rw [hb, ha, List.append_assoc], ?_⟩
       simp only [cc, csize, constructs, csum_append]; omega)
  | .Not a =>
    obtain ⟨na, ha, sa⟩ := cc_size locals captured codes a
    exact ⟨na, by simp only [cc]; exact ha, by simp only [cc, csize, constructs]; omega⟩
  | .If c a b =>
    obtain ⟨nc, hc, sc⟩ := cc_size locals captured codes c
    obtain ⟨na, ha, sa⟩ := cc_size locals captured (cc locals captured codes c).2 a
    obtain ⟨nb, hb, sb⟩ := cc_size locals captured (cc locals captured (cc locals captured codes c).2 a).2 b
    refine ⟨nc ++ na ++ nb, by simp only [cc]; rw [hb, ha, hc]; simp, ?_⟩
    simp only [cc, csize, constructs, csum_append]; omega
  | .Fun x _ b =>
    obtain ⟨nb, hb, sb⟩ := cc_size [x] (Closure.remove x (Closure.fv b)) codes b
    refine ⟨nb ++ [(x, (cc [x] (Closure.remove x (Closure.fv b)) codes b).1)], by simp only [cc]; rw [hb]; simp, ?_⟩
    simp only [cc, csize, constructs, csum_append]
    simp only [csum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at sb ⊢; omega
  | .Letrec defs b =>
    obtain ⟨nd, hd, sd⟩ := cc_defs_size (Closure.def_names defs ++ locals) captured codes defs
    obtain ⟨nb, hb, sb⟩ := cc_size (Closure.def_names defs ++ locals) captured
      (cc_defs (Closure.def_names defs ++ locals) captured codes defs).2 b
    refine ⟨nd ++ nb, by simp only [cc]; rw [hb, hd, List.append_assoc], ?_⟩
    simp only [cc, csize, constructs, csum_append]; omega
theorem cc_defs_size (locals captured : List String) (codes : List code) (defs : List (String × ty × expr)) :
    ∃ new, (cc_defs locals captured codes defs).2 = codes ++ new ∧ csum new ≤ constructsDefs defs := by
  match defs with
  | [] => exact ⟨[], by simp [cc_defs], by simp [csum, constructsDefs]⟩
  | (f, u, d) :: rest =>
    cases d with
    | Fun x a b =>
      obtain ⟨nb, hb, sb⟩ := cc_size [x] (Closure.remove x (Closure.fv b)) codes b
      obtain ⟨nr, hr, sr⟩ := cc_defs_size locals captured
        ((cc [x] (Closure.remove x (Closure.fv b)) codes b).2 ++ [(x, (cc [x] (Closure.remove x (Closure.fv b)) codes b).1)]) rest
      refine ⟨nb ++ [(x, (cc [x] (Closure.remove x (Closure.fv b)) codes b).1)] ++ nr, ?_, ?_⟩
      · simp only [cc_defs]; rw [hr, hb]; simp
      · simp only [constructsDefs, constructs, csum_append]
        simp only [csum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at sb sr ⊢; omega
    | _ =>
      obtain ⟨nr, hr, sr⟩ := cc_defs_size locals captured codes rest
      refine ⟨nr, by simp only [cc_defs]; exact hr, ?_⟩
      have := Proofs.CompilerCount.pos
      simp only [constructsDefs]; omega
end

/-! ## The codes and the whole program -/

theorem nl_stack_check (k : ML.int) : NL (Codegen.stack_check k) := nls (by simp [Codegen.stack_check])

theorem first_label_add (k : ML.int) (h0 : 0 ≤ k.toInt) (h : k.toInt < 2 ^ 61) :
    (Codegen.first_label + k).toInt = 3 + k.toInt := by
  rw [Proofs.CompilerCount.add_fits _ _ 3 k.toInt (by decide) rfl (by omega)]

theorem gen_codes_labels : ∀ (codes : List code) (k next n' : ML.int) (out : List ml.josc.X86.instr),
    Codegen.gen_codes k next codes = .Ok (out, n') → 0 ≤ k.toInt → k.toInt + codes.length < 2 ^ 61 →
    3 + k.toInt + codes.length ≤ next.toInt → next.toInt + 2 * csum codes < 2 ^ 62 →
    next.toInt ≤ n'.toInt ∧ n'.toInt ≤ next.toInt + 2 * csum codes ∧
    B out (fun x => (3 + k.toInt ≤ x ∧ x < 3 + k.toInt + codes.length) ∨ (next.toInt ≤ x ∧ x < n'.toInt)) ∧ D out
  | [], k, next, n', out, h, _, _, _, _ => by
    simp only [Codegen.gen_codes, ML.result.Ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨le_refl _, by simp [csum], nl_nil.b _, nl_nil.d⟩
  | (arg, body) :: rest, k, next, n', out, h, hk0, hk, h0, hb => by
    simp only [Codegen.gen_codes] at h
    cases h1 : Codegen.gen [some arg, none] next body with
    | Error _ => simp [h1] at h
    | Ok r1 =>
    obtain ⟨cb, n1⟩ := r1
    cases h2 : Codegen.gen_codes (k + 1) n1 rest with
    | Error _ => simp [h1, h2] at h
    | Ok r2 =>
    obtain ⟨cr, n2⟩ := r2
    simp only [h1, h2, ML.result.Ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    simp only [csum, List.map_cons, List.sum_cons, List.length_cons] at hb hk h0 ⊢
    have hcs : csum rest = (rest.map fun c => csize c.2).sum := rfl
    rw [← hcs] at hb ⊢
    have := cpos body
    obtain ⟨l1, l2, b1, d1⟩ := gen_labels body _ next n1 cb h1 (by omega) (by omega)
    have hk1 : (k + 1).toInt = k.toInt + 1 := ML.int.toInt_add_one _ (by omega)
    obtain ⟨l3, l4, b2, d2⟩ := gen_codes_labels rest (k + 1) n1 n2 cr h2 (by omega) (by omega) (by omega) (by omega)
    rw [hk1] at b2
    have hfl := first_label_add k hk0 (by omega)
    -- cb ++ [Add, Ret] ++ cr
    have r1 := nl_app (p := [.Add (.Reg .RSP) (.Imm 16), .Ret]) (nls (by simp)) d2 b2
    have dC := d_append d1 r1.1 b1 r1.2 (fun x h h' => by omega)
    have bC := b_append (b1.mono fun x h => show (4 + k.toInt ≤ x ∧ x < 3 + k.toInt + (rest.length + 1)) ∨
      (next.toInt ≤ x ∧ x < n2.toInt) by omega) (r1.2.mono fun x h => by omega)
    have r2 := nl_app (nl_append (nl_stack_check (2 + Codegen.depth body)) (nls (l := [.Push .R9, .Push .RAX]) (by simp))) dC bC
    have dAll := d_append (single_d (Codegen.first_label + k)) r2.1 (single_b (Codegen.first_label + k)) r2.2 (fun x h h' => by beta_reduce at h h'; omega)
    have bAll := b_append ((single_b (Codegen.first_label + k)).mono fun x h => show
      (3 + k.toInt ≤ x ∧ x < 3 + k.toInt + (rest.length + 1)) ∨ (next.toInt ≤ x ∧ x < n2.toInt) by
        omega) (r2.2.mono fun x h => by omega)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at dAll bAll ⊢
    exact ⟨by omega, by omega, bAll, dAll⟩

theorem labelPos_of {code : List ml.josc.X86.instr} {k : Nat} {l : ML.int} (hk : code[k]? = some (.Label l))
    (hfirst : ∀ j < k, code[j]? ≠ some (.Label l)) : labelPos code l = some k := by
  unfold labelPos
  rw [List.findIdx?_eq_some_iff_getElem]
  have hlt := lt_of_get hk
  refine ⟨hlt, ?_, fun j hj => ?_⟩
  · rw [List.getElem?_eq_getElem hlt] at hk; simp at hk; simp [hk]
  · have := hfirst j hj
    rw [List.getElem?_eq_getElem (by omega)] at this
    simpa using this

/-- In code defining each label once, a label is found where it is defined. -/
theorem labelPos_D {code : List ml.josc.X86.instr} (hD : D code) {k : Nat} {l : ML.int}
    (hk : code[k]? = some (.Label l)) : labelPos code l = some k :=
  labelPos_of hk (fun j hj h => by have := hD j k l h hk; omega)

/-- The whole program, from the code of the main expression and of the codes. -/
def prog (d : ML.int) (cm cc : List ml.josc.X86.instr) : List ml.josc.X86.instr :=
  [.Mov (.Reg .R8) (.Reg .RDX)] ++ (Codegen.stack_check d ++ (cm ++ ([.Ret, .Label 0, .Fail 1, .Label 1, .Fail 2,
    .Label 2, .Fail 4] ++ cc)))

theorem program_eq {e : expr} {code : List ml.josc.X86.instr} (h : Codegen.program e = .Ok code) :
    ∃ cm n1 cc n2, Codegen.gen [] (Codegen.first_label + ML.List.length (Closure.convert e).1) (Closure.convert e).2
      = .Ok (cm, n1) ∧ Codegen.gen_codes 0 n1 (Closure.convert e).1 = .Ok (cc, n2) ∧
      code = prog (Codegen.depth (Closure.convert e).2) cm cc := by
  unfold Codegen.program at h
  cases h1 : Codegen.gen [] (Codegen.first_label + ML.List.length (Closure.convert e).1) (Closure.convert e).2 with
  | Error _ => simp [h1] at h
  | Ok r1 =>
  obtain ⟨cm, n1⟩ := r1
  cases h2 : Codegen.gen_codes 0 n1 (Closure.convert e).1 with
  | Error _ => simp [h1, h2] at h
  | Ok r2 =>
  obtain ⟨cc, n2⟩ := r2
  simp only [h1, h2, ML.result.Ok.injEq] at h
  exact ⟨cm, n1, cc, n2, rfl, h2, h.symm⟩

/-- Every label of the compiled program is defined once. -/
theorem prog_D {e : expr} (hs : constructs e < 2 ^ 27) {cm ck : List ml.josc.X86.instr} {n1 n2 : ML.int}
    (h1 : Codegen.gen [] (Codegen.first_label + ML.List.length (Closure.convert e).1) (Closure.convert e).2
      = .Ok (cm, n1))
    (h2 : Codegen.gen_codes 0 n1 (Closure.convert e).1 = .Ok (ck, n2)) (d : ML.int) :
    D (prog d cm ck) := by
  obtain ⟨new, hnew, hsz⟩ := cc_size [] [] [] e
  have hconv : Closure.convert e = ((cc [] [] [] e).2, (cc [] [] [] e).1) := rfl
  rw [hconv] at h1 h2
  simp only at h1 h2
  rw [hnew, List.nil_append] at h1 h2
  have hlen : new.length ≤ csum new := by
    clear h1 h2 hnew hsz
    induction new with
    | nil => simp [csum]
    | cons c rest ih => simp only [csum, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; have := cpos c.2; omega
  have := cpos (cc [] [] [] e).1
  have hK := Proofs.CompilerScope.length_toInt new (by omega)
  · have hst : (Codegen.first_label + ML.List.length new).toInt = 3 + new.length := by
      rw [first_label_add _ (by omega) (by omega), hK]
    obtain ⟨l1, l2, b1, d1⟩ := gen_labels _ [] _ n1 cm h1 (by omega) (by omega)
    obtain ⟨l3, l4, b2, d2⟩ := gen_codes_labels new 0 n1 n2 ck h2 (by simp) (by simp; omega) (by simp; omega)
      (by omega)
    simp only [Proofs.CompilerW1.lit0, zero_add, add_zero] at b2
    -- the stubs and the codes
    -- the stubs: label 0, 1, 2 once each
    have stub : ∀ (l : ML.int) (k : ML.int), D [.Label l, .Fail k] ∧ B [.Label l, .Fail k] (fun x => x = l.toInt) :=
      fun l k => app_nl (single_d l) (single_b l) (p := [.Fail k]) (nls (by simp))
    have s2 := stub 2 4; have s1 := stub 1 2; have s0 := stub 0 1
    have d12 := d_append s1.1 s2.1 s1.2 s2.2 (fun x h h' => by rw [h] at h'; revert h'; decide)
    have b12 := b_append (s1.2.mono fun x h => show x = 1 ∨ x = 2 from Or.inl (by rw [h]; decide))
      (s2.2.mono fun x h => Or.inr (by rw [h]; decide))
    have d012 := d_append s0.1 d12 s0.2 b12 (fun x h h' => by rw [h] at h'; revert h'; decide)
    have b012 := b_append (s0.2.mono fun x h => show 0 ≤ x ∧ x < 3 by rw [h]; decide)
      (b12.mono fun x h => by omega)
    have rS := nl_app (p := [.Ret]) (nls (by simp)) d012 b012
    have dS : D ([.Ret, .Label 0, .Fail 1, .Label 1, .Fail 2, .Label 2, .Fail 4] : List ml.josc.X86.instr) := rS.1
    have bS : B ([.Ret, .Label 0, .Fail 1, .Label 1, .Fail 2, .Label 2, .Fail 4] : List ml.josc.X86.instr)
        (fun x => 0 ≤ x ∧ x < 3) := rS.2
    have dT := d_append dS d2 bS b2 (fun x h h' => by omega)
    have bT := b_append (bS.mono fun x h => show x < 3 + new.length ∨ n1.toInt ≤ x by omega)
      (b2.mono fun x h => by omega)
    have dM := d_append d1 dT b1 bT (fun x h h' => by rw [hst] at h; omega)
    have bM := b_append (b1.mono fun x h => show True from trivial) (bT.mono fun _ _ => trivial)
    have r := nl_app (nl_append (nls (l := [.Mov (.Reg .R8) (.Reg .RDX)]) (by simp)) (nl_stack_check d)) dM bM
    simp only [prog, List.append_assoc] at r ⊢
    exact r.1

end Proofs.CompilerLabels

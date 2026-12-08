import Proofs.CompilerC1
/-!
# Proofs: compiler — C1 at the top: labels are distinct, the stack check, the return
-/
open PDD ml.josc ml.josc.X86 Syntax Spec.Compiler Spec.Compiler.X86 Proofs.CompilerMachine Proofs.CompilerC1
open Proofs.Compiler (add_fits one_toInt)

namespace Proofs.CompilerTop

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
  rw [Proofs.Compiler.toInt_add _ _ (by rw [Proofs.Compiler.toInt_lit k (by omega)]; omega),
    Proofs.Compiler.toInt_lit k (by omega)]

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

theorem cons_pos : ∀ e, 1 ≤ constructs e := by intro e; cases e <;> simp [constructs] <;> omega

/-- Code generation defines fresh labels, from `next` on, each once. -/
theorem gen_labels : ∀ (e : expr) (names : List (Option String)) (next n' : ML.int) (c : List ml.josc.X86.instr),
    Codegen.gen names next e = .Ok (c, n') → 0 ≤ next.toInt → next.toInt + 2 * constructs e < 2 ^ 62 →
    LabOK next n' c (constructs e) := by
  intro e
  induction e with
  | Nat n =>
    intro names next n' c hg _ _
    simp only [Codegen.gen, ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
    exact ⟨le_refl _, by simp [constructs], (nl_nat n).b _, (nl_nat n).d⟩
  | Bool b =>
    intro names next n' c hg _ _
    simp only [Codegen.gen, ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
    exact ⟨le_refl _, by simp [constructs], (nls (by simp)).b _, (nls (by simp)).d⟩
  | Unit =>
    intro names next n' c hg _ _
    simp only [Codegen.gen, ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
    exact ⟨le_refl _, by simp [constructs], (nls (by simp)).b _, (nls (by simp)).d⟩
  | Var x =>
    intro names next n' c hg _ _
    simp only [Codegen.gen] at hg
    cases hs : Codegen.slot x names with
    | none => simp [hs] at hg
    | some i =>
      simp only [hs, ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
      exact ⟨le_refl _, by simp [constructs], (nls (by simp)).b _, (nls (by simp)).d⟩
  | Not a iha =>
    intro names next n' c hg h0 hb
    simp only [Codegen.gen] at hg
    cases ha : Codegen.gen names next a with
    | Error _ => simp [ha] at hg
    | Ok r1 =>
    obtain ⟨ca, n1⟩ := r1
    simp only [ha, ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
    simp only [constructs] at hb
    obtain ⟨l1, l2, b1, d1⟩ := iha names next n1 ca ha h0 (by omega)
    have r := app_nl d1 b1 (p := [.Xor (.Reg .RAX) (.Imm 2)]) (nls (by simp))
    exact ⟨l1, by simp only [constructs]; omega, r.2, r.1⟩
  | Let x t a b iha ihb =>
    intro names next n' c hg h0 hb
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
    simp only [constructs] at hb ⊢
    have := cons_pos a; have := cons_pos b
    obtain ⟨l1, l2, b1, d1⟩ := iha names next n1 ca ha h0 (by omega)
    obtain ⟨l3, l4, b2, d2⟩ := ihb (some x :: names) n1 n2 cb hb' (by omega) (by omega)
    have r := app_nl d2 b2 (p := [.Add (.Reg .RSP) (.Imm 8)]) (nls (by simp))
    have r2 := nl_app (p := [.Push .RAX]) (nls (by simp)) r.1 r.2
    refine ⟨by omega, by omega, b_append (b1.mono fun _ h => by omega) (r2.2.mono fun _ h => by omega),
      d_append d1 r2.1 b1 r2.2 fun _ h h' => by omega⟩
  | If cnd a b ihc iha ihb =>
    intro names next n' c hg h0 hb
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
    simp only [constructs] at hb ⊢
    have := cons_pos a; have := cons_pos b; have := cons_pos cnd
    have h2 := two_add next h0 (by omega); have h1 := one_add next h0 (by omega)
    obtain ⟨l1, l2, b0, d0⟩ := ihc names (next + 2) n1 cc hc (by omega) (by omega)
    obtain ⟨l3, l4, b1, d1⟩ := iha names n1 n2 ca ha (by omega) (by omega)
    obtain ⟨l5, l6, b2, d2⟩ := ihb names n2 n3 cb hb' (by omega) (by omega)
    -- cb ++ [Label end]
    have dB := d_append d2 (single_d (next + 1)) b2 (single_b (next + 1)) (fun _ h h' => by omega)
    have bB := b_append (b2.mono (fun x h => show n2.toInt ≤ x ∧ x < n3.toInt ∨ x = next.toInt + 1 from Or.inl h))
      ((single_b (next + 1)).mono (fun x h => Or.inr (by omega)))
    -- [Jmp end, Label else] ++ that
    have e1 : ([.Jmp (next + 1), .Label next] : List ml.josc.X86.instr) = [.Jmp (next + 1)] ++ [.Label next] := rfl
    have dE := d_append (single_d next) dB (single_b next) bB (fun _ h h' => by omega)
    have bE := b_append ((single_b next).mono (fun x h => show (n2.toInt ≤ x ∧ x < n3.toInt ∨
      x = next.toInt + 1) ∨ x = next.toInt from Or.inr h)) (bB.mono fun x h => Or.inl h)
    have rJ := nl_app (p := [.Jmp (next + 1)]) (nls (by simp)) dE bE
    -- ca ++ that
    have dA := d_append d1 rJ.1 b1 rJ.2 (fun _ h h' => by omega)
    have bA := b_append (b1.mono (fun x h => show n1.toInt ≤ x ∧ x < n3.toInt ∨ x = next.toInt ∨
      x = next.toInt + 1 from Or.inl (by omega))) (rJ.2.mono fun x h => by omega)
    have rC := nl_app (p := [.Cmp (.Reg .RAX) (.Imm 3), .Jcc .NE next]) (nls (by simp)) dA bA
    have dAll := d_append d0 rC.1 b0 rC.2 (fun _ h h' => by omega)
    have bAll := b_append (b0.mono fun x h => show next.toInt ≤ x ∧ x < n3.toInt by omega)
      (rC.2.mono fun x h => by omega)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at dAll bAll ⊢
    exact ⟨by omega, by omega, bAll, dAll⟩
  | Binop op a b iha ihb =>
    intro names next n' c hg h0 hb
    simp only [constructs] at hb
    have := cons_pos a; have := cons_pos b
    by_cases hlog : op = .And ∨ op = .Or
    · -- and / or
      have hg' : Codegen.gen names next (.Binop op a b) = (match Codegen.gen names (next + 1) a with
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
      obtain ⟨l1, l2, b1, d1⟩ := iha names (next + 1) n1 ca ha (by omega) (by omega)
      obtain ⟨l3, l4, b2, d2⟩ := ihb names n1 n2 cb hb' (by omega) (by omega)
      have dB := d_append d2 (single_d next) b2 (single_b next) (fun _ h h' => by omega)
      have bB := b_append (b2.mono (fun x h => show n1.toInt ≤ x ∧ x < n2.toInt ∨ x = next.toInt from Or.inl h))
        ((single_b next).mono (fun x h => Or.inr h))
      have rC := nl_app (p := [.Cmp (.Reg .RAX) (.Imm (if op = .And then 1 else 3)), .Jcc .E next])
        (nls (by simp)) dB bB
      have dAll := d_append d1 rC.1 b1 rC.2 (fun _ h h' => by omega)
      have bAll := b_append (b1.mono fun x h => show next.toInt ≤ x ∧ x < n2.toInt by omega)
        (rC.2.mono fun x h => by omega)
      simp only [constructs]
      exact ⟨by omega, by omega, bAll, dAll⟩
    · -- strict operations
      have hne : op ≠ .And ∧ op ≠ .Or := by tauto
      rw [gen_strict_eq hne] at hg
      cases ha : Codegen.gen names next a with
      | Error _ => simp [ha] at hg
      | Ok r1 =>
      obtain ⟨ca, n1⟩ := r1
      cases hb' : Codegen.gen (none :: names) n1 b with
      | Error _ => simp [ha, hb'] at hg
      | Ok r2 =>
      obtain ⟨cb, n2⟩ := r2
      simp only [ha, hb', ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
      obtain ⟨l1, l2, b1, d1⟩ := iha names next n1 ca ha h0 (by omega)
      obtain ⟨l3, l4, b2, d2⟩ := ihb (none :: names) n1 n2 cb hb' (by omega) (by omega)
      -- the operation's code: no labels, or (comparisons) n2 and n2 + 1, and the next label after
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
      simp only [constructs]
      exact ⟨by omega, by omega, bAll, dAll⟩

/-! ## Where `labelPos` finds a label -/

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

/-! ## The depth count -/

theorem dep_lt (e : expr) : dep e < constructs e := by
  induction e with
  | Nat _ | Bool _ | Unit | Var _ => simp [dep, constructs]
  | Binop op a b iha ihb => cases op <;> simp only [dep, constructs] <;> omega
  | Let _ _ a b iha ihb => simp only [dep, constructs]; omega
  | Not a ih => simp only [dep, constructs]; omega
  | If c a b ihc iha ihb => simp only [dep, constructs]; omega

theorem max_toInt (a b : ML.int) : (ML.max a b).toInt = max a.toInt b.toInt := by
  unfold ML.max
  split_ifs with h <;> rw [ge_iff_le, ML.int.le_def] at h <;> omega

theorem depth_eq (e : expr) (h : constructs e < 2 ^ 28) : (Codegen.depth e).toInt = dep e := by
  induction e with
  | Nat _ | Bool _ | Unit | Var _ => simp [Codegen.depth, dep]; rfl
  | Binop op a b iha ihb =>
    simp only [constructs] at h
    have ea := iha (by omega); have eb := ihb (by omega)
    have := dep_lt b
    cases op <;> simp only [Codegen.depth, dep, max_toInt, ea, eb] <;>
      first | (push_cast; omega) |
        (rw [add_fits _ _ _ _ one_toInt eb (by omega)]; push_cast; omega)
  | Let _ _ a b iha ihb =>
    simp only [constructs] at h
    have ea := iha (by omega); have eb := ihb (by omega)
    have := dep_lt b
    simp only [Codegen.depth, dep, max_toInt, ea]
    rw [add_fits _ _ _ _ one_toInt eb (by omega)]; push_cast; omega
  | Not a ih => simp only [constructs] at h; simp only [Codegen.depth, dep]; exact ih (by omega)
  | If c a b ihc iha ihb =>
    simp only [constructs] at h
    simp only [Codegen.depth, dep, max_toInt, ihc (by omega), iha (by omega), ihb (by omega)]; push_cast; omega

/-! ## The whole program -/

abbrev Instr := ml.josc.X86.instr

theorem get_mid (pre c post : List Instr) (j : Nat) : (pre ++ (c ++ post))[j]? =
    if j < pre.length then pre[j]? else if j < pre.length + c.length then c[j - pre.length]?
    else post[j - pre.length - c.length]? := by
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]

def pre (d : ML.int) : List Instr :=
  [.Mov (.Reg .RCX) (.Reg .RSP), .Sub (.Reg .RCX) (.Imm (8 * d)), .Jcc .B Codegen.oom_label,
   .Cmp (.Reg .RCX) (.Reg .RDI), .Jcc .B Codegen.oom_label]

def post : List Instr :=
  [.Ret, .Label Codegen.overflow_label, .Fail Codegen.overflow_code, .Label Codegen.div_zero_label,
   .Fail Codegen.div_zero_code, .Label Codegen.oom_label, .Fail Codegen.oom_code]

theorem get_post (d : ML.int) (c : List Instr) (k : Nat) :
    (pre d ++ (c ++ post))[5 + c.length + k]? = post[k]? := by
  rw [get_mid, show (pre d).length = 5 from rfl, if_neg (by omega), if_neg (by omega)]; congr 1; omega

theorem get_c (d : ML.int) (c : List Instr) (i : Nat) (hi : i < c.length) :
    (pre d ++ (c ++ post))[5 + i]? = c[i]? := by
  rw [get_mid, show (pre d).length = 5 from rfl, if_neg (by omega), if_pos (by omega)]; congr 1; omega

theorem program_eq {e : expr} {code : List Instr} (h : Codegen.program e = .Ok code) :
    ∃ c n', Codegen.gen [] Codegen.first_label e = .Ok (c, n') ∧ code = pre (Codegen.depth e) ++ (c ++ post) := by
  unfold Codegen.program at h
  cases hg : Codegen.gen [] Codegen.first_label e with
  | Error _ => simp [hg] at h
  | Ok r =>
    obtain ⟨c, n'⟩ := r
    simp only [hg, ML.result.Ok.injEq] at h
    exact ⟨c, n', rfl, h.symm⟩

/-- The program's own label `l` (a label of `c`, or a stub label `0`, `1`, `2`) is found where it is
defined: nothing before defines it. -/
theorem pre_nl (d : ML.int) : NL (pre d) := nls (by simp [pre])

theorem labelPos_c {c : List Instr} {n' : ML.int} (d : ML.int) (hD : D c) {i : Nat} {l : ML.int}
    (hi : c[i]? = some (.Label l)) : labelPos (pre d ++ (c ++ post)) l = some (5 + i) := by
  have hlen : (pre d).length = 5 := rfl
  have hlt := lt_of_get hi
  apply labelPos_of
  · rw [get_c d c i hlt]; exact hi
  · intro j hj h
    rw [get_mid, hlen] at h
    split_ifs at h with h1 h2
    · exact pre_nl d j l h
    · have := hD _ _ l h hi; omega
    · omega

theorem labelPos_stub {c : List Instr} (d : ML.int) (hB : B c (fun x => 3 ≤ x)) (k : Nat) (l : ML.int)
    (hk : post[k]? = some (.Label l)) (hl : 0 ≤ l.toInt ∧ l.toInt < 3)
    (hbefore : ∀ j < k, post[j]? ≠ some (.Label l)) :
    labelPos (pre d ++ (c ++ post)) l = some (5 + c.length + k) := by
  have hlen : (pre d).length = 5 := rfl
  apply labelPos_of
  · rw [get_post]; exact hk
  · intro j hj h
    rw [get_mid, hlen] at h
    split_ifs at h with h1 h2
    · exact pre_nl d j l h
    · have := hB _ l h; omega
    · exact hbefore (j - 5 - c.length) (by omega) h

theorem stubs {c : List Instr} (d : ML.int) (hB : B c (fun x => 3 ≤ x)) : Stubs (pre d ++ (c ++ post)) := by
  have hlen : (pre d).length = 5 := rfl
  intro er
  cases er
  · refine ⟨5 + c.length + 1, labelPos_stub d hB 1 _ rfl (by decide) (fun j hj => by
      rcases j with _ | _ | _ | _ | _ | j <;> simp [post] <;> (try decide) <;> omega), ?_, ⟨Codegen.overflow_code, ?_, rfl⟩⟩
    · rw [get_post]; rfl
    · rw [show 5 + c.length + 1 + 1 = 5 + c.length + 2 by omega, get_post]; rfl
  · refine ⟨5 + c.length + 3, labelPos_stub d hB 3 _ rfl (by decide) (fun j hj => by
      rcases j with _ | _ | _ | _ | _ | j <;> simp [post] <;> (try decide) <;> omega), ?_, ⟨Codegen.div_zero_code, ?_, rfl⟩⟩
    · rw [get_post]; rfl
    · rw [show 5 + c.length + 3 + 1 = 5 + c.length + 4 by omega, get_post]; rfl

theorem ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_ofNat_lt x.isLt]

theorem _root_.Spec.Compiler.C1_proof : Spec.Compiler.C1 := by
  intro e code tc hc regs
  dsimp only
  simp only [Codegen.compile] at hc
  cases ht : Typecheck.type_of [] e with
  | Error _ => simp [ht] at hc
  | Ok t =>
  simp only [ht] at hc
  split_ifs at hc with hbig
  have hsize := (Proofs.Compiler.small_iff e).1 hbig
  have hty := Proofs.Compiler.sound [] e t ht
  have hp : Codegen.program e = .Ok code := by
    cases t <;> (simp only at hc; split at hc <;> simp_all)
  obtain ⟨c, n', hg, rfl⟩ := program_eq hp
  -- labels
  have hlab := gen_labels e [] Codegen.first_label n' c hg (by decide) (by
    rw [show Codegen.first_label.toInt = 3 by decide]; omega)
  obtain ⟨-, -, hB, hD⟩ := hlab
  have hB3 : B c (fun x => 3 ≤ x) := hB.mono (fun x h => by
    rw [show Codegen.first_label.toInt = 3 by decide] at h; exact h.1)
  set code := pre (Codegen.depth e) ++ (c ++ post) with hcode
  have hlen : (pre (Codegen.depth e)).length = 5 := rfl
  have hst := stubs (Codegen.depth e) hB3
  have hsub : Sub code 5 c := fun i hi => by rw [hcode, get_c _ _ _ hi]
  have hlbl : Lbl code 5 c := fun i l hi => labelPos_c (n' := n') _ hD hi
  have hcl : code.length = 5 + c.length + 7 := by simp [code, pre, post]; omega
  -- the stack check
  set st := stackOf regs
  set R := regs .RSP
  have hdep := depth_eq e hsize
  have hdl := dep_lt e
  have himm : imm (8 * Codegen.depth e) = BitVec.ofNat 64 (8 * dep e) := imm_nat _ _ (by
    rw [Proofs.Compiler.toInt_mul _ _ (by rw [Proofs.Compiler.toInt_lit 8 (by norm_num), hdep]; omega),
      Proofs.Compiler.toInt_lit 8 (by norm_num), hdep]; push_cast; rfl)
  have hoom : labelPos code Codegen.oom_label = some (5 + c.length + 5) :=
    labelPos_stub _ hB3 5 _ rfl (by decide) (fun j hj => by rcases j with _ | _ | _ | _ | _ | j <;> simp [post] <;> (try decide) <;> omega)
  have hfail : ∀ m : Machine, m.pc = 5 + c.length + 5 → Ends st code m 2 (.failed 4) := by
    intro m hm
    have l1 := step_label (st := st) (code := code) (m := m) (l := Codegen.oom_label) (by
      rw [hm, hcode, get_post]; rfl)
    have l2 := step_fail (st := st) (code := code) (m := X86.next m) (k := Codegen.oom_code) (by
      simp only [next_pc, hm]; rw [hcode, show 5 + c.length + 5 + 1 = 5 + c.length + 6 by omega, get_post]; rfl)
    exact Ends.steps (.one l1) (ends_of_step l2)
  let m0 := X86.start regs
  have s0 := step_mov_reg (st := st) (code := code) (m := m0) (r := .RCX) (s := .Reg .RSP) (by rfl) (read_reg .RSP)
  set m1 := X86.next (setReg m0 .RCX (m0.regs .RSP))
  have s1 := step_sub (st := st) (code := code) (m := m1) (r := .RCX) (s := .Imm (8 * Codegen.depth e)) (by rfl)
    (read_imm _)
  set m2 := X86.next (setReg { m1 with flags := subFlags (m1.regs .RCX) (imm (8 * Codegen.depth e)) } .RCX
    (m1.regs .RCX - imm (8 * Codegen.depth e)))
  have r1 : m1.regs .RCX = R := rfl
  have hR := R.isLt
  have hfuel : ∀ n, n ≤ code.length + 1 → ∀ s, Ends st code m0 n s → run st code (code.length + 1) m0 = s := by
    intro n hn s h; have := h (code.length + 1 - n); rwa [Nat.add_sub_cancel' hn] at this
  by_cases hsmall : R.toNat < 8 * dep e
  · -- the stack is too small: out of memory
    right
    have s2 := step_jcc_taken (st := st) (code := code) (m := m2) (c := .B) (by rfl)
      (by simp only [m2, next_flags, holds, subFlags, r1, himm, toNat_ofNat_lt (show 8 * dep e < 2 ^ 64 by omega)];
          simp [hsmall]) hoom
    refine ⟨hfuel 5 (by omega) _ (Ends.steps (.step s0 (.step s1 (.one s2))) (hfail _ rfl)), ?_⟩
    show R.toNat < _; omega
  have s2 := step_jcc_not (st := st) (code := code) (m := m2) (c := .B) (by rfl)
    (by simp only [m2, next_flags, holds, subFlags, r1, himm, toNat_ofNat_lt (show 8 * dep e < 2 ^ 64 by omega)];
        simp [hsmall]) hoom
  set m3 := X86.next m2
  have r3 : m3.regs .RCX = BitVec.ofNat 64 (R.toNat - 8 * dep e) := by
    show R - imm (8 * Codegen.depth e) = _
    rw [himm]; conv => lhs; rw [← ofNat_toNat R]
    rw [ofNat_sub _ _ (by omega) hR]
  have s3 := step_cmp (st := st) (code := code) (m := m3) (r := .RCX) (s := .Reg .RDI) (by rfl) (read_reg .RDI)
  set m4 := X86.next { m3 with flags := subFlags (m3.regs .RCX) (m3.regs .RDI) }
  have r4 : m3.regs .RDI = regs .RDI := rfl
  by_cases hlow : R.toNat - 8 * dep e < (regs .RDI).toNat
  · right
    have s4 := step_jcc_taken (st := st) (code := code) (m := m4) (c := .B) (by rfl)
      (by simp only [m4, next_flags, holds, subFlags, r3, r4, toNat_ofNat_lt (show R.toNat - 8 * dep e < 2 ^ 64 by omega)];
          simp [hlow]) hoom
    refine ⟨hfuel 7 (by omega) _ (Ends.steps (.step s0 (.step s1 (.step s2 (.step s3 (.one s4))))) (hfail _ rfl)), ?_⟩
    show R.toNat < _; omega
  left
  have s4 := step_jcc_not (st := st) (code := code) (m := m4) (c := .B) (by rfl)
    (by simp only [m4, next_flags, holds, subFlags, r3, r4, toNat_ofNat_lt (show R.toNat - 8 * dep e < 2 ^ 64 by omega)];
        simp [hlow]) hoom
  set m5 := X86.next m4
  have st5 : Steps st code 5 m0 m5 := .step s0 (.step s1 (.step s2 (.step s3 (.one s4))))
  have rsp5 : m5.regs .RSP = R := rfl
  have hf : Frame st [] [] R.toNat m5 :=
    ⟨by rw [rsp5, ofNat_toNat], by simp [st, stackOf, R], by show (regs .RDI).toNat ≤ R.toNat; omega,
     fun x j hj => by simp [slotN] at hj⟩
  have res := gen_correct (st := st) (code := code) hty [] [] Codegen.first_label c n' 5 R.toNat m5 hg
    (fun x t hx => by simp at hx) (fun x v hx => by simp at hx) hf rfl hsub hlbl hst
    (by show (regs .RDI).toNat + 8 * dep e ≤ R.toNat; omega) (by simpa using hsize)
  cases ho : eval [] e with
  | wrong => rw [ho] at res; exact res.elim
  | err er =>
    rw [ho] at res
    exact hfuel (5 + (c.length + 2)) (by omega) _ (Ends.steps st5 res)
  | val v =>
    rw [ho] at res
    obtain ⟨n, m', hn, st', pc', rax', rsp', -, -⟩ := res
    have sr := step_ret (st := st) (code := code) (m := m') (by
      rw [pc', hcode, show 5 + c.length = 5 + c.length + 0 by omega, get_post]; rfl)
      (by rw [rsp', rsp5]; rfl)
    rw [rax'] at sr
    exact hfuel (5 + n + 1) (by omega) _ (Ends.steps (st5.trans st') (ends_of_step sr))

end Proofs.CompilerTop

import Spec.Babyc
/-!
# Proofs: babyc   (statements in Spec/Babyc.lean, from design/babyc.md)

The theorems are about the extracted OCaml (`Gen/ML/Babyc.lean`): eval, exec, compile, run, fold.
Plan: first, what eval and exec compute one construct at a time (Option.bind form); then
`exec_append` (running code then more code); then positions (`index_of`/`nth` on 63-bit ints
agree with list positions below 2^62: assumption A1) and the stack layout `holds`; then the
compiler correctness theorem C2 by induction on the expression, and C3 as its corollary.
-/
open ml.babyc Spec.Babyc Syntax Machine

namespace Proofs.Babyc

/-! What the extracted `eval` computes, one construct at a time, in Option.bind/map form. -/
section
variable (env : Eval.env) (a b c : expr)
@[simp] theorem eval_num (n) : Eval.eval env (.Num n) = some n := by simp [Eval.eval]
@[simp] theorem eval_var (x) : Eval.eval env (.Var x) = ML.List.assoc_opt x env := by simp [Eval.eval]
@[simp] theorem eval_add : Eval.eval env (.Add a b) = (Eval.eval env a).bind fun x => (Eval.eval env b).map (x + ·) := by
  simp only [Eval.eval]; cases Eval.eval env a <;> cases Eval.eval env b <;> rfl
@[simp] theorem eval_sub : Eval.eval env (.Sub a b) = (Eval.eval env a).bind fun x => (Eval.eval env b).map (x - ·) := by
  simp only [Eval.eval]; cases Eval.eval env a <;> cases Eval.eval env b <;> rfl
@[simp] theorem eval_mul : Eval.eval env (.Mul a b) = (Eval.eval env a).bind fun x => (Eval.eval env b).map (x * ·) := by
  simp only [Eval.eval]; cases Eval.eval env a <;> cases Eval.eval env b <;> rfl
@[simp] theorem eval_less : Eval.eval env (.Less a b) =
    (Eval.eval env a).bind fun x => (Eval.eval env b).map fun y => if x < y then 1 else 0 := by
  simp only [Eval.eval]; cases Eval.eval env a <;> cases Eval.eval env b <;> rfl
@[simp] theorem eval_if : Eval.eval env (.If c a b) =
    (Eval.eval env c).bind fun v => if v = 0 then Eval.eval env b else Eval.eval env a := by
  simp only [Eval.eval]; cases Eval.eval env c <;> simp
@[simp] theorem eval_let (x) : Eval.eval env (.Let x a b) =
    (Eval.eval env a).bind fun v => Eval.eval ((x, v) :: env) b := by
  simp only [Eval.eval]; cases Eval.eval env a <;> rfl
end

theorem _root_.Spec.Babyc.F1_proof : Spec.Babyc.F1 := by
  intro env e
  induction e generalizing env with
  | Num n => simp [Fold.fold]
  | Var x => simp [Fold.fold]
  | Add a b iha ihb =>
      simp only [Fold.fold]; rw [eval_add, ← iha env, ← ihb env]
      generalize Fold.fold a = fa; generalize Fold.fold b = fb
      cases fa <;> cases fb <;> simp <;> split_ifs <;> simp_all [Function.comp_def]
  | Sub a b iha ihb =>
      simp only [Fold.fold]; rw [eval_sub, ← iha env, ← ihb env]
      generalize Fold.fold a = fa; generalize Fold.fold b = fb
      cases fa <;> cases fb <;> simp
  | Mul a b iha ihb =>
      simp only [Fold.fold]; rw [eval_mul, ← iha env, ← ihb env]
      generalize Fold.fold a = fa; generalize Fold.fold b = fb
      cases fa <;> cases fb <;> simp <;> split_ifs <;> simp_all [Function.comp_def]
  | Less a b iha ihb =>
      simp only [Fold.fold]; rw [eval_less, ← iha env, ← ihb env]
      generalize Fold.fold a = fa; generalize Fold.fold b = fb
      cases fa <;> cases fb <;> simp
  | If c a b ihc iha ihb =>
      simp only [Fold.fold]; rw [eval_if, ← ihc env, ← iha env, ← ihb env]
      generalize Fold.fold c = fc
      cases fc <;> simp <;> split_ifs <;> simp_all [Function.comp_def]
  | Let x a b iha ihb =>
      simp only [Fold.fold, eval_let, iha, ihb]


theorem _root_.Spec.Babyc.F2_proof : Spec.Babyc.F2 := by
  intro e
  induction e with
  | Num n => simp [Fold.fold, constructs]
  | Var x => simp [Fold.fold, constructs]
  | Add a b iha ihb | Sub a b iha ihb | Mul a b iha ihb | Less a b iha ihb =>
      simp only [Fold.fold, constructs]
      generalize Fold.fold a = fa at iha; generalize Fold.fold b = fb at ihb
      cases fa <;> cases fb <;> simp only [constructs] at * <;> (try split_ifs) <;> (try simp only [constructs] at *) <;> omega
  | If c a b ihc iha ihb =>
      simp only [Fold.fold, constructs]
      generalize Fold.fold c = fc at ihc
      cases fc <;> simp only [constructs] at * <;> (try split_ifs) <;> (try simp only [constructs] at *) <;> omega
  | Let x a b iha ihb => simp only [Fold.fold, constructs]; omega

/-! Scope. -/

theorem index_of_isSome (x : String) (names : List (Option String)) :
    (Compile.index_of x names).isSome = decide (some x ∈ names) := by
  induction names with
  | nil => simp [Compile.index_of]
  | cons n rest ih =>
      unfold Compile.index_of
      by_cases h : n = some x
      · simp [h]
      · simp only [h, beq_iff_eq, if_false, List.mem_cons]
        cases hi : Compile.index_of x rest <;> simp_all <;> exact fun e => h e.symm

theorem contains_filterMap (x : String) (names : List (Option String)) :
    (names.filterMap id).contains x = decide (some x ∈ names) := by
  simp [List.mem_filterMap]

theorem isOk_binop {α : Type} (ra rb : ML.result (List α) String) (op : α) :
    isOk (Compile.binop ra rb op) = (isOk ra && isOk rb) := by
  cases ra <;> cases rb <;> rfl

theorem _root_.Spec.Babyc.C1_proof : Spec.Babyc.C1 := by
  intro names e
  induction e generalizing names with
  | Num n => simp [Compile.compile, isOk, inScope]
  | Var x =>
      simp only [Compile.compile, inScope, contains_filterMap, ← index_of_isSome]
      cases Compile.index_of x names <;> rfl
  | Add a b iha ihb | Sub a b iha ihb | Mul a b iha ihb | Less a b iha ihb =>
      simp only [Compile.compile, isOk_binop, iha, ihb, inScope]; simp
  | If c a b ihc iha ihb =>
      have hc := ihc names; have ha := iha names; have hb := ihb names
      simp only [Compile.compile, inScope]
      revert hc ha hb
      cases Compile.compile names c <;> cases Compile.compile names a <;> cases Compile.compile names b <;>
        simp [isOk] <;> intros <;> simp_all
  | Let x a b iha ihb =>
      have ha := iha names; have hb := ihb (some x :: names)
      simp only [Compile.compile, inScope]
      revert ha hb
      cases Compile.compile names a <;> cases Compile.compile (some x :: names) b <;>
        simp [isOk] <;> intros <;> simp_all


theorem inScope_fold (scope : List String) (e : expr) :
    inScope scope e = true → inScope scope (Fold.fold e) = true := by
  induction e generalizing scope with
  | Num n => simp [Fold.fold]
  | Var x => simp [Fold.fold]
  | Add a b iha ihb | Sub a b iha ihb | Mul a b iha ihb | Less a b iha ihb =>
      intro h; simp only [inScope, Bool.and_eq_true] at h
      have ha := iha scope h.1; have hb := ihb scope h.2
      simp only [Fold.fold]
      generalize Fold.fold a = fa at ha; generalize Fold.fold b = fb at hb
      cases fa <;> cases fb <;> simp_all [inScope] <;> split_ifs <;> simp_all [inScope]
  | If c a b ihc iha ihb =>
      intro h; simp only [inScope, Bool.and_eq_true] at h
      have hc := ihc scope h.1.1; have ha := iha scope h.1.2; have hb := ihb scope h.2
      simp only [Fold.fold]
      generalize Fold.fold c = fc at hc
      cases fc <;> simp_all [inScope] <;> split_ifs <;> simp_all
  | Let x a b iha ihb =>
      intro h; simp only [inScope, Bool.and_eq_true] at h
      simp [Fold.fold, inScope, iha scope h.1, ihb (x :: scope) h.2]

theorem _root_.Spec.Babyc.F3_proof : Spec.Babyc.F3 := by
  intro names e h
  rw [C1_proof] at h ⊢
  exact inScope_fold _ e h


/-! Running code. -/

theorem exec_append (c1 c2 : List instr) (s : List ML.int) :
    Machine.exec (c1 ++ c2) s = (Machine.exec c1 s).bind (Machine.exec c2) := by
  induction c1 generalizing s with
  | nil => simp [Machine.exec]
  | cons i rest ih =>
    cases i <;> rcases s with _ | ⟨b, _ | ⟨a, s⟩⟩ <;> simp only [List.cons_append, Machine.exec] <;> (repeat' split) <;> (try simp_all)

/-! Positions: `int`s that never wrap below 2^62. -/

theorem ofInt_succ (j : Nat) : ML.int.ofInt ((j : Int) + 1) = ML.int.ofInt (j : Int) + 1 := by
  apply ML.int.ext'
  simp only [ML.int.ofInt, ML.int.bv_add, ML.int.bv_one]
  rw [show ((j : Int) + 1) = ((j + 1 : Nat) : Int) by omega, BitVec.ofInt_natCast, BitVec.ofInt_natCast]
  bv_omega

theorem ofInt_pred (j : Nat) : ML.int.ofInt ((j : Int) + 1) - 1 = ML.int.ofInt (j : Int) := by
  rw [ofInt_succ]; apply ML.int.ext'; simp

theorem ofInt_succ_ne_zero (j : Nat) (h : j + 1 < 2 ^ 62) : ML.int.ofInt ((j : Int) + 1) ≠ 0 := by
  intro e
  have := congrArg (fun x : ML.int => x.bv.toNat) e
  simp only [ML.int.ofInt, ML.int.bv_zero] at this
  rw [show ((j : Int) + 1) = ((j + 1 : Nat) : Int) by omega, BitVec.ofInt_natCast] at this
  simp at this; omega

theorem nth_ofInt (s : List ML.int) (j : Nat) (h : j < 2 ^ 62) :
    Machine.nth s (ML.int.ofInt (j : Int)) = s[j]? := by
  induction s generalizing j with
  | nil => simp [Machine.nth]
  | cons v rest ih =>
      unfold Machine.nth
      cases j with
      | zero => simp; intro hne; exact absurd rfl hne
      | succ j =>
          simp only [Nat.cast_add, Nat.cast_one]
          rw [if_neg (by simpa using ofInt_succ_ne_zero j h), ofInt_pred, ih j (by omega)]
          simp

theorem index_of_spec (x : String) (names : List (Option String)) (i : ML.int) :
    Compile.index_of x names = some i →
      ∃ j : Nat, i = ML.int.ofInt (j : Int) ∧ names[j]? = some (some x) ∧ some x ∉ names.take j := by
  induction names generalizing i with
  | nil => simp [Compile.index_of]
  | cons n rest ih =>
      unfold Compile.index_of
      by_cases h : n = some x
      · subst h; simp; intro e; exact ⟨0, by rw [← e]; rfl, by simp, by simp⟩
      · simp only [h, beq_iff_eq, if_false]
        cases hi : Compile.index_of x rest with
        | none => simp
        | some i' =>
            simp only [Option.some.injEq]; intro e; subst e
            obtain ⟨j, hj, hget, hnot⟩ := ih i' hi
            refine ⟨j + 1, ?_, by simpa using hget, ?_⟩
            · rw [hj]; push_cast; exact (ofInt_succ j).symm
            · simp [List.take_succ_cons, hnot, Ne.symm h]

theorem assoc_opt_eq_lookup (k : String) (l : List (String × ML.int)) : ML.List.assoc_opt k l = l.lookup k := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨a, b⟩ := p
      simp only [ML.List.assoc_opt, List.lookup, ih]
      by_cases h : a = k
      · subst h; simp
      · have h1 : (a == k) = false := by simp [h]
        have h2 : (k == a) = false := by simp [Ne.symm h]
        simp [h1, h2]

/-! The stack layout `holds`, as a proposition. -/

theorem holds_iff (names : List (Option String)) (env : Eval.env) (s : List ML.int) :
    holds names env s = true ↔
      ∀ (i : Nat) (x : String), names[i]? = some (some x) → some x ∉ names.take i →
        ∃ v, env.lookup x = some v ∧ s[i]? = some v := by
  unfold holds
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro H i x hi hnot
    have hlt : i < names.length := by
      rcases Nat.lt_or_ge i names.length with h | h
      · exact h
      · simp [List.getElem?_eq_none h] at hi
    have := H i hlt
    rw [hi] at this
    simp only [Bool.or_eq_true, List.contains_iff_mem, hnot, decide_false, false_or] at this
    revert this; cases env.lookup x <;> simp
  · intro H i hlt
    cases hi : names[i]? with
    | none => simp
    | some o =>
        cases o with
        | none => simp
        | some x =>
            simp only [Bool.or_eq_true]
            by_cases hm : some x ∈ names.take i
            · left; simpa using hm
            · right; obtain ⟨v, hv, hs⟩ := H i x hi hm; simp [hv, hs]

theorem holds_none {names env s} (v : ML.int) (h : holds names env s = true) :
    holds (none :: names) env (v :: s) = true := by
  rw [holds_iff] at h ⊢
  intro i x hi hnot
  cases i with
  | zero => simp at hi
  | succ j =>
      simp only [List.getElem?_cons_succ, List.take_succ_cons, List.mem_cons, reduceCtorEq, false_or] at hi hnot
      simpa using h j x hi hnot

theorem holds_some {names env s} (x : String) (v : ML.int) (h : holds names env s = true) :
    holds (some x :: names) ((x, v) :: env) (v :: s) = true := by
  rw [holds_iff] at h ⊢
  intro i y hi hnot
  cases i with
  | zero => simp at hi; subst hi; simp [List.lookup]
  | succ j =>
      simp only [List.getElem?_cons_succ, List.take_succ_cons, List.mem_cons, Option.some.injEq, not_or] at hi hnot
      obtain ⟨hxy, hnot⟩ := hnot
      obtain ⟨w, hw, hs⟩ := h j y hi hnot
      have : (y == x) = false := by simp [hxy]
      exact ⟨w, by simp [List.lookup, this, hw], by simpa using hs⟩

/-! The compiler's result, one construct at a time. -/

theorem binop_ok {α : Type} (ra rb : ML.result (List α) String) (op : α) (code : List α) :
    Compile.binop ra rb op = .Ok code ↔ ∃ ca cb, ra = .Ok ca ∧ rb = .Ok cb ∧ code = ca ++ cb ++ [op] := by
  cases ra <;> cases rb <;> simp [Compile.binop, eq_comm]

theorem fits_left {names a b} (n : Nat) (h : names.length + (1 + constructs a + constructs b) < 2 ^ 62) :
    Fits names a := by unfold Fits; omega
theorem fits_right {names a b} (h : names.length + (1 + constructs a + constructs b) < 2 ^ 62) (o : Option String) :
    Fits (o :: names) b := by unfold Fits; simp; omega

/-- C2 for one binary operation, given the operands' facts. -/
theorem binop_correct (op : instr) (f : ML.int → ML.int → ML.int)
    (hop : ∀ va vb k s, Machine.exec (op :: k) (vb :: va :: s) = Machine.exec k (f va vb :: s))
    (ca cb : List instr) (s : List ML.int) (va vb : ML.int)
    (ha : ∀ k, Machine.exec (ca ++ k) s = Machine.exec k (va :: s))
    (hb : ∀ k, Machine.exec (cb ++ k) (va :: s) = Machine.exec k (vb :: va :: s)) :
    ∀ k, Machine.exec (ca ++ cb ++ [op] ++ k) s = Machine.exec k (f va vb :: s) := by
  intro k
  simp only [List.append_assoc, List.singleton_append]
  rw [ha, hb, hop]

theorem _root_.Spec.Babyc.C2_proof : Spec.Babyc.C2 := by
  intro names e
  induction e generalizing names with
  | Num n =>
      intro code env s _ hc _
      simp [Compile.compile] at hc; subst hc
      exact ⟨n, by simp, fun k => by simp [Machine.exec]⟩
  | Var x =>
      intro code env s hfit hc hh
      cases hi : Compile.index_of x names with
      | none => simp [Compile.compile, hi] at hc
      | some i =>
          simp [Compile.compile, hi] at hc; subst hc
          obtain ⟨j, rfl, hget, hnot⟩ := index_of_spec x names i hi
          obtain ⟨v, hv, hs⟩ := (holds_iff names env s).1 hh j x hget hnot
          have hj : j < names.length := by
            rcases Nat.lt_or_ge j names.length with h | h
            · exact h
            · simp [List.getElem?_eq_none h] at hget
          have hj62 : j < 2 ^ 62 := by unfold Fits at hfit; omega
          refine ⟨v, by simp [assoc_opt_eq_lookup, hv], fun k => ?_⟩
          simp [Machine.exec, nth_ofInt s j hj62, hs]
  | Add a b iha ihb =>
      intro code env s hfit hc hh
      simp only [Compile.compile, binop_ok] at hc
      obtain ⟨ca, cb, hca, hcb, rfl⟩ := hc
      unfold Fits at hfit; simp only [constructs] at hfit
      obtain ⟨va, hva, ha⟩ := iha names ca env s (fits_left 0 hfit) hca hh
      obtain ⟨vb, hvb, hb⟩ := ihb (none :: names) cb env (va :: s) (fits_right hfit none) hcb (holds_none va hh)
      exact ⟨va + vb, by simp [hva, hvb],
        binop_correct _ (fun a b => a + b) (fun _ _ _ _ => by simp [Machine.exec]) ca cb s va vb ha hb⟩
  | Sub a b iha ihb =>
      intro code env s hfit hc hh
      simp only [Compile.compile, binop_ok] at hc
      obtain ⟨ca, cb, hca, hcb, rfl⟩ := hc
      unfold Fits at hfit; simp only [constructs] at hfit
      obtain ⟨va, hva, ha⟩ := iha names ca env s (fits_left 0 hfit) hca hh
      obtain ⟨vb, hvb, hb⟩ := ihb (none :: names) cb env (va :: s) (fits_right hfit none) hcb (holds_none va hh)
      exact ⟨va - vb, by simp [hva, hvb],
        binop_correct _ (fun a b => a - b) (fun _ _ _ _ => by simp [Machine.exec]) ca cb s va vb ha hb⟩
  | Mul a b iha ihb =>
      intro code env s hfit hc hh
      simp only [Compile.compile, binop_ok] at hc
      obtain ⟨ca, cb, hca, hcb, rfl⟩ := hc
      unfold Fits at hfit; simp only [constructs] at hfit
      obtain ⟨va, hva, ha⟩ := iha names ca env s (fits_left 0 hfit) hca hh
      obtain ⟨vb, hvb, hb⟩ := ihb (none :: names) cb env (va :: s) (fits_right hfit none) hcb (holds_none va hh)
      exact ⟨va * vb, by simp [hva, hvb],
        binop_correct _ (fun a b => a * b) (fun _ _ _ _ => by simp [Machine.exec]) ca cb s va vb ha hb⟩
  | Less a b iha ihb =>
      intro code env s hfit hc hh
      simp only [Compile.compile, binop_ok] at hc
      obtain ⟨ca, cb, hca, hcb, rfl⟩ := hc
      unfold Fits at hfit; simp only [constructs] at hfit
      obtain ⟨va, hva, ha⟩ := iha names ca env s (fits_left 0 hfit) hca hh
      obtain ⟨vb, hvb, hb⟩ := ihb (none :: names) cb env (va :: s) (fits_right hfit none) hcb (holds_none va hh)
      exact ⟨if va < vb then 1 else 0, by simp [hva, hvb],
        binop_correct _ (fun a b => if a < b then 1 else 0) (fun _ _ _ _ => by simp [Machine.exec]) ca cb s va vb ha hb⟩
  | If c a b ihc iha ihb =>
      intro code env s hfit hc hh
      unfold Fits at hfit; simp only [constructs] at hfit
      cases hrc : Compile.compile names c <;> cases hra : Compile.compile names a <;>
        cases hrb : Compile.compile names b <;> simp [Compile.compile, hrc, hra, hrb] at hc
      subst hc
      rename_i cc ca cb
      obtain ⟨vc, hvc, hcc⟩ := ihc names cc env s (by unfold Fits; omega) hrc hh
      obtain ⟨va, hva, hca⟩ := iha names ca env s (by unfold Fits; omega) hra hh
      obtain ⟨vb, hvb, hcb⟩ := ihb names cb env s (by unfold Fits; omega) hrb hh
      have ea := hca []; have eb := hcb []
      simp only [List.append_nil] at ea eb
      by_cases h0 : vc = 0
      · refine ⟨vb, by simp [hvc, h0, hvb], fun k => ?_⟩
        rw [List.append_assoc, hcc]; simp [Machine.exec, h0, eb]
      · refine ⟨va, by simp [hvc, h0, hva], fun k => ?_⟩
        rw [List.append_assoc, hcc]; simp [Machine.exec, h0, ea]
  | Let x a b iha ihb =>
      intro code env s hfit hc hh
      unfold Fits at hfit; simp only [constructs] at hfit
      cases hra : Compile.compile names a <;> cases hrb : Compile.compile (some x :: names) b <;>
        simp [Compile.compile, hra, hrb] at hc
      subst hc
      rename_i ca cb
      obtain ⟨va, hva, ha⟩ := iha names ca env s (by unfold Fits; omega) hra hh
      obtain ⟨vb, hvb, hb⟩ := ihb (some x :: names) cb ((x, va) :: env) (va :: s)
        (by unfold Fits; simp; omega) hrb (holds_some x va hh)
      refine ⟨vb, by simp [hva, hvb], fun k => ?_⟩
      simp only [List.append_assoc, List.singleton_append]
      rw [ha, hb]; simp [Machine.exec]

theorem _root_.Spec.Babyc.C3_proof : Spec.Babyc.C3 := by
  intro e code hfit hc
  obtain ⟨v, hv, hx⟩ := C2_proof [] e code [] [] hfit hc (by simp [holds])
  have := hx []
  simp only [List.append_nil] at this
  refine ⟨v, hv, ?_⟩
  simp [Compile.run, hc, this, Machine.exec]

end Proofs.Babyc

import Proofs.CompilerScope
/-!
# Proofs: compiler — sizes of the core program (stack depth, captured values), and W1
-/
open PDD ml.josc Syntax Spec.Compiler Closure Proofs.CompilerScope

namespace Proofs.CompilerBound

/-! ## Free variables are no more than constructs -/

theorem length_add (y : String) (xs : List String) : (Closure.add y xs).length ≤ xs.length + 1 := by
  unfold Closure.add; split_ifs <;> simp

theorem length_union (xs ys : List String) : (Closure.union xs ys).length ≤ xs.length + ys.length := by
  unfold Closure.union
  induction ys generalizing xs with
  | nil => simp
  | cons y rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have := ih (Closure.add y xs); have := length_add y xs; omega

theorem length_remove (x : String) (xs : List String) : (Closure.remove x xs).length ≤ xs.length := by
  unfold Closure.remove; exact List.length_filter_le _ _

theorem length_remove_all (b xs : List String) : (Closure.remove_all b xs).length ≤ xs.length := by
  induction b generalizing xs with
  | nil => simp [Closure.remove_all]
  | cons y rest ih => simp only [Closure.remove_all]; exact (ih _).trans (length_remove _ _)

mutual
theorem fv_len (e : expr) : (Closure.fv e).length ≤ constructs e := by
  match e with
  | .Nat _ | .Bool _ | .Unit | .Var _ => simp [Closure.fv, constructs]
  | .Binop _ a b | .App a b =>
    have := fv_len a; have := fv_len b; have := length_union (Closure.fv a) (Closure.fv b)
    simp only [Closure.fv, constructs]; omega
  | .Let x _ a b =>
    have := fv_len a; have := fv_len b; have := length_remove x (Closure.fv b)
    have := length_union (Closure.fv a) (Closure.remove x (Closure.fv b))
    simp only [Closure.fv, constructs]; omega
  | .Not a => have := fv_len a; simp only [Closure.fv, constructs]; omega
  | .If c a b =>
    have := fv_len c; have := fv_len a; have := fv_len b
    have := length_union (Closure.fv c) (Closure.fv a)
    have := length_union (Closure.union (Closure.fv c) (Closure.fv a)) (Closure.fv b)
    simp only [Closure.fv, constructs]; omega
  | .Fun x _ b =>
    have := fv_len b; have := length_remove x (Closure.fv b)
    simp only [Closure.fv, constructs]; omega
  | .Letrec defs b =>
    have := fv_defs_len defs; have := fv_len b
    have := length_union (Closure.fv_defs defs) (Closure.fv b)
    have := length_remove_all (Closure.def_names defs) (Closure.union (Closure.fv_defs defs) (Closure.fv b))
    simp only [Closure.fv, constructs]; omega
theorem fv_defs_len (defs : List (String × ty × expr)) : (Closure.fv_defs defs).length ≤ constructsDefs defs := by
  match defs with
  | [] => simp [Closure.fv_defs, constructsDefs]
  | (_, _, d) :: rest =>
    have := fv_len d; have := fv_defs_len rest; have := length_union (Closure.fv d) (Closure.fv_defs rest)
    simp only [Closure.fv_defs, constructsDefs]; omega
end

/-! ## Bounds of the core program -/

/-- The most stack slots a core expression's code uses at once (the compiler's `depth`, in `Nat`). -/
def dep : cexpr → Nat
  | .CBinop .And a b => max (dep a) (dep b)
  | .CBinop .Or a b => max (dep a) (dep b)
  | .CBinop _ a b => max (dep a) (1 + dep b)
  | .CLet _ a b => max (dep a) (1 + dep b)
  | .CApp a b => max (dep a) (1 + dep b)
  | .CNot a => dep a
  | .CIf c a b => max (dep c) (max (dep a) (dep b))
  | .CLetrec defs b => defs.length + dep b
  | _ => 0

/-- Captured values read from the closure have indices below `n`. -/
def CapsBnd (n : Nat) (caps : List cexpr) : Prop := ∀ c ∈ caps, ∀ i, c = .CEnv i → 0 ≤ i.toInt ∧ i.toInt < n

/-- Every closure index, number of captured values and number of letrec definitions is below `n`. -/
def Bnd (n : Nat) : cexpr → Prop
  | .CEnv i => 0 ≤ i.toInt ∧ i.toInt < n
  | .CBinop _ a b => Bnd n a ∧ Bnd n b
  | .CApp a b => Bnd n a ∧ Bnd n b
  | .CLet _ a b => Bnd n a ∧ Bnd n b
  | .CNot a => Bnd n a
  | .CIf c a b => Bnd n c ∧ Bnd n a ∧ Bnd n b
  | .CClo _ caps => caps.length < n ∧ CapsBnd n caps
  | .CLetrec defs b => defs.length < n ∧ (∀ d ∈ defs, d.2.2.length < n ∧ CapsBnd n d.2.2) ∧ Bnd n b
  | _ => True

/-- Every code's body is bounded and uses at most `n` stack slots. -/
def CodesBnd (n : Nat) (codes : List code) : Prop := ∀ c ∈ codes, Bnd n c.2 ∧ dep c.2 ≤ n

theorem index_of_bnd {x : String} {xs : List String} {i : ML.int} (hl : xs.length < 2 ^ 61)
    (h : Closure.index_of x xs = some i) : 0 ≤ i.toInt ∧ i.toInt < xs.length := by
  induction xs generalizing i with
  | nil => simp [Closure.index_of] at h
  | cons y rest ih =>
    unfold Closure.index_of at h
    split_ifs at h
    · cases h; rw [show ML.int.toInt 0 = 0 by decide]; simp
    · cases hr : Closure.index_of x rest with
      | none => rw [hr] at h; cases h
      | some j =>
        rw [hr] at h; cases h
        simp only [List.length_cons] at hl ⊢
        obtain ⟨h1, h2⟩ := ih (by omega) hr
        rw [ML.int.toInt_add_one _ (by omega)]; omega

theorem var_ref_bnd {locals captured : List String} {n : Nat} (hc : captured.length ≤ n) (hn : n < 2 ^ 61)
    (x : String) : ∀ i, Closure.var_ref locals captured x = .CEnv i → 0 ≤ i.toInt ∧ i.toInt < n := by
  intro i h
  unfold Closure.var_ref at h
  split_ifs at h
  cases hi : Closure.index_of x captured with
  | none => rw [hi] at h; cases h
  | some j =>
    rw [hi] at h; cases h
    have := index_of_bnd (by omega) hi; omega

theorem caps_bnd {locals captured : List String} {n : Nat} (hc : captured.length ≤ n) (hn : n < 2 ^ 61)
    (xs : List String) : CapsBnd n (xs.map (Closure.var_ref locals captured)) := by
  intro c hm i hi
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 hm
  exact var_ref_bnd hc hn x i hi

theorem length_cc_defs (locals captured : List String) (codes : List code) :
    ∀ defs : List (String × ty × expr), (cc_defs locals captured codes defs).1.length = defs.length
  | [] => by simp [cc_defs]
  | (_, _, d) :: rest => by
    cases d <;> simp [cc_defs, length_cc_defs]

theorem defs_le (defs : List (String × ty × expr)) : defs.length ≤ constructsDefs defs := by
  induction defs with
  | nil => simp [constructsDefs]
  | cons d rest ih => obtain ⟨f, t, e⟩ := d; have := Proofs.CompilerCount.pos e; simp [constructsDefs]; omega

theorem codesBnd_append {n : Nat} {a b : List code} (ha : CodesBnd n a) (hb : CodesBnd n b) : CodesBnd n (a ++ b) := by
  intro c hc; rcases List.mem_append.1 hc with h | h; exacts [ha c h, hb c h]

mutual
theorem cc_bnd (e : expr) (locals captured : List String) (codes : List code) (n : Nat)
    (hc : captured.length ≤ n) (he : constructs e ≤ n) (hn : n < 2 ^ 61) (hcodes : CodesBnd n codes) :
    Bnd n (cc locals captured codes e).1 ∧ dep (cc locals captured codes e).1 ≤ constructs e ∧
      CodesBnd n (cc locals captured codes e).2 := by
  match e with
  | .Nat _ => simp [cc, Bnd, dep, hcodes]
  | .Bool _ => simp [cc, Bnd, dep, hcodes]
  | .Unit => simp [cc, Bnd, dep, hcodes]
  | .Var x =>
    simp only [cc]
    have hv := var_ref_bnd (locals := locals) hc hn x
    refine ⟨?_, ?_, hcodes⟩
    · revert hv; unfold Closure.var_ref; split_ifs
      · intro _; trivial
      · split
        · intro hv; exact hv _ rfl
        · intro _; trivial
    · unfold Closure.var_ref; split_ifs
      · simp [dep]
      · split <;> simp [dep]
  | .Binop op a b =>
    simp only [constructs] at he
    have ra := cc_bnd a locals captured codes n hc (by omega) hn hcodes
    have rb := cc_bnd b locals captured _ n hc (by omega) hn ra.2.2
    simp only [cc, constructs]
    refine ⟨⟨ra.1, rb.1⟩, ?_, rb.2.2⟩
    cases op <;> simp only [dep] <;> omega
  | .App a b =>
    simp only [constructs] at he
    have ra := cc_bnd a locals captured codes n hc (by omega) hn hcodes
    have rb := cc_bnd b locals captured _ n hc (by omega) hn ra.2.2
    simp only [cc, constructs, dep]; exact ⟨⟨ra.1, rb.1⟩, by omega, rb.2.2⟩
  | .Not a =>
    simp only [constructs] at he
    have ra := cc_bnd a locals captured codes n hc (by omega) hn hcodes
    simp only [cc, constructs, dep]; exact ⟨ra.1, by omega, ra.2.2⟩
  | .Let x _ a b =>
    simp only [constructs] at he
    have ra := cc_bnd a locals captured codes n hc (by omega) hn hcodes
    have rb := cc_bnd b (x :: locals) captured _ n hc (by omega) hn ra.2.2
    simp only [cc, constructs, dep]; exact ⟨⟨ra.1, rb.1⟩, by omega, rb.2.2⟩
  | .If c a b =>
    simp only [constructs] at he
    have rc := cc_bnd c locals captured codes n hc (by omega) hn hcodes
    have ra := cc_bnd a locals captured _ n hc (by omega) hn rc.2.2
    have rb := cc_bnd b locals captured _ n hc (by omega) hn ra.2.2
    simp only [cc, constructs, dep]; exact ⟨⟨rc.1, ra.1, rb.1⟩, by omega, rb.2.2⟩
  | .Fun x _ b =>
    simp only [constructs] at he
    have hcap := (length_remove x (Closure.fv b)).trans (fv_len b)
    have rb := cc_bnd b [x] (Closure.remove x (Closure.fv b)) codes n (by omega) (by omega) hn hcodes
    simp only [cc, constructs, dep, Bnd]
    refine ⟨⟨by simp; omega, caps_bnd hc hn _⟩, by omega, codesBnd_append rb.2.2 ?_⟩
    intro c hm; simp at hm; subst hm; exact ⟨rb.1, by simp only; omega⟩
  | .Letrec defs b =>
    simp only [constructs] at he
    have := defs_le defs
    have rd := cc_defs_bnd defs (Closure.def_names defs ++ locals) captured codes n hc (by omega) hn hcodes
    have rb := cc_bnd b (Closure.def_names defs ++ locals) captured _ n hc (by omega) hn rd.2
    simp only [cc, constructs, dep, Bnd]
    rw [length_cc_defs]
    exact ⟨⟨by omega, rd.1, rb.1⟩, by omega, rb.2.2⟩

theorem cc_defs_bnd (defs : List (String × ty × expr)) (locals captured : List String) (codes : List code) (n : Nat)
    (hc : captured.length ≤ n) (he : constructsDefs defs ≤ n) (hn : n < 2 ^ 61) (hcodes : CodesBnd n codes) :
    (∀ d ∈ (cc_defs locals captured codes defs).1, d.2.2.length < n ∧ CapsBnd n d.2.2) ∧
      CodesBnd n (cc_defs locals captured codes defs).2 := by
  match defs with
  | [] => simp [cc_defs, hcodes]
  | (f, u, d) :: rest =>
    simp only [constructsDefs] at he
    have := Proofs.CompilerCount.pos d
    cases d with
    | Fun x a b =>
      simp only [constructs] at this he
      have hcap := (length_remove x (Closure.fv b)).trans (fv_len b)
      have rb := cc_bnd b [x] (Closure.remove x (Closure.fv b)) codes n (by omega) (by omega) hn hcodes
      have rr := cc_defs_bnd rest locals captured
        ((cc [x] (Closure.remove x (Closure.fv b)) codes b).2 ++ [(x, (cc [x] (Closure.remove x (Closure.fv b)) codes b).1)])
        n hc (by omega) hn (codesBnd_append rb.2.2 (by
        intro c hm; rw [List.mem_singleton] at hm; subst hm; exact ⟨rb.1, by simp only; omega⟩))
      simp only [cc_defs]
      refine ⟨fun d hd => ?_, rr.2⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨by simp; omega, caps_bnd hc hn _⟩
      · exact rr.1 d hd
    | _ =>
      have rr := cc_defs_bnd rest locals captured codes n hc (by omega) hn hcodes
      simp only [cc_defs]
      refine ⟨fun d hd => ?_, rr.2⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨by simp; omega, by intro c hc; simp at hc⟩
      · exact rr.1 d hd
end

/-! ## The compiler's depth, slots -/

theorem max_toInt (a b : ML.int) : (ML.max a b).toInt = max a.toInt b.toInt := by
  unfold ML.max
  split_ifs with h <;> rw [ge_iff_le, ML.int.le_def] at h <;> omega

/-- The compiler's `depth` is `dep` (no wrap-around below 2^60). -/
theorem depth_eq : ∀ (c : cexpr), dep c < 2 ^ 60 → (Codegen.depth c).toInt = dep c
  | .CNat _, _ | .CBool _, _ | .CUnit, _ | .CVar _, _ | .CEnv _, _ | .CClo _ _, _ => by
    simp [Codegen.depth, dep]; decide
  | .CBinop op a b, h => by
    cases op
    all_goals first
      | (simp only [dep] at h
         simp only [Codegen.depth, dep, max_toInt, depth_eq a (by omega), depth_eq b (by omega)]
         push_cast; omega)
      | (simp only [dep] at h
         simp only [Codegen.depth, dep, max_toInt, depth_eq a (by omega)]
         rw [Proofs.CompilerCount.add_fits _ _ 1 (dep b) Proofs.CompilerCount.one_toInt (depth_eq b (by omega))
           (by omega)]
         push_cast; omega)
  | .CLet _ a b, h | .CApp a b, h => by
    simp only [dep] at h
    simp only [Codegen.depth, dep, max_toInt, depth_eq a (by omega)]
    rw [Proofs.CompilerCount.add_fits _ _ 1 (dep b) Proofs.CompilerCount.one_toInt (depth_eq b (by omega)) (by omega)]
    push_cast; omega
  | .CNot a, h => by simp only [dep] at h; simp only [Codegen.depth, dep, depth_eq a h]
  | .CIf c a b, h => by
    simp only [dep] at h
    simp only [Codegen.depth, dep, max_toInt, depth_eq c (by omega), depth_eq a (by omega), depth_eq b (by omega)]
    push_cast; omega
  | .CLetrec defs b, h => by
    simp only [dep] at h
    simp only [Codegen.depth, dep]
    rw [Proofs.CompilerCount.add_fits _ _ defs.length (dep b) (length_toInt _ (by omega)) (depth_eq b (by omega))
      (by omega)]
    push_cast; ring

/-- A slot is an index into the names. -/
theorem slot_bnd {x : String} {names : List (Option String)} {i : ML.int} (hl : names.length < 2 ^ 61)
    (h : Codegen.slot x names = some i) : 0 ≤ i.toInt ∧ i.toInt < names.length := by
  induction names generalizing i with
  | nil => simp [Codegen.slot] at h
  | cons o rest ih =>
    rw [Codegen.slot.eq_2] at h
    split_ifs at h
    · cases h; rw [show ML.int.toInt 0 = 0 by decide]; simp
    · cases hr : Codegen.slot x rest with
      | none => rw [hr] at h; cases h
      | some j =>
        rw [hr] at h; cases h
        simp only [List.length_cons] at hl ⊢
        obtain ⟨h1, h2⟩ := ih (by omega) hr
        rw [ML.int.toInt_add_one _ (by omega)]; omega

end Proofs.CompilerBound

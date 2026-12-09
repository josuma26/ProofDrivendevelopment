import Proofs.CompilerCount
/-!
# Proofs: compiler — closure conversion keeps every variable in scope; C2
-/
open PDD ml.josc Syntax Spec.Compiler Closure

namespace Proofs.CompilerScope

/-! ## Lists of names -/

theorem mem_iff (x : String) (xs : List String) : ML.List.mem x xs = true ↔ x ∈ xs := by
  simp [ML.List.mem]

theorem mem_add (x y : String) (xs : List String) : x ∈ Closure.add y xs ↔ x ∈ xs ∨ x = y := by
  unfold Closure.add; split_ifs with h
  · rw [mem_iff] at h; constructor
    · exact Or.inl
    · rintro (h' | rfl); exacts [h', h]
  · simp

theorem mem_union (x : String) (xs ys : List String) : x ∈ Closure.union xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  unfold Closure.union
  induction ys generalizing xs with
  | nil => simp
  | cons y rest ih =>
    simp only [List.foldl_cons]
    rw [ih, mem_add]; simp only [List.mem_cons]; tauto

theorem mem_remove (x y : String) (xs : List String) : x ∈ Closure.remove y xs ↔ x ∈ xs ∧ x ≠ y := by
  simp [Closure.remove]

theorem mem_remove_all (x : String) (bound xs : List String) :
    x ∈ Closure.remove_all bound xs ↔ x ∈ xs ∧ x ∉ bound := by
  induction bound generalizing xs with
  | nil => simp [Closure.remove_all]
  | cons b rest ih => simp only [Closure.remove_all, ih, mem_remove, List.mem_cons]; tauto

theorem def_names_eq (defs : List (String × ty × expr)) : Closure.def_names defs = defs.map (·.1) := by
  induction defs with
  | nil => rfl
  | cons d rest ih => obtain ⟨f, t, e⟩ := d; simp [Closure.def_names, ih]

theorem mem_fv_defs (x : String) (defs : List (String × ty × expr)) :
    x ∈ Closure.fv_defs defs ↔ ∃ d ∈ defs, x ∈ Closure.fv d.2.2 := by
  induction defs with
  | nil => simp [Closure.fv_defs]
  | cons d rest ih =>
    obtain ⟨f, t, e⟩ := d
    simp only [Closure.fv_defs, mem_union, ih, List.mem_cons, exists_eq_or_imp]

theorem mem_names_lookup {Γ : List (String × ty)} {x : String} :
    x ∈ Γ.map (·.1) ↔ ∃ t, Γ.lookup x = some t := by
  induction Γ with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨y, u⟩ := p
    rw [Proofs.Compiler.lookup_cons]
    by_cases h : x = y
    · subst h; simp
    · simp [h, ih]

/-- The free variables of a typed expression are typed. -/
theorem fv_typed {Γ : List (String × ty)} {e : expr} {t : ty} (h : HasType Γ e t) :
    ∀ x ∈ Closure.fv e, x ∈ Γ.map (·.1) := by
  induction h with
  | nat => simp [Closure.fv]
  | bool => simp [Closure.fv]
  | unit => simp [Closure.fv]
  | var hx => intro x hm; simp [Closure.fv] at hm; subst hm; exact mem_names_lookup.2 ⟨_, hx⟩
  | arith _ _ _ iha ihb | cmp _ _ _ iha ihb | logic _ _ _ iha ihb | eq _ _ _ _ iha ihb | app _ _ iha ihb =>
    intro x hm; simp only [Closure.fv, mem_union] at hm; rcases hm with hm | hm; exacts [iha x hm, ihb x hm]
  | not _ ih => intro x hm; exact ih x hm
  | let_ _ _ iha ihb =>
    intro x hm; simp only [Closure.fv, mem_union, mem_remove] at hm
    rcases hm with hm | ⟨hm, hne⟩
    · exact iha x hm
    · have := ihb x hm; simp at this; rcases this with h | h; exacts [absurd h hne, by simpa using h]
  | if_ _ _ _ ihc iha ihb =>
    intro x hm; simp only [Closure.fv, mem_union] at hm
    rcases hm with (hm | hm) | hm; exacts [ihc x hm, iha x hm, ihb x hm]
  | fun_ _ ih =>
    intro x hm; simp only [Closure.fv, mem_remove] at hm
    have := ih x hm.1; simp at this; rcases this with h | h; exacts [absurd h hm.2, by simpa using h]
  | @letrec Γ defs b t _ _ _ _ ihd ihb =>
    intro x hm
    simp only [Closure.fv, mem_remove_all, mem_union, mem_fv_defs, def_names_eq] at hm
    obtain ⟨hm, hnot⟩ := hm
    have key : x ∈ (bindDefs defs Γ).map (·.1) → x ∈ Γ.map (·.1) := by
      intro h; simp only [bindDefs, List.map_append, List.map_map, List.mem_append] at h
      rcases h with h | h
      · exact absurd (by simpa using h) hnot
      · exact h
    rcases hm with ⟨d, hd, hx⟩ | hm
    · exact key (ihd d hd x hx)
    · exact key (ihb x hm)

/-! ## How many codes closure conversion makes -/

mutual
/-- The number of `fun`s of an expression. -/
def funs : expr → Nat
  | .Nat _ | .Bool _ | .Unit | .Var _ => 0
  | .Binop _ a b | .Let _ _ a b | .App a b => funs a + funs b
  | .Not a => funs a
  | .If c a b => funs c + funs a + funs b
  | .Fun _ _ b => 1 + funs b
  | .Letrec defs b => funsDefs defs + funs b
def funsDefs : List (String × ty × expr) → Nat
  | [] => 0
  | (_, _, d) :: rest => funs d + funsDefs rest
end

mutual
theorem funs_le (e : expr) : funs e ≤ constructs e := by
  match e with
  | .Nat _ | .Bool _ | .Unit | .Var _ => simp [funs, constructs]
  | .Binop _ a b | .Let _ _ a b | .App a b =>
    have := funs_le a; have := funs_le b; simp only [funs, constructs]; omega
  | .Not a => have := funs_le a; simp only [funs, constructs]; omega
  | .If c a b => have := funs_le c; have := funs_le a; have := funs_le b; simp only [funs, constructs]; omega
  | .Fun _ _ b => have := funs_le b; simp only [funs, constructs]; omega
  | .Letrec defs b => have := funsDefs_le defs; have := funs_le b; simp only [funs, constructs]; omega
theorem funsDefs_le (defs : List (String × ty × expr)) : funsDefs defs ≤ constructsDefs defs := by
  match defs with
  | [] => simp [funsDefs, constructsDefs]
  | (_, _, d) :: rest => have := funs_le d; have := funsDefs_le rest; simp only [funsDefs, constructsDefs]; omega
end

/-- Closure conversion only adds codes after the ones it is given, at most one per `fun`. -/
abbrev Grows (codes out : List code) (k : Nat) : Prop := ∃ new, out = codes ++ new ∧ new.length ≤ k

theorem grows_trans {a b c : List code} {k l : Nat} (h1 : Grows a b k) (h2 : Grows b c l) : Grows a c (k + l) := by
  obtain ⟨n1, rfl, h1⟩ := h1; obtain ⟨n2, rfl, h2⟩ := h2
  exact ⟨n1 ++ n2, by simp, by simp; omega⟩

theorem grows_refl (a : List code) : Grows a a 0 := ⟨[], by simp, by simp⟩

theorem grows_mono {a b : List code} {k l : Nat} (h : Grows a b k) (hl : k ≤ l) : Grows a b l := by
  obtain ⟨n, rfl, h⟩ := h; exact ⟨n, rfl, by omega⟩

mutual
theorem cc_grows (locals captured : List String) (codes : List code) (e : expr) :
    Grows codes (cc locals captured codes e).2 (funs e) := by
  match e with
  | .Nat _ | .Bool _ | .Unit | .Var _ => simpa [cc, funs] using grows_refl codes
  | .Binop _ a b | .App a b =>
    simp only [cc, funs]
    exact grows_trans (cc_grows _ _ _ a) (cc_grows _ _ _ b)
  | .Let _ _ a b =>
    simp only [cc, funs]
    exact grows_trans (cc_grows _ _ _ a) (cc_grows _ _ _ b)
  | .Not a => simp only [cc, funs]; exact cc_grows _ _ _ a
  | .If c a b =>
    simp only [cc, funs]
    exact grows_trans (grows_trans (cc_grows _ _ _ c) (cc_grows _ _ _ a)) (cc_grows _ _ _ b)
  | .Fun x _ b =>
    simp only [cc, funs]
    obtain ⟨n, h1, h2⟩ := cc_grows [x] (Closure.remove x (Closure.fv b)) codes b
    exact ⟨n ++ [(x, (cc [x] (Closure.remove x (Closure.fv b)) codes b).1)], by rw [h1]; simp, by simp; omega⟩
  | .Letrec defs b =>
    simp only [cc, funs]
    exact grows_trans (cc_defs_grows _ _ _ defs) (cc_grows _ _ _ b)
theorem cc_defs_grows (locals captured : List String) (codes : List code) (defs : List (String × ty × expr)) :
    Grows codes (cc_defs locals captured codes defs).2 (funsDefs defs) := by
  match defs with
  | [] => simpa [cc_defs, funsDefs] using grows_refl codes
  | (_, _, d) :: rest =>
    cases d with
    | Fun x a b =>
      simp only [cc_defs, funsDefs]
      obtain ⟨n, h1, h2⟩ := cc_grows [x] (Closure.remove x (Closure.fv b)) codes b
      have g1 : Grows codes ((cc [x] (Closure.remove x (Closure.fv b)) codes b).2 ++ [(x, (cc [x] (Closure.remove x (Closure.fv b)) codes b).1)]) (funs (.Fun x a b)) :=
        ⟨n ++ [(x, (cc [x] (Closure.remove x (Closure.fv b)) codes b).1)], by rw [h1]; simp, by simp [funs]; omega⟩
      exact grows_trans g1 (cc_defs_grows _ _ _ rest)
    | _ =>
      simp only [cc_defs, funsDefs]
      exact grows_mono (cc_defs_grows _ _ _ rest) (by omega)
end

/-! ## Every variable of the core program is in scope -/

/-- Captured values: local variables in scope, or values of the current closure (inside a code). -/
def CapsOk (L : List String) (env : Bool) (caps : List cexpr) : Prop :=
  ∀ c ∈ caps, (∃ x, c = .CVar x ∧ x ∈ L) ∨ (∃ i, c = .CEnv i ∧ env = true)

/-- Every variable is local (in `L`), and closure values are read only inside a code (`env`);
letrec codes have non-negative numbers. -/
def Scoped (L : List String) (env : Bool) : cexpr → Prop
  | .CNat _ | .CBool _ | .CUnit => True
  | .CVar x => x ∈ L
  | .CEnv _ => env = true
  | .CBinop _ a b => Scoped L env a ∧ Scoped L env b
  | .CApp a b => Scoped L env a ∧ Scoped L env b
  | .CNot a => Scoped L env a
  | .CLet x a b => Scoped L env a ∧ Scoped (x :: L) env b
  | .CIf c a b => Scoped L env c ∧ Scoped L env a ∧ Scoped L env b
  | .CClo _ caps => CapsOk L env caps
  | .CLetrec defs b => (∀ d ∈ defs, 0 ≤ d.2.1.toInt ∧ CapsOk (defs.map (·.1) ++ L) env d.2.2) ∧
      Scoped (defs.map (·.1) ++ L) env b

/-- Every code's body is scoped: its argument is its only local, it may read its closure. -/
def CodesOk (codes : List code) : Prop := ∀ c ∈ codes, Scoped [c.1] true c.2

theorem capsOk_mono {L : List String} {e1 e2 : Bool} {caps : List cexpr} (h : CapsOk L e1 caps)
    (he : e1 = true → e2 = true) : CapsOk L e2 caps := by
  intro c hc; rcases h c hc with h | ⟨i, hi, he1⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, hi, he he1⟩

theorem scoped_mono : ∀ (c : cexpr) {L : List String} {e1 e2 : Bool}, Scoped L e1 c →
    (e1 = true → e2 = true) → Scoped L e2 c
  | .CNat _, _, _, _, h, _ | .CBool _, _, _, _, h, _ | .CUnit, _, _, _, h, _ | .CVar _, _, _, _, h, _ => h
  | .CEnv _, _, _, _, h, he => he h
  | .CBinop _ a b, _, _, _, h, he => ⟨scoped_mono a h.1 he, scoped_mono b h.2 he⟩
  | .CApp a b, _, _, _, h, he => ⟨scoped_mono a h.1 he, scoped_mono b h.2 he⟩
  | .CNot a, _, _, _, h, he => scoped_mono a h he
  | .CLet _ a b, _, _, _, h, he => ⟨scoped_mono a h.1 he, scoped_mono b h.2 he⟩
  | .CIf c a b, _, _, _, h, he => ⟨scoped_mono c h.1 he, scoped_mono a h.2.1 he, scoped_mono b h.2.2 he⟩
  | .CClo _ _, _, _, _, h, he => capsOk_mono h he
  | .CLetrec _ b, _, _, _, h, he =>
    ⟨fun d hd => ⟨(h.1 d hd).1, capsOk_mono (h.1 d hd).2 he⟩, scoped_mono b h.2 he⟩

theorem index_of_some {x : String} {xs : List String} (h : x ∈ xs) : ∃ i, Closure.index_of x xs = some i := by
  induction xs with
  | nil => simp at h
  | cons y rest ih =>
    unfold Closure.index_of
    by_cases hy : y = x
    · subst hy; exact ⟨0, by simp⟩
    · have hb : (y == x) = false := by simpa using hy
      rw [if_neg (by simp [hb])]
      rcases List.mem_cons.1 h with h | h
      · exact absurd h.symm hy
      · obtain ⟨i, hi⟩ := ih h; exact ⟨i + 1, by rw [hi]⟩

theorem var_ref_ok {locals captured : List String} {x : String} (h : x ∈ locals ∨ x ∈ captured) :
    (Closure.var_ref locals captured x = .CVar x ∧ x ∈ locals) ∨
    (∃ i, Closure.var_ref locals captured x = .CEnv i ∧ (!captured.isEmpty) = true) := by
  unfold Closure.var_ref
  by_cases hl : x ∈ locals
  · left; rw [if_pos ((mem_iff _ _).2 hl)]; exact ⟨rfl, hl⟩
  · rw [if_neg (by rw [mem_iff]; exact hl)]
    have hc := h.resolve_left hl
    obtain ⟨i, hi⟩ := index_of_some hc
    right; refine ⟨i, by rw [hi], ?_⟩
    cases captured with
    | nil => simp at hc
    | cons _ _ => rfl

theorem caps_ok {locals captured caps : List String} (h : ∀ x ∈ caps, x ∈ locals ∨ x ∈ captured) :
    CapsOk locals (!captured.isEmpty) (caps.map (Closure.var_ref locals captured)) := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
  rcases var_ref_ok (h x hx) with ⟨h1, h2⟩ | ⟨i, h1, h2⟩
  · exact Or.inl ⟨x, h1, h2⟩
  · exact Or.inr ⟨i, h1, h2⟩

theorem length_toInt {α} (l : List α) (h : l.length < 2 ^ 62) : (ML.List.length l).toInt = l.length := by
  unfold ML.List.length
  exact ML.int.toInt_ofInt_of_fits _ (by omega)

/-- A `fun`'s code and closure: scoped, given its body is. -/
theorem fun_scoped {x : String} {a : ty} {b : expr} {locals captured : List String} {codes : List code}
    (hfv : ∀ y ∈ Closure.fv (.Fun x a b), y ∈ locals ∨ y ∈ captured)
    (hlen : codes.length + funs (.Fun x a b) < 2 ^ 62)
    (hb : Scoped [x] (!(Closure.remove x (Closure.fv b)).isEmpty)
        (cc [x] (Closure.remove x (Closure.fv b)) codes b).1 ∧
      CodesOk (cc [x] (Closure.remove x (Closure.fv b)) codes b).2) :
    CapsOk locals (!captured.isEmpty) ((Closure.remove x (Closure.fv b)).map (Closure.var_ref locals captured)) ∧
    0 ≤ (ML.List.length (cc [x] (Closure.remove x (Closure.fv b)) codes b).2).toInt ∧
    CodesOk ((cc [x] (Closure.remove x (Closure.fv b)) codes b).2 ++
      [(x, (cc [x] (Closure.remove x (Closure.fv b)) codes b).1)]) := by
  refine ⟨caps_ok (fun y hy => hfv y (by simpa [Closure.fv] using hy)), ?_, ?_⟩
  · obtain ⟨n, h1, h2⟩ := cc_grows [x] (Closure.remove x (Closure.fv b)) codes b
    simp only [funs] at hlen
    rw [length_toInt _ (by rw [h1]; simp; omega)]; omega
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hb.2 c hc
    · simp at hc; subst hc; exact scoped_mono _ hb.1 (fun _ => rfl)

/-! Inversions of the typing rules. -/

theorem inv_bin {Γ op a b t} (h : HasType Γ (.Binop op a b) t) : ∃ ta tb, HasType Γ a ta ∧ HasType Γ b tb := by
  cases h <;> exact ⟨_, _, by assumption, by assumption⟩

theorem sub_fv {x : String} {xs ys : List String} {locals captured : List String}
    (h : ∀ y ∈ Closure.union xs ys, y ∈ locals ∨ y ∈ captured) :
    (∀ y ∈ xs, y ∈ locals ∨ y ∈ captured) ∧ (∀ y ∈ ys, y ∈ locals ∨ y ∈ captured) :=
  ⟨fun y hy => h y ((mem_union _ _ _).2 (Or.inl hy)), fun y hy => h y ((mem_union _ _ _).2 (Or.inr hy))⟩

mutual
theorem cc_scoped (e : expr) (Γ : List (String × ty)) (t : ty) (locals captured : List String) (codes : List code)
    (h : HasType Γ e t) (hfv : ∀ y ∈ Closure.fv e, y ∈ locals ∨ y ∈ captured)
    (hlen : codes.length + funs e < 2 ^ 62) (hcodes : CodesOk codes) :
    Scoped locals (!captured.isEmpty) (cc locals captured codes e).1 ∧ CodesOk (cc locals captured codes e).2 := by
  match e with
  | .Nat _ | .Bool _ | .Unit => exact ⟨trivial, hcodes⟩
  | .Var x =>
    refine ⟨?_, hcodes⟩
    simp only [cc]
    rcases var_ref_ok (hfv x (by simp [Closure.fv])) with ⟨h1, h2⟩ | ⟨i, h1, h2⟩ <;> rw [h1]
    · exact h2
    · exact h2
  | .Binop op a b =>
    obtain ⟨ta, tb, ha, hb⟩ := inv_bin h
    simp only [Closure.fv] at hfv; obtain ⟨fa, fb⟩ := sub_fv (x := "") hfv
    simp only [funs] at hlen
    obtain ⟨n1, e1, l1⟩ := cc_grows locals captured codes a
    have ra := cc_scoped a Γ ta locals captured codes ha fa (by omega) hcodes
    have rb := cc_scoped b Γ tb locals captured _ hb fb (by rw [e1]; simp; omega) ra.2
    simp only [cc]; exact ⟨⟨ra.1, rb.1⟩, rb.2⟩
  | .App f a =>
    have ⟨ta, hf, ha⟩ : ∃ ta, HasType Γ f (.TFun ta t) ∧ HasType Γ a ta := by cases h; exact ⟨_, by assumption, by assumption⟩
    simp only [Closure.fv] at hfv; obtain ⟨ff, fa⟩ := sub_fv (x := "") hfv
    simp only [funs] at hlen
    obtain ⟨n1, e1, l1⟩ := cc_grows locals captured codes f
    have rf := cc_scoped f Γ _ locals captured codes hf ff (by omega) hcodes
    have ra := cc_scoped a Γ ta locals captured _ ha fa (by rw [e1]; simp; omega) rf.2
    simp only [cc]; exact ⟨⟨rf.1, ra.1⟩, ra.2⟩
  | .Not a =>
    have ha : HasType Γ a .TBool := by cases h; assumption
    simp only [funs] at hlen
    have ra := cc_scoped a Γ _ locals captured codes ha (by simpa [Closure.fv] using hfv) hlen hcodes
    simp only [cc]; exact ⟨ra.1, ra.2⟩
  | .Let x u a b =>
    have ⟨ha, hb⟩ : HasType Γ a u ∧ HasType ((x, u) :: Γ) b t := by cases h; exact ⟨by assumption, by assumption⟩
    simp only [Closure.fv] at hfv; obtain ⟨fa, fb⟩ := sub_fv (x := "") hfv
    simp only [funs] at hlen
    obtain ⟨n1, e1, l1⟩ := cc_grows locals captured codes a
    have ra := cc_scoped a Γ _ locals captured codes ha fa (by omega) hcodes
    have rb := cc_scoped b _ _ (x :: locals) captured _ hb (fun y hy => by
        by_cases hyx : y = x
        · exact Or.inl (by simp [hyx])
        · rcases fb y ((mem_remove _ _ _).2 ⟨hy, hyx⟩) with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h)
      (by rw [e1]; simp; omega) ra.2
    simp only [cc]; exact ⟨⟨ra.1, rb.1⟩, rb.2⟩
  | .If c a b =>
    have ⟨hc, ha, hb⟩ : HasType Γ c .TBool ∧ HasType Γ a t ∧ HasType Γ b t := by
      cases h; exact ⟨by assumption, by assumption, by assumption⟩
    simp only [Closure.fv] at hfv; obtain ⟨fca, fb⟩ := sub_fv (x := "") hfv
    obtain ⟨fc, fa⟩ := sub_fv (x := "") fca
    simp only [funs] at hlen
    obtain ⟨n1, e1, l1⟩ := cc_grows locals captured codes c
    obtain ⟨n2, e2, l2⟩ := cc_grows locals captured (cc locals captured codes c).2 a
    have rc := cc_scoped c Γ _ locals captured codes hc fc (by omega) hcodes
    have ra := cc_scoped a Γ _ locals captured _ ha fa (by rw [e1]; simp; omega) rc.2
    have rb := cc_scoped b Γ _ locals captured _ hb fb (by rw [e2, e1]; simp; omega) ra.2
    simp only [cc]; exact ⟨⟨rc.1, ra.1, rb.1⟩, rb.2⟩
  | .Fun x a b =>
    have ⟨t', hb⟩ : ∃ t', HasType ((x, a) :: Γ) b t' := by cases h; exact ⟨_, by assumption⟩
    simp only [funs] at hlen
    have rb := cc_scoped b _ _ [x] (Closure.remove x (Closure.fv b)) codes hb (fun y hy => by
        by_cases hyx : y = x
        · exact Or.inl (by simp [hyx])
        · exact Or.inr ((mem_remove _ _ _).2 ⟨hy, hyx⟩)) (by omega) hcodes
    have r := fun_scoped (a := a) hfv (by simp only [funs]; omega) rb
    simp only [cc]; exact ⟨r.1, r.2.2⟩
  | .Letrec defs b =>
    have ⟨hnd, hfun, hty, hb⟩ : (defs.map (·.1)).Nodup ∧ (∀ d ∈ defs, ∃ x a body, d.2.2 = .Fun x a body) ∧
        (∀ d ∈ defs, HasType (bindDefs defs Γ) d.2.2 d.2.1) ∧ HasType (bindDefs defs Γ) b t := by
      cases h; exact ⟨by assumption, by assumption, by assumption, by assumption⟩
    simp only [funs] at hlen
    simp only [Closure.fv, mem_remove_all, def_names_eq] at hfv
    have hin : ∀ y, y ∈ Closure.fv_defs defs ∨ y ∈ Closure.fv b →
        y ∈ Closure.def_names defs ++ locals ∨ y ∈ captured := by
      intro y hy
      by_cases hn : y ∈ defs.map (·.1)
      · exact Or.inl (List.mem_append_left _ (by rw [def_names_eq]; exact hn))
      · rcases hfv y ⟨(mem_union _ _ _).2 hy, hn⟩ with h | h
        · exact Or.inl (List.mem_append_right _ h)
        · exact Or.inr h
    obtain ⟨n1, e1, l1⟩ := cc_defs_grows (Closure.def_names defs ++ locals) captured codes defs
    have rd := cc_defs_scoped defs _ (Closure.def_names defs ++ locals) captured codes hfun hty
      (fun d hd y hy => hin y (Or.inl ((mem_fv_defs _ _).2 ⟨d, hd, hy⟩))) (by omega) hcodes
    have rb := cc_scoped b _ _ (Closure.def_names defs ++ locals) captured _ hb
      (fun y hy => hin y (Or.inr hy)) (by rw [e1]; simp; omega) rd.2.2
    simp only [cc]
    refine ⟨⟨fun d hd => ?_, ?_⟩, rb.2⟩
    · have := rd.2.1 d hd; rw [rd.1, ← def_names_eq]; exact this
    · rw [rd.1, ← def_names_eq]; exact rb.1

theorem cc_defs_scoped (defs : List (String × ty × expr)) (Γ : List (String × ty)) (locals captured : List String)
    (codes : List code) (hfun : ∀ d ∈ defs, ∃ x a body, d.2.2 = .Fun x a body)
    (hty : ∀ d ∈ defs, HasType Γ d.2.2 d.2.1)
    (hfv : ∀ d ∈ defs, ∀ y ∈ Closure.fv d.2.2, y ∈ locals ∨ y ∈ captured)
    (hlen : codes.length + funsDefs defs < 2 ^ 62) (hcodes : CodesOk codes) :
    (cc_defs locals captured codes defs).1.map (·.1) = defs.map (·.1) ∧
    (∀ d ∈ (cc_defs locals captured codes defs).1, 0 ≤ d.2.1.toInt ∧ CapsOk locals (!captured.isEmpty) d.2.2) ∧
    CodesOk (cc_defs locals captured codes defs).2 := by
  match defs with
  | [] => simp only [cc_defs]; exact ⟨rfl, by simp, hcodes⟩
  | (f, u, e0) :: rest =>
    have hm : (f, u, e0) ∈ (f, u, e0) :: rest := List.mem_cons_self ..
    have hrest : ∀ {P : String × ty × expr → Prop}, (∀ d ∈ (f, u, e0) :: rest, P d) → ∀ d ∈ rest, P d :=
      fun h d hd => h d (List.mem_cons_of_mem _ hd)
    obtain ⟨x, a, b, hd⟩ := hfun _ hm
    simp only at hd; subst hd
    have ⟨t', hb⟩ : ∃ t', HasType ((x, a) :: Γ) b t' := by
      have := hty _ hm; simp only at this; cases this; exact ⟨_, by assumption⟩
    simp only [funsDefs, funs] at hlen
    have rb := cc_scoped b _ _ [x] (Closure.remove x (Closure.fv b)) codes hb (fun y hy => by
        by_cases hyx : y = x
        · exact Or.inl (by simp [hyx])
        · exact Or.inr ((mem_remove _ _ _).2 ⟨hy, hyx⟩)) (by omega) hcodes
    have r := fun_scoped (a := a) (hfv _ hm) (by simp only [funs]; omega) rb
    obtain ⟨n1, e1, l1⟩ := cc_grows [x] (Closure.remove x (Closure.fv b)) codes b
    have rr := cc_defs_scoped rest Γ locals captured _ (hrest hfun) (hrest hty) (hrest hfv)
      (by rw [e1]; simp; omega) r.2.2
    simp only [cc_defs]
    refine ⟨by simp [rr.1], fun d hd => ?_, rr.2.2⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨r.2.1, r.1⟩
    · exact rr.2.1 d hd
end

/-! ## Code generation succeeds on scoped core code -/

/-- Every local variable has a stack slot. -/
def SlotsOk (L : List String) (names : List (Option String)) : Prop := ∀ x ∈ L, (Codegen.slot x names).isSome

theorem slot_cons_isSome (x : String) (o : Option String) (names : List (Option String)) :
    (Codegen.slot x (o :: names)).isSome = (o == some x || (Codegen.slot x names).isSome) := by
  rw [Codegen.slot.eq_2]
  by_cases h : o = some x
  · subst h; simp
  · have h1 : (o == some x) = false := by simpa using h
    simp only [h1, Bool.false_or, if_false]
    cases Codegen.slot x names <;> rfl

theorem slots_none {L names} (h : SlotsOk L names) : SlotsOk L (none :: names) := by
  intro x hx; rw [slot_cons_isSome]; simp [h x hx]

theorem slots_some {L names} (h : SlotsOk L names) (x : String) : SlotsOk (x :: L) (some x :: names) := by
  intro y hy; rw [slot_cons_isSome]
  rcases List.mem_cons.1 hy with rfl | hy
  · simp
  · simp [h y hy]

theorem slot_pre (x : String) (pre names : List (Option String)) (h : (Codegen.slot x names).isSome ∨ some x ∈ pre) :
    (Codegen.slot x (pre ++ names)).isSome := by
  induction pre with
  | nil => simpa using h
  | cons o rest ih =>
    rw [List.cons_append, slot_cons_isSome]
    rcases h with h | h
    · simp [ih (Or.inl h)]
    · rcases List.mem_cons.1 h with rfl | h
      · simp
      · simp [ih (Or.inr h)]

theorem bind_names_eq (defs : List (String × ML.int × List cexpr)) (names : List (Option String)) :
    Codegen.bind_names defs names = (defs.map (fun d => some d.1)).reverse ++ names := by
  induction defs generalizing names with
  | nil => rfl
  | cons d rest ih => obtain ⟨f, k, caps⟩ := d; simp [Codegen.bind_names, ih]

theorem slots_bind {L names} (h : SlotsOk L names) (defs : List (String × ML.int × List cexpr)) :
    SlotsOk (defs.map (·.1) ++ L) (Codegen.bind_names defs names) := by
  intro x hx; rw [bind_names_eq]
  rcases List.mem_append.1 hx with hx | hx
  · apply slot_pre; right; simp only [List.mem_reverse, List.mem_map]
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx; exact ⟨d, hd, rfl⟩
  · exact slot_pre _ _ _ (Or.inl (h x hx))

theorem load_ok {L : List String} {env : Bool} {names : List (Option String)} {c : cexpr}
    (hc : (∃ x, c = .CVar x ∧ x ∈ L) ∨ (∃ i, c = .CEnv i ∧ env = true))
    (hs : SlotsOk L names) (he : env = true → names ≠ []) : ∃ r, Codegen.load names c = .Ok r := by
  rcases hc with ⟨x, rfl, hx⟩ | ⟨i, rfl, hi⟩
  · have := hs x hx
    cases hsl : Codegen.slot x names with
    | none => rw [hsl] at this; cases this
    | some i => simp [Codegen.load, hsl]
  · cases names with
    | nil => exact absurd rfl (he hi)
    | cons _ _ => exact ⟨_, rfl⟩

theorem store_caps_ok {L : List String} {env : Bool} {names : List (Option String)}
    (hs : SlotsOk L names) (he : env = true → names ≠ []) (addr : List X86.instr) :
    ∀ (caps : List cexpr) (j : ML.int), CapsOk L env caps → ∃ r, Codegen.store_caps names addr j caps = .Ok r
  | [], _, _ => by simp [Codegen.store_caps]
  | c :: rest, j, h => by
    obtain ⟨r1, h1⟩ := load_ok (h c (List.mem_cons_self ..)) hs he
    obtain ⟨r2, h2⟩ := store_caps_ok hs he addr rest (j + 1) (fun c hc => h c (List.mem_cons_of_mem _ hc))
    simp [Codegen.store_caps, h1, h2]

theorem fill_ok {L : List String} {env : Bool} {names : List (Option String)}
    (hs : SlotsOk L names) (he : env = true → names ≠ []) :
    ∀ defs : List (String × ML.int × List cexpr), (∀ d ∈ defs, 0 ≤ d.2.1.toInt ∧ CapsOk L env d.2.2) →
      (∀ d ∈ defs, d.1 ∈ L) → ∃ r, Codegen.fill names defs = .Ok r
  | [], _, _ => by simp [Codegen.fill]
  | (f, k, caps) :: rest, h, hn => by
    have hm : (f, k, caps) ∈ (f, k, caps) :: rest := List.mem_cons_self ..
    have hk := (h _ hm).1
    have hsl := hs f (hn _ hm)
    cases hsf : Codegen.slot f names with
    | none => rw [hsf] at hsl; cases hsl
    | some i =>
      obtain ⟨r1, h1⟩ := store_caps_ok hs he [.Mov (.Reg .RCX) (.Mem .RSP (8 * i))] caps 0 (h _ hm).2
      obtain ⟨r2, h2⟩ := fill_ok hs he rest (fun d hd => h d (List.mem_cons_of_mem _ hd))
        (fun d hd => hn d (List.mem_cons_of_mem _ hd))
      have hk' : ¬ k < 0 := by rw [ML.int.lt_def]; simp only at hk; rw [show ML.int.toInt 0 = 0 by decide]; omega
      simp only [Codegen.fill, hk', if_false, hsf]
      rw [show (8 : ML.int) * i = 8 * i from rfl, h1, h2]; simp

theorem gen_ok : ∀ (c : cexpr) (L : List String) (env : Bool) (names : List (Option String)) (next : ML.int),
    Scoped L env c → SlotsOk L names → (env = true → names ≠ []) → ∃ r, Codegen.gen names next c = .Ok r
  | .CNat _, _, _, _, _, _, _, _ => ⟨_, rfl⟩
  | .CBool _, _, _, _, _, _, _, _ => ⟨_, rfl⟩
  | .CUnit, _, _, _, _, _, _, _ => ⟨_, rfl⟩
  | .CVar x, L, env, names, next, h, hs, he => by
    obtain ⟨r, hr⟩ := load_ok (c := .CVar x) (Or.inl ⟨x, rfl, h⟩) hs he
    simp [Codegen.gen, hr]
  | .CEnv i, L, env, names, next, h, hs, he => by
    obtain ⟨r, hr⟩ := load_ok (L := L) (c := .CEnv i) (Or.inr ⟨i, rfl, h⟩) hs he
    simp [Codegen.gen, hr]
  | .CBinop op a b, L, env, names, next, h, hs, he => by
    have hsn := slots_none hs
    have hen : env = true → none :: names ≠ [] := fun _ => by simp
    cases op
    all_goals first
      | (obtain ⟨⟨ca, n1⟩, ha⟩ := gen_ok a L env names (next + 1) h.1 hs he
         obtain ⟨⟨cb, n2⟩, hb⟩ := gen_ok b L env names n1 h.2 hs he
         simp [Codegen.gen, ha, hb]; done)
      | (obtain ⟨⟨ca, n1⟩, ha⟩ := gen_ok a L env names next h.1 hs he
         obtain ⟨⟨cb, n2⟩, hb⟩ := gen_ok b L env (none :: names) n1 h.2 hsn hen
         simp [Codegen.gen, ha, hb])
  | .CApp a b, L, env, names, next, h, hs, he => by
    obtain ⟨⟨ca, n1⟩, ha⟩ := gen_ok a L env names next h.1 hs he
    obtain ⟨⟨cb, n2⟩, hb⟩ := gen_ok b L env (none :: names) n1 h.2 (slots_none hs) (fun _ => by simp)
    simp [Codegen.gen, ha, hb]
  | .CNot a, L, env, names, next, h, hs, he => by
    obtain ⟨⟨ca, n1⟩, ha⟩ := gen_ok a L env names next h hs he
    simp [Codegen.gen, ha]
  | .CLet x a b, L, env, names, next, h, hs, he => by
    obtain ⟨⟨ca, n1⟩, ha⟩ := gen_ok a L env names next h.1 hs he
    obtain ⟨⟨cb, n2⟩, hb⟩ := gen_ok b (x :: L) env (some x :: names) n1 h.2 (slots_some hs x) (fun _ => by simp)
    simp [Codegen.gen, ha, hb]
  | .CIf c a b, L, env, names, next, h, hs, he => by
    obtain ⟨⟨cc, n1⟩, hc⟩ := gen_ok c L env names (next + 2) h.1 hs he
    obtain ⟨⟨ca, n2⟩, ha⟩ := gen_ok a L env names n1 h.2.1 hs he
    obtain ⟨⟨cb, n3⟩, hb⟩ := gen_ok b L env names n2 h.2.2 hs he
    simp [Codegen.gen, hc, ha, hb]
  | .CClo k caps, L, env, names, next, h, hs, he => by
    obtain ⟨r, hr⟩ := store_caps_ok hs he [.Mov (.Reg .RCX) (.Reg .RSI)] caps 0 h
    simp [Codegen.gen, hr]
  | .CLetrec defs b, L, env, names, next, h, hs, he => by
    have hs2 := slots_bind hs defs
    have he2 : env = true → Codegen.bind_names defs names ≠ [] := fun hen => by
      rw [bind_names_eq]; simp [he hen]
    obtain ⟨cf, hf⟩ := fill_ok hs2 he2 defs h.1 (fun d hd => List.mem_append_left _ (List.mem_map_of_mem hd))
    obtain ⟨⟨cb, n1⟩, hb⟩ := gen_ok b _ env _ next h.2 hs2 he2
    simp [Codegen.gen, hf, hb]

theorem gen_codes_ok : ∀ (codes : List code) (k next : ML.int), CodesOk codes →
    ∃ r, Codegen.gen_codes k next codes = .Ok r
  | [], _, _, _ => by simp [Codegen.gen_codes]
  | (arg, body) :: rest, k, next, h => by
    have hb : Scoped [arg] true body := h _ (List.mem_cons_self ..)
    obtain ⟨⟨cb, n1⟩, h1⟩ := gen_ok body [arg] true [some arg, none] next hb
      (slots_some (fun x hx => by simp at hx) arg) (fun _ => by simp)
    obtain ⟨⟨cr, n2⟩, h2⟩ := gen_codes_ok rest (k + 1) n1 (fun c hc => h c (List.mem_cons_of_mem _ hc))
    simp [Codegen.gen_codes, h1, h2]

/-- A closed well-typed program's core program is scoped. -/
theorem convert_scoped {e : expr} {t : ty} (h : HasType [] e t) (hs : constructs e < 2 ^ 27) :
    Scoped [] false (Closure.convert e).2 ∧ CodesOk (Closure.convert e).1 := by
  have hfv : ∀ y ∈ Closure.fv e, y ∈ ([] : List String) ∨ y ∈ ([] : List String) := by
    intro y hy; have := fv_typed h y hy; simp at this
  have := funs_le e
  have r := cc_scoped e [] t [] [] [] h hfv (by simp; omega) (fun c hc => by simp at hc)
  exact ⟨r.1, r.2⟩

theorem program_ok {e : expr} {t : ty} (h : HasType [] e t) (hs : constructs e < 2 ^ 27) :
    ∃ code, Codegen.program e = .Ok code := by
  obtain ⟨hm, hc⟩ := convert_scoped h hs
  unfold Codegen.program
  obtain ⟨⟨cm, n1⟩, h1⟩ := gen_ok _ [] false [] (Codegen.first_label + ML.List.length (Closure.convert e).1) hm
    (fun x hx => by simp at hx) (fun h => by cases h)
  obtain ⟨⟨cc, n2⟩, h2⟩ := gen_codes_ok _ 0 n1 hc
  simp [h1, h2]

theorem _root_.Spec.Compiler.C2_proof : Spec.Compiler.C2 := by
  intro e t h hb hs
  obtain ⟨code, hp⟩ := program_ok h hs
  have ht := Proofs.Compiler.complete h
  have hsmall := (Proofs.CompilerCount.small_iff e).2 hs
  refine ⟨code, ?_⟩
  unfold Codegen.compile
  simp only [ht, hsmall, if_false]
  cases t <;> simp [isBase] at hb <;> simp [hp, Proofs.CompilerCount.type_code_eq]

end Proofs.CompilerScope





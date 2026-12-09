import Spec.Compiler
/-!
# Proofs: compiler (Joscript), milestone 2: the type checker (T3)   (statements in Spec/Compiler.lean)
-/
open PDD ml.josc Syntax Spec.Compiler

namespace Proofs.Compiler

/-! ## T3: the type checker is the typing rules -/

theorem lookup_eq (x : String) (env : List (String × ty)) : Typecheck.lookup x env = env.lookup x := by
  induction env with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨y, t⟩ := p
    unfold Typecheck.lookup
    by_cases h : x = y
    · subst h; simp [List.lookup]
    · have hb : (x == y) = false := by simpa using h
      simp [List.lookup, hb, ih]

theorem nat_nonneg (n : ML.int) : ¬ (n < (0 : ML.int)) ↔ 0 ≤ n.toInt := by
  rw [ML.int.lt_def, ML.int.toInt_ofNat_of_lt 0 (by decide)]; simp

theorem bind_defs_eq (defs : List (String × ty × expr)) (Γ : List (String × ty)) :
    Typecheck.bind_defs defs Γ = bindDefs defs Γ := by
  induction defs with
  | nil => rfl
  | cons d rest ih => obtain ⟨f, t, e⟩ := d; simp [Typecheck.bind_defs, bindDefs, ih] at *

theorem distinct_iff (defs : List (String × ty × expr)) (seen : List String) :
    Typecheck.distinct_defs defs seen = true ↔ (defs.map (·.1)).Nodup ∧ ∀ f ∈ defs.map (·.1), f ∉ seen := by
  induction defs generalizing seen with
  | nil => simp [Typecheck.distinct_defs]
  | cons d rest ih =>
    obtain ⟨f, t, e⟩ := d
    simp only [Typecheck.distinct_defs, Bool.and_eq_true, Bool.not_eq_true', ih, ML.List.mem]
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, forall_eq_or_imp, List.mem_map]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨fun ⟨a, ha, hf⟩ => h3 f ⟨a, ha, hf⟩ (Or.inl rfl), h2⟩, by simpa using h1, ?_⟩
      rintro g ⟨a, ha, rfl⟩ hg; exact h3 _ ⟨a, ha, rfl⟩ (Or.inr hg)
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨by simpa using h3, h2, ?_⟩
      rintro g ⟨a, ha, rfl⟩ hg
      rcases hg with h | h
      · exact h1 ⟨a, ha, h⟩
      · exact h4 _ ⟨a, ha, rfl⟩ h

theorem is_base_eq (t : ty) : Typecheck.is_base t = isBase t := by cases t <;> rfl

theorem is_fun_iff (e : expr) : Typecheck.is_fun e = true ↔ ∃ x a b, e = .Fun x a b := by
  cases e <;> simp [Typecheck.is_fun]

mutual
theorem sound (Γ : List (String × ty)) (e : expr) (t : ty) (h : Typecheck.type_of Γ e = .Ok t) :
    HasType Γ e t := by
  match e with
  | .Nat n =>
    simp only [Typecheck.type_of] at h; split_ifs at h with hn; cases h
    exact .nat ((nat_nonneg n).1 hn)
  | .Bool b => simp only [Typecheck.type_of] at h; cases h; exact .bool
  | .Unit => simp only [Typecheck.type_of] at h; cases h; exact .unit
  | .Var x =>
    simp only [Typecheck.type_of, lookup_eq] at h
    split at h <;> cases h; exact .var (by assumption)
  | .Binop op a b =>
    simp only [Typecheck.type_of] at h
    cases ha : Typecheck.type_of Γ a <;> cases hb : Typecheck.type_of Γ b <;> simp only [ha, hb] at h <;>
      try (cases h; done)
    rename_i ta tb
    have ha' := sound Γ a ta ha; have hb' := sound Γ b tb hb
    cases op <;> simp only [Typecheck.op_types] at h <;> split_ifs at h with h0 h1 <;> cases h <;>
      simp only [bne_iff_ne, ne_eq, not_not, Bool.not_eq_true', Bool.not_eq_false] at * <;>
      (try subst h0) <;> (try subst h1) <;> first
        | exact .arith (by simp) ha' hb'
        | exact .cmp (by simp) ha' hb'
        | exact .logic (by simp) ha' hb'
        | exact .eq (by simp) (by rw [← is_base_eq]; exact h0) ha' hb'
  | .Not a =>
    simp only [Typecheck.type_of] at h
    cases ha : Typecheck.type_of Γ a <;> simp only [ha] at h <;> try (cases h; done)
    split_ifs at h with h1; cases h
    simp only [bne_iff_ne, ne_eq, not_not] at h1; subst h1; exact .not (sound Γ a _ ha)
  | .Let x t' a b =>
    simp only [Typecheck.type_of] at h
    cases ha : Typecheck.type_of Γ a <;> simp only [ha] at h <;> try (cases h; done)
    split_ifs at h with h1
    simp only [bne_iff_ne, ne_eq, not_not] at h1; subst h1; exact .let_ (sound Γ a _ ha) (sound _ b _ h)
  | .If c a b =>
    simp only [Typecheck.type_of] at h
    cases hc : Typecheck.type_of Γ c <;> cases ha : Typecheck.type_of Γ a <;>
      cases hb : Typecheck.type_of Γ b <;> simp only [hc, ha, hb] at h <;> try (cases h; done)
    split_ifs at h with h1 h2; cases h
    simp only [bne_iff_ne, ne_eq, not_not] at h1 h2; subst h1 h2
    exact .if_ (sound Γ c _ hc) (sound Γ a _ ha) (sound Γ b _ hb)
  | .Fun x a b =>
    simp only [Typecheck.type_of] at h
    cases hb : Typecheck.type_of ((x, a) :: Γ) b <;> simp only [hb] at h <;> try (cases h; done)
    cases h; exact .fun_ (sound _ b _ hb)
  | .App f a =>
    simp only [Typecheck.type_of] at h
    cases hf : Typecheck.type_of Γ f <;> cases ha : Typecheck.type_of Γ a <;> simp only [hf, ha] at h <;>
      try (cases h; done)
    rename_i tf ta
    cases tf <;> simp only at h <;> try (cases h; done)
    split_ifs at h with h1; cases h
    simp only [bne_iff_ne, ne_eq, not_not] at h1; subst h1
    exact .app (sound Γ f _ hf) (sound Γ a _ ha)
  | .Letrec defs b =>
    simp only [Typecheck.type_of] at h
    split_ifs at h with hd
    cases hc : Typecheck.check_defs (Typecheck.bind_defs defs Γ) defs <;> simp only [hc] at h <;>
      try (cases h; done)
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hd
    have hs := sound_defs _ defs hc
    rw [bind_defs_eq] at hs h
    exact .letrec ((distinct_iff defs []).1 hd).1 (fun d hd => (hs d hd).1) (fun d hd => (hs d hd).2)
      (sound _ b _ h)

theorem sound_defs (Γ : List (String × ty)) (defs : List (String × ty × expr))
    (h : Typecheck.check_defs Γ defs = .Ok ()) :
    ∀ d ∈ defs, (∃ x a body, d.2.2 = .Fun x a body) ∧ HasType Γ d.2.2 d.2.1 := by
  match defs with
  | [] => intro d hd; simp at hd
  | (f, t, e) :: rest =>
    simp only [Typecheck.check_defs] at h
    split_ifs at h with hf
    cases he : Typecheck.type_of Γ e <;> simp only [he] at h <;> try (cases h; done)
    split_ifs at h with ht
    simp only [bne_iff_ne, ne_eq, not_not] at ht; subst ht
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hf
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨(is_fun_iff e).1 hf, sound Γ e _ he⟩
    · exact sound_defs Γ rest h d hd
end

theorem complete {Γ : List (String × ty)} {e : expr} {t : ty} (h : HasType Γ e t) :
    Typecheck.type_of Γ e = .Ok t := by
  induction h with
  | nat hn => simp [Typecheck.type_of, (nat_nonneg _).2 hn]
  | bool => rfl
  | unit => rfl
  | var hx => simp [Typecheck.type_of, lookup_eq, hx]
  | arith hop _ _ iha ihb =>
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl | rfl <;> simp [Typecheck.type_of, iha, ihb, Typecheck.op_types]
  | cmp hop _ _ iha ihb =>
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl <;> simp [Typecheck.type_of, iha, ihb, Typecheck.op_types]
  | eq hop hb _ _ iha ihb =>
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl <;> simp [Typecheck.type_of, iha, ihb, Typecheck.op_types, is_base_eq, hb]
  | logic hop _ _ iha ihb =>
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl | rfl <;> simp [Typecheck.type_of, iha, ihb, Typecheck.op_types]
  | not _ ih => simp [Typecheck.type_of, ih]
  | let_ _ _ iha ihb => simp [Typecheck.type_of, iha, ihb]
  | if_ _ _ _ ihc iha ihb => simp [Typecheck.type_of, ihc, iha, ihb]
  | fun_ _ ih => simp [Typecheck.type_of, ih]
  | app _ _ ihf iha => simp [Typecheck.type_of, ihf, iha]
  | @letrec Γ defs b t hnd hfun _ _ ihd ihb =>
    have hc : ∀ ds, (∀ d ∈ ds, d ∈ defs) → Typecheck.check_defs (bindDefs defs Γ) ds = .Ok () := by
      intro ds hsub
      induction ds with
      | nil => rfl
      | cons d rest ih =>
        obtain ⟨f, t', e⟩ := d
        have hm := hsub _ (List.mem_cons_self ..)
        obtain ⟨x, a, body, he⟩ := hfun _ hm
        simp only at he; subst he
        simp [Typecheck.check_defs, Typecheck.is_fun, ihd _ hm,
          ih (fun d hd => hsub d (List.mem_cons_of_mem _ hd))]
    have hd : Typecheck.distinct_defs defs [] = true := (distinct_iff defs []).2 ⟨hnd, by simp⟩
    simp [Typecheck.type_of, hd, bind_defs_eq, hc defs (fun _ h => h), ihb]

theorem _root_.Spec.Compiler.T3_proof : Spec.Compiler.T3 :=
  fun Γ e t => ⟨sound Γ e t, complete⟩

/-! ## T2: well-typed programs do not go wrong -/

/-- An outcome fit for type `t`: a value of type `t`, a runtime error, or not finished. -/
def Good (t : ty) : Outcome → Prop
  | .val v => ValType v t
  | .err _ => True
  | .wrong => False
  | .timeout => True

theorem bind_good {r : Res} {k : Val → Res} {t t' : ty} (hr : Good t r.out)
    (hk : ∀ v, ValType v t → Good t' (k v).out) : Good t' (r.bind k).out := by
  unfold Res.bind
  cases h : r.out with
  | val v => rw [h] at hr; exact hk v hr
  | err e => trivial
  | wrong => rw [h] at hr; exact hr.elim
  | timeout => trivial

theorem lookup_cons (x y : String) (u : ty) (rest : List (String × ty)) :
    ((y, u) :: rest).lookup x = if x = y then some u else rest.lookup x := by
  by_cases h : x = y
  · subst h; simp [List.lookup]
  · have : (x == y) = false := by simpa using h
    simp [List.lookup, this, h]

/-- A name `bindDefs` types is the name of a definition, with its type. -/
theorem lookup_defs_mem {defs : List (String × ty × expr)} {f : String} {t : ty}
    (h : (bindDefs defs []).lookup f = some t) : ∃ d ∈ defs, d.1 = f ∧ d.2.1 = t := by
  induction defs with
  | nil => simp [bindDefs] at h
  | cons p rest ih =>
    obtain ⟨g, u, e⟩ := p
    have h' : ((g, u) :: bindDefs rest []).lookup f = some t := h
    rw [lookup_cons] at h'
    split_ifs at h' with hfg
    · simp only [Option.some.injEq] at h'; subst h'; exact ⟨(g, u, e), List.mem_cons_self .., hfg.symm, rfl⟩
    · obtain ⟨d, hm, h1, h2⟩ := ih h'; exact ⟨d, List.mem_cons_of_mem _ hm, h1, h2⟩

/-- A letrec function has a function type. -/
theorem recClo_fun {env : List (String × Val)} {defs : List (String × ty × expr)} {f : String} {t : ty}
    (h : ValType (.recClo env defs f) t) : ∃ a b, t = .TFun a b := by
  cases h with
  | recClo _ _ hfun hty hl =>
    obtain ⟨⟨d1, dt, de⟩, hm, _, rfl⟩ := lookup_defs_mem hl
    obtain ⟨x, a, body, hx⟩ := hfun _ hm
    have := hty _ hm; simp only at hx this; subst hx
    cases this; exact ⟨_, _, rfl⟩

theorem valType_nat {v : Val} (h : ValType v .TNat) : ∃ n, v = .nat n := by
  cases v with
  | nat n => exact ⟨n, rfl⟩
  | recClo => obtain ⟨_, _, h'⟩ := recClo_fun h; cases h'
  | _ => cases h
theorem valType_bool {v : Val} (h : ValType v .TBool) : ∃ b, v = .bool b := by
  cases v with
  | bool b => exact ⟨b, rfl⟩
  | recClo => obtain ⟨_, _, h'⟩ := recClo_fun h; cases h'
  | _ => cases h
theorem valType_unit {v : Val} (h : ValType v .TUnit) : v = .unit := by
  cases v with
  | unit => rfl
  | recClo => obtain ⟨_, _, h'⟩ := recClo_fun h; cases h'
  | _ => cases h

theorem envType_lookup : ∀ {env : List (String × Val)} {Γ : List (String × ty)}, EnvType env Γ →
    ∀ x t, Γ.lookup x = some t → ∃ v, env.lookup x = some v ∧ ValType v t
  | [], _, h => by cases h; intro x t hx; simp at hx
  | (y, v) :: env, _, h => by
    cases h with
    | cons hv hrest =>
    intro x t hx
    rw [lookup_cons] at hx
    by_cases e : x = y
    · subst e; simp at hx; subst hx; exact ⟨v, by simp [List.lookup], hv⟩
    · have : (x == y) = false := by simpa using e
      simp [e] at hx
      obtain ⟨w, hw, ht⟩ := envType_lookup hrest x t hx
      exact ⟨w, by simp [List.lookup, this, hw], ht⟩

/-- A strict operation on operands of its types gives a good outcome. -/
theorem applyOp_good (op : binop) (va vb : Val) (t : ty)
    (h : (op ∈ [binop.Add, .Sub, .Mul, .Div, .Mod] ∧ ValType va .TNat ∧ ValType vb .TNat ∧ t = .TNat) ∨
      (op ∈ [binop.Lt, .Le, .Gt, .Ge] ∧ ValType va .TNat ∧ ValType vb .TNat ∧ t = .TBool) ∨
      (op ∈ [binop.Eq, .Ne] ∧ (∃ u, isBase u = true ∧ ValType va u ∧ ValType vb u) ∧ t = .TBool) ∨
      (op = .Xor ∧ ValType va .TBool ∧ ValType vb .TBool ∧ t = .TBool)) :
    Good t (applyOp op va vb) := by
  rcases h with ⟨hop, ha, hb, rfl⟩ | ⟨hop, ha, hb, rfl⟩ | ⟨hop, ⟨u, hu, ha, hb⟩, rfl⟩ | ⟨rfl, ha, hb, rfl⟩
  · obtain ⟨a, rfl⟩ := valType_nat ha; obtain ⟨b, rfl⟩ := valType_nat hb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl | rfl <;> simp only [applyOp] <;> split_ifs <;>
      simp [Good] <;> exact .nat
  · obtain ⟨a, rfl⟩ := valType_nat ha; obtain ⟨b, rfl⟩ := valType_nat hb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl <;> simp [applyOp, Good] <;> exact .bool
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    cases u with
    | TNat =>
      obtain ⟨a, rfl⟩ := valType_nat ha; obtain ⟨b, rfl⟩ := valType_nat hb
      rcases hop with rfl | rfl <;> simp [applyOp, Good] <;> exact .bool
    | TBool =>
      obtain ⟨a, rfl⟩ := valType_bool ha; obtain ⟨b, rfl⟩ := valType_bool hb
      rcases hop with rfl | rfl <;> simp [applyOp, Good] <;> exact .bool
    | TUnit =>
      rw [valType_unit ha, valType_unit hb]
      rcases hop with rfl | rfl <;> simp [applyOp, Good] <;> exact .bool
    | TFun _ _ => simp [isBase] at hu
  · obtain ⟨a, rfl⟩ := valType_bool ha; obtain ⟨b, rfl⟩ := valType_bool hb
    simp [applyOp, Good]; exact .bool

/-- The strict operations (everything but `and`/`or`): both operands, then the operation. -/
theorem exec_strict (n : Nat) (env : List (String × Val)) (op : binop) (a b : expr)
    (hop : op ≠ .And ∧ op ≠ .Or) :
    exec n env (.Binop op a b) =
      (exec n env a).bind fun va => (exec n env b).bind fun vb => .done (applyOp op va vb) := by
  cases op <;> first | (simp only [exec]; done) | (exfalso; simp_all)

/-- The definition `lookupDef` finds is the one whose type `bindDefs` gives the name. -/
theorem lookupDef_mem {f : String} {defs : List (String × ty × expr)} {d : expr}
    (h : lookupDef f defs = some d) : ∃ t, (f, t, d) ∈ defs ∧ (bindDefs defs []).lookup f = some t := by
  unfold lookupDef at h
  induction defs with
  | nil => simp at h
  | cons p rest ih =>
    obtain ⟨g, u, e⟩ := p
    by_cases hg : g = f
    · subst hg
      rw [List.find?_cons_of_pos (by simp)] at h
      simp only [Option.map_some, Option.some.injEq] at h; subst h
      refine ⟨u, List.mem_cons_self .., ?_⟩
      show ((g, u) :: bindDefs rest []).lookup g = _
      rw [lookup_cons, if_pos rfl]
    · rw [List.find?_cons_of_neg (by simpa using hg)] at h
      obtain ⟨t, hm, hl⟩ := ih h
      refine ⟨t, List.mem_cons_of_mem _ hm, ?_⟩
      show ((g, u) :: bindDefs rest []).lookup f = _
      rw [lookup_cons, if_neg (Ne.symm hg)]; exact hl

/-- In a letrec of distinct names, the name of a definition has that definition's type. -/
theorem lookup_bindDefs {defs : List (String × ty × expr)} (hnd : (defs.map (·.1)).Nodup)
    {d : String × ty × expr} (hd : d ∈ defs) : (bindDefs defs []).lookup d.1 = some d.2.1 := by
  induction defs with
  | nil => simp at hd
  | cons p rest ih =>
    obtain ⟨g, u, e⟩ := p
    rw [List.map_cons, List.nodup_cons] at hnd
    show ((g, u) :: bindDefs rest []).lookup d.1 = some d.2.1
    rw [lookup_cons]
    rcases List.mem_cons.1 hd with rfl | hm
    · simp
    · have hne : d.1 ≠ g := fun h => hnd.1 (List.mem_map.2 ⟨d, hm, h⟩)
      rw [if_neg hne]; exact ih hnd.2 hm

/-- A definition of the letrec is found by `lookupDef`. -/
theorem lookupDef_some {defs : List (String × ty × expr)} {f : String} (h : ∃ d ∈ defs, d.1 = f) :
    ∃ e, lookupDef f defs = some e := by
  obtain ⟨d, hm, rfl⟩ := h
  unfold lookupDef
  cases hf : defs.find? (·.1 == d.1) with
  | none => exact absurd hf (by rw [List.find?_eq_none]; push_neg; exact ⟨d, hm, by simp⟩)
  | some p => exact ⟨_, rfl⟩

/-- A letrec's environment has the types of its type environment. -/
theorem recEnv_type {env : List (String × Val)} {Γ : List (String × ty)} {defs : List (String × ty × expr)}
    (henv : EnvType env Γ) (hnd : (defs.map (·.1)).Nodup)
    (hfun : ∀ d ∈ defs, ∃ x a body, d.2.2 = .Fun x a body)
    (hty : ∀ d ∈ defs, HasType (bindDefs defs Γ) d.2.2 d.2.1) :
    EnvType (recEnv env defs) (bindDefs defs Γ) := by
  have key : ∀ ds : List (String × ty × expr), (∀ d ∈ ds, d ∈ defs) →
      EnvType (ds.map (fun d => (d.1, Val.recClo env defs d.1)) ++ env) (ds.map (fun d => (d.1, d.2.1)) ++ Γ) := by
    intro ds hsub
    induction ds with
    | nil => simpa using henv
    | cons d rest ih =>
      have hm := hsub d (List.mem_cons_self ..)
      exact .cons (.recClo henv hnd hfun hty (lookup_bindDefs hnd hm))
        (ih fun d' h => hsub d' (List.mem_cons_of_mem _ h))
  exact key defs (fun _ h => h)

/-- One budget: the calls (with one less budget) are good by `hcall`. -/
theorem exec_good_at (n : Nat)
    (hcall : ∀ m, n = m + 1 → ∀ env Γ e t, EnvType env Γ → HasType Γ e t → Good t (exec m env e).out) :
    ∀ env Γ e t, EnvType env Γ → HasType Γ e t → Good t (exec n env e).out := by
  intro env Γ e t henv h
  induction h generalizing env with
  | nat hn => simp [exec, hn, Res.done, Good]; exact .nat
  | bool => simp [exec, Res.done, Good]; exact .bool
  | unit => simp [exec, Res.done, Good]; exact .unit
  | var hx =>
    obtain ⟨v, hv, ht⟩ := envType_lookup henv _ _ hx
    simp [exec, hv, Res.done, Good, ht]
  | @arith Γ op a b hop ha hb iha ihb =>
    have hne : op ≠ .And ∧ op ≠ .Or := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
      constructor <;> rcases hop with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [exec_strict n env op a b hne]
    exact bind_good (iha env henv) fun va hva => bind_good (ihb env henv) fun vb hvb =>
      applyOp_good _ va vb _ (Or.inl ⟨hop, hva, hvb, rfl⟩)
  | @cmp Γ op a b hop ha hb iha ihb =>
    have hne : op ≠ .And ∧ op ≠ .Or := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
      constructor <;> rcases hop with rfl | rfl | rfl | rfl <;> decide
    rw [exec_strict n env op a b hne]
    exact bind_good (iha env henv) fun va hva => bind_good (ihb env henv) fun vb hvb =>
      applyOp_good _ va vb _ (Or.inr (Or.inl ⟨hop, hva, hvb, rfl⟩))
  | @eq Γ op a b u hop hu ha hb iha ihb =>
    have hne : op ≠ .And ∧ op ≠ .Or := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
      constructor <;> rcases hop with rfl | rfl <;> decide
    rw [exec_strict n env op a b hne]
    exact bind_good (iha env henv) fun va hva => bind_good (ihb env henv) fun vb hvb =>
      applyOp_good _ va vb _ (Or.inr (Or.inr (Or.inl ⟨hop, ⟨u, hu, hva, hvb⟩, rfl⟩)))
  | @logic Γ op a b hop ha hb iha ihb =>
    have ga := iha env henv; have gb := ihb env henv
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl | rfl
    · simp only [exec]
      refine bind_good ga fun v hv => ?_
      obtain ⟨x, rfl⟩ := valType_bool hv
      cases x
      · simp [Res.done, Good]; exact .bool
      · exact bind_good gb fun w hw => by
          obtain ⟨y, rfl⟩ := valType_bool hw; simp [Res.done, Good]; exact .bool
    · simp only [exec]
      refine bind_good ga fun v hv => ?_
      obtain ⟨x, rfl⟩ := valType_bool hv
      cases x
      · exact bind_good gb fun w hw => by
          obtain ⟨y, rfl⟩ := valType_bool hw; simp [Res.done, Good]; exact .bool
      · simp [Res.done, Good]; exact .bool
    · rw [exec_strict n env _ a b (by decide)]
      exact bind_good ga fun va hva => bind_good gb fun vb hvb =>
        applyOp_good _ va vb _ (Or.inr (Or.inr (Or.inr ⟨rfl, hva, hvb, rfl⟩)))
  | not ha iha =>
    simp only [exec]
    refine bind_good (iha env henv) fun v hv => ?_
    obtain ⟨x, rfl⟩ := valType_bool hv; simp [Res.done, Good]; exact .bool
  | let_ ha hb iha ihb =>
    simp only [exec]
    exact bind_good (iha env henv) fun v hv => ihb _ (.cons hv henv)
  | if_ hc ha hb ihc iha ihb =>
    simp only [exec]
    refine bind_good (ihc env henv) fun v hv => ?_
    obtain ⟨x, rfl⟩ := valType_bool hv
    cases x
    · exact ihb env henv
    · exact iha env henv
  | fun_ hb => simp only [exec, Good]; exact .clo henv hb
  | app hf ha ihf iha =>
    simp only [exec]
    refine bind_good (ihf env henv) fun vf hvf => bind_good (iha env henv) fun va hva => ?_
    cases n with
    | zero => simp [Res.done, Good]
    | succ m =>
    have ih := hcall m rfl
    simp only
    cases hvf with
    | clo henv' hb => exact ih _ _ _ _ (.cons hva henv') hb
    | @recClo env' Γ' defs g _ henv' hnd hfun hty hl =>
      simp only
      cases hd : lookupDef g defs with
      | none =>
        obtain ⟨d, hm, hd1, _⟩ := lookup_defs_mem hl
        obtain ⟨e', he⟩ := lookupDef_some ⟨d, hm, hd1⟩
        rw [hd] at he; cases he
      | some d =>
        obtain ⟨u, hm, hlu⟩ := lookupDef_mem hd
        rw [hl] at hlu; cases hlu
        obtain ⟨x, a', body, hx⟩ := hfun _ hm
        simp only at hx; subst hx
        have hty' := hty _ hm
        simp only at hty'
        cases hty' with
        | fun_ hbody => exact ih _ _ _ _ (.cons hva (recEnv_type henv' hnd hfun hty)) hbody
  | letrec hnd hfun hty hb _ ihb =>
    simp only [exec]
    exact ihb _ (recEnv_type henv hnd hfun hty)

theorem exec_good : ∀ n env Γ e t, EnvType env Γ → HasType Γ e t → Good t (exec n env e).out := by
  intro n
  induction n with
  | zero => exact exec_good_at 0 (fun m h => by omega)
  | succ n ih => exact exec_good_at (n + 1) (fun m h => by cases h; exact ih)

theorem _root_.Spec.Compiler.T2_proof : Spec.Compiler.T2 := by
  intro e t h n
  have g := exec_good n [] [] e t .nil h
  refine ⟨fun hw => by rw [hw] at g; exact g, fun v hv => by rw [hv] at g; exact g⟩

end Proofs.Compiler

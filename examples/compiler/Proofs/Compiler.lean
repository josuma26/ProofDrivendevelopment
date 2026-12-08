import Spec.Compiler
/-!
# Proofs: compiler (Joscript), milestone 1   (statements in Spec/Compiler.lean)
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

theorem sound (Γ : List (String × ty)) (e : expr) (t : ty) (h : Typecheck.type_of Γ e = .Ok t) :
    HasType Γ e t := by
  induction e generalizing Γ t with
  | Nat n =>
    simp only [Typecheck.type_of] at h; split_ifs at h with hn; cases h
    exact .nat ((nat_nonneg n).1 hn)
  | Bool b => simp only [Typecheck.type_of] at h; cases h; exact .bool
  | Unit => simp only [Typecheck.type_of] at h; cases h; exact .unit
  | Var x =>
    simp only [Typecheck.type_of, lookup_eq] at h
    split at h <;> cases h; exact .var (by assumption)
  | Binop op a b iha ihb =>
    simp only [Typecheck.type_of] at h
    cases ha : Typecheck.type_of Γ a <;> cases hb : Typecheck.type_of Γ b <;> simp only [ha, hb] at h <;>
      try (cases h; done)
    rename_i ta tb
    have ha' := iha Γ ta ha; have hb' := ihb Γ tb hb
    cases op <;> simp only [Typecheck.op_types] at h <;> split_ifs at h with h1 h2 <;> cases h <;>
      simp only [bne_iff_ne, ne_eq, not_not] at * <;> (try subst h1) <;> (try subst h2) <;> first
        | exact .arith (by simp) ha' hb'
        | exact .cmp (by simp) ha' hb'
        | exact .logic (by simp) ha' hb'
        | exact .eq (by simp) ha' hb'
  | Not a ih =>
    simp only [Typecheck.type_of] at h
    cases ha : Typecheck.type_of Γ a <;> simp only [ha] at h <;> try (cases h; done)
    split_ifs at h with h1; cases h
    simp only [bne_iff_ne, ne_eq, not_not] at h1; subst h1; exact .not (ih Γ _ ha)
  | Let x t' a b iha ihb =>
    simp only [Typecheck.type_of] at h
    cases ha : Typecheck.type_of Γ a <;> simp only [ha] at h <;> try (cases h; done)
    split_ifs at h with h1
    simp only [bne_iff_ne, ne_eq, not_not] at h1; subst h1; exact .let_ (iha Γ _ ha) (ihb _ _ h)
  | If c a b ihc iha ihb =>
    simp only [Typecheck.type_of] at h
    cases hc : Typecheck.type_of Γ c <;> cases ha : Typecheck.type_of Γ a <;>
      cases hb : Typecheck.type_of Γ b <;> simp only [hc, ha, hb] at h <;> try (cases h; done)
    split_ifs at h with h1 h2; cases h
    simp only [bne_iff_ne, ne_eq, not_not] at h1 h2; subst h1 h2
    exact .if_ (ihc Γ _ hc) (iha Γ _ ha) (ihb Γ _ hb)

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
  | eq hop _ _ iha ihb =>
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl <;> simp [Typecheck.type_of, iha, ihb, Typecheck.op_types]
  | logic hop _ _ iha ihb =>
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl | rfl <;> simp [Typecheck.type_of, iha, ihb, Typecheck.op_types]
  | not _ ih => simp [Typecheck.type_of, ih]
  | let_ _ _ iha ihb => simp [Typecheck.type_of, iha, ihb]
  | if_ _ _ _ ihc iha ihb => simp [Typecheck.type_of, ihc, iha, ihb]

theorem _root_.Spec.Compiler.T3_proof : Spec.Compiler.T3 :=
  fun Γ e t => ⟨sound Γ e t, complete⟩

/-! ## T2: well-typed programs do not go wrong -/

/-- An outcome fit for type `t`: a value of type `t` or a runtime error. -/
def Good (t : ty) : Outcome → Prop
  | .val v => ValType v t
  | .err _ => True
  | .wrong => False

/-- The environment gives every typed name a value of its type. -/
def EnvOk (env : List (String × Val)) (Γ : List (String × ty)) : Prop :=
  ∀ x t, Γ.lookup x = some t → ∃ v, env.lookup x = some v ∧ ValType v t

theorem good_cases {t : ty} {o : Outcome} (h : Good t o) : (∃ v, o = .val v ∧ ValType v t) ∨ ∃ e, o = .err e := by
  cases o with
  | val v => exact Or.inl ⟨v, rfl, h⟩
  | err e => exact Or.inr ⟨e, rfl⟩
  | wrong => exact h.elim

theorem valType_nat {v : Val} (h : ValType v .TNat) : ∃ n, v = .nat n := by
  cases v <;> simp [ValType] at h; exact ⟨_, rfl⟩
theorem valType_bool {v : Val} (h : ValType v .TBool) : ∃ b, v = .bool b := by
  cases v <;> simp [ValType] at h; exact ⟨_, rfl⟩
theorem valType_unit {v : Val} (h : ValType v .TUnit) : v = .unit := by
  cases v <;> simp [ValType] at h; rfl

theorem envOk_cons {env Γ} (h : EnvOk env Γ) (x : String) (v : Val) (t : ty) (hv : ValType v t) :
    EnvOk ((x, v) :: env) ((x, t) :: Γ) := by
  intro y u hy
  by_cases e : y = x
  · subst e; simp [List.lookup] at hy ⊢; subst hy; exact hv
  · have : (y == x) = false := by simpa using e
    simp [List.lookup, this] at hy ⊢; exact h y u hy

/-- A strict operation on operands of its types gives a good outcome. -/
theorem applyOp_good (op : binop) (va vb : Val) (t : ty)
    (h : (op ∈ [binop.Add, .Sub, .Mul, .Div, .Mod] ∧ ValType va .TNat ∧ ValType vb .TNat ∧ t = .TNat) ∨
      (op ∈ [binop.Lt, .Le, .Gt, .Ge] ∧ ValType va .TNat ∧ ValType vb .TNat ∧ t = .TBool) ∨
      (op ∈ [binop.Eq, .Ne] ∧ (∃ u, ValType va u ∧ ValType vb u) ∧ t = .TBool) ∨
      (op = .Xor ∧ ValType va .TBool ∧ ValType vb .TBool ∧ t = .TBool)) :
    Good t (applyOp op va vb) := by
  rcases h with ⟨hop, ha, hb, rfl⟩ | ⟨hop, ha, hb, rfl⟩ | ⟨hop, ⟨u, ha, hb⟩, rfl⟩ | ⟨rfl, ha, hb, rfl⟩
  · obtain ⟨a, rfl⟩ := valType_nat ha; obtain ⟨b, rfl⟩ := valType_nat hb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl | rfl <;> simp only [applyOp] <;> split_ifs <;> simp [Good, ValType]
  · obtain ⟨a, rfl⟩ := valType_nat ha; obtain ⟨b, rfl⟩ := valType_nat hb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl <;> simp [applyOp, Good, ValType]
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    cases u
    · obtain ⟨a, rfl⟩ := valType_nat ha; obtain ⟨b, rfl⟩ := valType_nat hb
      rcases hop with rfl | rfl <;> simp [applyOp, Good, ValType]
    · obtain ⟨a, rfl⟩ := valType_bool ha; obtain ⟨b, rfl⟩ := valType_bool hb
      rcases hop with rfl | rfl <;> simp [applyOp, Good, ValType]
    · rw [valType_unit ha, valType_unit hb]
      rcases hop with rfl | rfl <;> simp [applyOp, Good, ValType]
  · obtain ⟨a, rfl⟩ := valType_bool ha; obtain ⟨b, rfl⟩ := valType_bool hb
    simp [applyOp, Good, ValType]

/-- The strict operations (everything but `and`/`or`): `eval` evaluates both operands, then applies. -/
theorem eval_strict (env : List (String × Val)) (op : binop) (a b : expr) (hop : op ≠ .And ∧ op ≠ .Or) :
    eval env (.Binop op a b) = match eval env a with
      | .val va => (match eval env b with | .val vb => applyOp op va vb | o => o)
      | o => o := by
  cases op <;> first | rfl | (exfalso; simp_all)

theorem eval_good {Γ : List (String × ty)} {e : expr} {t : ty} (h : HasType Γ e t) :
    ∀ env, EnvOk env Γ → Good t (eval env e) := by
  -- the strict operations: both operands good, then `applyOp_good`
  have strict : ∀ env op a b ta tb t, op ≠ .And ∧ op ≠ .Or → Good ta (eval env a) → Good tb (eval env b) →
      (∀ va vb, ValType va ta → ValType vb tb → Good t (applyOp op va vb)) →
      Good t (eval env (.Binop op a b)) := by
    intro env op a b ta tb t hop ga gb happ
    rw [eval_strict env op a b hop]
    rcases good_cases ga with ⟨va, ea, hva⟩ | ⟨e1, ea⟩ <;> rw [ea]
    · rcases good_cases gb with ⟨vb, eb, hvb⟩ | ⟨e2, eb⟩ <;> rw [eb]
      · exact happ va vb hva hvb
      · trivial
    · trivial
  induction h with
  | nat hn => intro env _; simp [eval, hn, Good, ValType]
  | bool => intro env _; simp [eval, Good, ValType]
  | unit => intro env _; simp [eval, Good, ValType]
  | var hx =>
    intro env henv
    obtain ⟨v, hv, ht⟩ := henv _ _ hx
    simp [eval, hv, Good, ht]
  | @arith Γ op a b hop _ _ iha ihb =>
    intro env henv
    have hne : op ≠ .And ∧ op ≠ .Or := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
      constructor <;> rcases hop with rfl | rfl | rfl | rfl | rfl <;> decide
    exact strict env op a b _ _ _ hne (iha env henv) (ihb env henv) fun va vb ha hb =>
      applyOp_good _ va vb _ (Or.inl ⟨hop, ha, hb, rfl⟩)
  | @cmp Γ op a b hop _ _ iha ihb =>
    intro env henv
    have hne : op ≠ .And ∧ op ≠ .Or := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
      constructor <;> rcases hop with rfl | rfl | rfl | rfl <;> decide
    exact strict env op a b _ _ _ hne (iha env henv) (ihb env henv) fun va vb ha hb =>
      applyOp_good _ va vb _ (Or.inr (Or.inl ⟨hop, ha, hb, rfl⟩))
  | @eq Γ op a b t hop _ _ iha ihb =>
    intro env henv
    have hne : op ≠ .And ∧ op ≠ .Or := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
      constructor <;> rcases hop with rfl | rfl <;> decide
    exact strict env op a b _ _ _ hne (iha env henv) (ihb env henv) fun va vb ha hb =>
      applyOp_good _ va vb _ (Or.inr (Or.inr (Or.inl ⟨hop, ⟨_, ha, hb⟩, rfl⟩)))
  | @logic Γ op a b hop _ _ iha ihb =>
    intro env henv
    have ga := iha env henv; have gb := ihb env henv
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl | rfl
    · simp only [eval]
      rcases good_cases ga with ⟨va, ea, hva⟩ | ⟨e1, ea⟩ <;> rw [ea]
      · obtain ⟨x, rfl⟩ := valType_bool hva
        cases x
        · simp [Good, ValType]
        · simp only
          rcases good_cases gb with ⟨vb, eb, hvb⟩ | ⟨e2, eb⟩ <;> rw [eb]
          · obtain ⟨y, rfl⟩ := valType_bool hvb; simp [Good, ValType]
          · trivial
      · trivial
    · simp only [eval]
      rcases good_cases ga with ⟨va, ea, hva⟩ | ⟨e1, ea⟩ <;> rw [ea]
      · obtain ⟨x, rfl⟩ := valType_bool hva
        cases x
        · simp only
          rcases good_cases gb with ⟨vb, eb, hvb⟩ | ⟨e2, eb⟩ <;> rw [eb]
          · obtain ⟨y, rfl⟩ := valType_bool hvb; simp [Good, ValType]
          · trivial
        · simp [Good, ValType]
      · trivial
    · exact strict env _ _ _ _ _ _ (by decide) ga gb fun va vb ha hb =>
        applyOp_good _ va vb _ (Or.inr (Or.inr (Or.inr ⟨rfl, ha, hb, rfl⟩)))
  | not _ ih =>
    intro env henv
    simp only [eval]
    rcases good_cases (ih env henv) with ⟨va, ea, hva⟩ | ⟨e1, ea⟩ <;> rw [ea]
    · obtain ⟨x, rfl⟩ := valType_bool hva; simp [Good, ValType]
    · trivial
  | let_ _ _ iha ihb =>
    intro env henv
    simp only [eval]
    rcases good_cases (iha env henv) with ⟨va, ea, hva⟩ | ⟨e1, ea⟩ <;> rw [ea]
    · exact ihb _ (envOk_cons henv _ _ _ hva)
    · trivial
  | if_ _ _ _ ihc iha ihb =>
    intro env henv
    simp only [eval]
    rcases good_cases (ihc env henv) with ⟨va, ea, hva⟩ | ⟨e1, ea⟩ <;> rw [ea]
    · obtain ⟨x, rfl⟩ := valType_bool hva
      cases x
      · exact ihb env henv
      · exact iha env henv
    · trivial

theorem _root_.Spec.Compiler.T2_proof : Spec.Compiler.T2 := by
  intro e t h
  have g := eval_good h [] (fun x t hx => by simp at hx)
  refine ⟨fun hw => by rw [hw] at g; exact g, fun v hv => by rw [hv] at g; exact g⟩

/-! ## C2, C3: a program compiles exactly when it is well typed -/

/-- Every typed name has a stack slot. -/
def Scope (Γ : List (String × ty)) (names : List (Option String)) : Prop :=
  ∀ x t, Γ.lookup x = some t → (Codegen.slot x names).isSome

theorem slot_none_cons (x : String) (names : List (Option String)) :
    (Codegen.slot x (none :: names)).isSome = (Codegen.slot x names).isSome := by
  rw [Codegen.slot.eq_2]
  simp only [show ((none : Option String) == some x) = false from rfl]
  cases Codegen.slot x names <;> rfl

theorem slot_some_cons (x y : String) (names : List (Option String)) :
    (Codegen.slot y (some x :: names)).isSome = (y == x || (Codegen.slot y names).isSome) := by
  rw [Codegen.slot.eq_2]
  by_cases h : y = x
  · subst h; simp
  · have h1 : (some x == some y) = false := by simpa using Ne.symm h
    have h2 : (y == x) = false := by simpa using h
    simp only [h1, h2, Bool.false_or]
    cases Codegen.slot y names <;> rfl

theorem scope_none {Γ names} (h : Scope Γ names) : Scope Γ (none :: names) := by
  intro x t hx; rw [slot_none_cons]; exact h x t hx

theorem scope_some {Γ names} (h : Scope Γ names) (x : String) (t : ty) : Scope ((x, t) :: Γ) (some x :: names) := by
  intro y u hy
  rw [slot_some_cons]
  by_cases e : y = x
  · simp [e]
  · have : (y == x) = false := by simpa using e
    simp [List.lookup, this] at hy ⊢; exact h y u hy

/-- Code generation only fails on a variable without a slot: a typed expression whose names all
have slots compiles. -/
theorem gen_ok {Γ e t} (h : HasType Γ e t) :
    ∀ names next, Scope Γ names → ∃ r, Codegen.gen names next e = .Ok r := by
  induction h with
  | nat => intro names next _; exact ⟨_, rfl⟩
  | bool => intro names next _; exact ⟨_, rfl⟩
  | unit => intro names next _; exact ⟨_, rfl⟩
  | @var Γ x t hx =>
    intro names next hs
    have := hs x t hx
    cases hsl : Codegen.slot x names with
    | none => rw [hsl] at this; cases this
    | some i => simp [Codegen.gen, hsl]
  | @arith Γ op a b hop _ _ iha ihb =>
    intro names next hs
    obtain ⟨⟨ca, n1⟩, ha⟩ := iha names next hs
    obtain ⟨⟨cb, n2⟩, hb⟩ := ihb (none :: names) n1 (scope_none hs)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl | rfl <;> simp [Codegen.gen, ha, hb]
  | @cmp Γ op a b hop _ _ iha ihb =>
    intro names next hs
    obtain ⟨⟨ca, n1⟩, ha⟩ := iha names next hs
    obtain ⟨⟨cb, n2⟩, hb⟩ := ihb (none :: names) n1 (scope_none hs)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl <;> simp [Codegen.gen, ha, hb]
  | @eq Γ op a b t hop _ _ iha ihb =>
    intro names next hs
    obtain ⟨⟨ca, n1⟩, ha⟩ := iha names next hs
    obtain ⟨⟨cb, n2⟩, hb⟩ := ihb (none :: names) n1 (scope_none hs)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl <;> simp [Codegen.gen, ha, hb]
  | @logic Γ op a b hop _ _ iha ihb =>
    intro names next hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl | rfl
    · obtain ⟨⟨ca, n1⟩, ha⟩ := iha names (next + 1) hs
      obtain ⟨⟨cb, n2⟩, hb⟩ := ihb names n1 hs
      simp [Codegen.gen, ha, hb]
    · obtain ⟨⟨ca, n1⟩, ha⟩ := iha names (next + 1) hs
      obtain ⟨⟨cb, n2⟩, hb⟩ := ihb names n1 hs
      simp [Codegen.gen, ha, hb]
    · obtain ⟨⟨ca, n1⟩, ha⟩ := iha names next hs
      obtain ⟨⟨cb, n2⟩, hb⟩ := ihb (none :: names) n1 (scope_none hs)
      simp [Codegen.gen, ha, hb]
  | not _ ih =>
    intro names next hs
    obtain ⟨⟨ca, n1⟩, ha⟩ := ih names next hs
    simp [Codegen.gen, ha]
  | @let_ Γ x t a b u _ _ iha ihb =>
    intro names next hs
    obtain ⟨⟨ca, n1⟩, ha⟩ := iha names next hs
    obtain ⟨⟨cb, n2⟩, hb⟩ := ihb (some x :: names) n1 (scope_some hs x t)
    simp [Codegen.gen, ha, hb]
  | if_ _ _ _ ihc iha ihb =>
    intro names next hs
    obtain ⟨⟨cc, n1⟩, hc⟩ := ihc names (next + 2) hs
    obtain ⟨⟨ca, n2⟩, ha⟩ := iha names n1 hs
    obtain ⟨⟨cb, n3⟩, hb⟩ := ihb names n2 hs
    simp [Codegen.gen, hc, ha, hb]

theorem type_code_eq (t : ty) : Codegen.type_code t = ML.int.ofInt (typeCode t) := by
  cases t <;> rfl

/-! ### OCaml ints away from the edges -/

theorem toInt_add (a b : ML.int) (h : -(2 ^ 62) ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt < 2 ^ 62) :
    (a + b).toInt = a.toInt + b.toInt := by
  show (a.bv + b.bv).toInt = _
  rw [BitVec.toInt_add, Int.bmod_def]; simp only [ML.int.toInt] at h ⊢; split <;> omega

theorem toInt_mul (a b : ML.int) (h : -(2 ^ 62) ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt < 2 ^ 62) :
    (a * b).toInt = a.toInt * b.toInt := by
  show (a.bv * b.bv).toInt = _
  rw [BitVec.toInt_mul, Int.bmod_def]; simp only [ML.int.toInt] at h ⊢; split <;> omega

theorem toInt_lit (n : Nat) (h : n < 2 ^ 62) : (OfNat.ofNat n : ML.int).toInt = n := ML.int.toInt_ofNat_of_lt n h

theorem one_toInt : ML.int.toInt 1 = 1 := by decide

theorem cap_toInt (n : ML.int) : (Codegen.cap n).toInt = min n.toInt 268435456 := by
  unfold Codegen.cap Codegen.max_constructs
  have hM : (268435456 : ML.int).toInt = 268435456 := toInt_lit _ (by norm_num)
  by_cases h : n ≥ (268435456 : ML.int)
  · rw [if_pos h]; rw [ge_iff_le, ML.int.le_def, hM] at h; rw [hM]; omega
  · rw [if_neg h]; rw [ge_iff_le, ML.int.le_def, hM] at h; omega

theorem add_fits (a b : ML.int) (x y : Int) (ha : a.toInt = x) (hb : b.toInt = y)
    (h : -(2 ^ 62) ≤ x + y ∧ x + y < 2 ^ 62) : (a + b).toInt = x + y := by
  rw [toInt_add a b (by rw [ha, hb]; exact h), ha, hb]

/-- The compiler's count is the number of constructs, stopping at 2^28. -/
theorem constructs_eq (e : expr) : (Codegen.constructs e).toInt = min (constructs e : Int) 268435456 := by
  have pos : ∀ e, 1 ≤ constructs e := by intro e; cases e <;> simp [constructs] <;> omega
  induction e with
  | Nat _ | Bool _ | Unit | Var _ => simp [Codegen.constructs, constructs, one_toInt]
  | Binop _ a b iha ihb | Let _ _ a b iha ihb =>
    simp only [Codegen.constructs, constructs, cap_toInt]
    have := pos a; have := pos b
    rw [add_fits _ _ _ _ (add_fits _ _ _ _ one_toInt iha (by omega)) ihb (by omega)]; push_cast; omega
  | Not a ih =>
    simp only [Codegen.constructs, constructs, cap_toInt]
    have := pos a
    rw [add_fits _ _ _ _ one_toInt ih (by omega)]; push_cast; omega
  | If c a b ihc iha ihb =>
    simp only [Codegen.constructs, constructs, cap_toInt]
    have := pos a; have := pos b; have := pos c
    rw [add_fits _ _ _ _ (add_fits _ _ _ _ (add_fits _ _ _ _ one_toInt ihc (by omega)) iha (by omega)) ihb
      (by omega)]; push_cast; omega

theorem small_iff (e : expr) : ¬ (Codegen.constructs e ≥ Codegen.max_constructs) ↔ constructs e < 2 ^ 28 := by
  have hM : (Codegen.max_constructs).toInt = 268435456 := toInt_lit _ (by norm_num)
  rw [ge_iff_le, ML.int.le_def, hM, constructs_eq]; omega

theorem _root_.Spec.Compiler.C2_proof : Spec.Compiler.C2 := by
  intro e t h hsize
  obtain ⟨⟨code, n⟩, hg⟩ := gen_ok h [] Codegen.first_label (fun x t hx => by simp at hx)
  simp only [Codegen.compile, complete h, if_neg ((small_iff e).2 hsize)]
  cases t <;> simp [Codegen.program, hg, type_code_eq]

theorem _root_.Spec.Compiler.C3_proof : Spec.Compiler.C3 := by
  intro e code tc h
  simp only [Codegen.compile] at h
  cases ht : Typecheck.type_of [] e with
  | Error m => rw [ht] at h; cases h
  | Ok t =>
    rw [ht] at h
    refine ⟨t, sound [] e t ht, ?_⟩
    split_ifs at h
    cases t <;> simp only at h <;> split at h <;> cases h <;> exact type_code_eq _

end Proofs.Compiler

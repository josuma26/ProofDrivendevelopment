import Spec.Fixmat
open Aeneas Aeneas.Std Result

/-! Proofs for `Spec.Fixmat`. -/

namespace Proofs.Fixmat

/-! ## Partial correctness ("if it returns `v`, then …")

Aeneas' `⦃ ⦄` is total (no panic). Several fixmat requirements are partial (R11, R14, R21, R22)
or relate the success of two computations (R13, R20), so we use a small fail-tolerant layer:
`m = ok v → …`, a bind rule and a loop rule (induction on a measure via `loop`'s unfolding). -/

theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : Std.bind m f = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  match hm : m.match with
  | .ok x => rw [Result.match.isOk.mp hm] at h ⊢; exact ⟨x, rfl, by simpa using h⟩
  | .vis e k => rw [Result.match.isVis.mp hm] at h; simp at h
  | .div => rw [Result.match.isDiv.mp hm] at h; simp at h

theorem bind_eq_ok' {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := bind_eq_ok h

theorem eq_ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  match hm : m.match with
  | .ok x => rw [Result.match.isOk.mp hm] at h ⊢; exact ⟨x, rfl, by simpa using h⟩
  | .vis e k => rw [Result.match.isVis.mp hm] at h; simp at h
  | .div => rw [Result.match.isDiv.mp hm] at h; simp at h

theorem of_spec_eq_ok {α : Type} {m : Result α} {P : α → Prop} {v : α} (h : m ⦃ P ⦄)
    (hm : m = ok v) : P v := by
  subst hm; simpa using h

/-- Loop rule for partial correctness. -/
theorem loop_partial {α β : Type} (measure : α → ℕ) (inv : α → Prop) (post : β → Prop)
    (body : α → Result (ControlFlow α β))
    (hBody : ∀ x, inv x → ∀ r, body x = ok r →
      match r with
      | .done y => post y
      | .cont x' => inv x' ∧ measure x' < measure x) :
    ∀ x, inv x → ∀ y, loop body x = ok y → post y := by
  intro x
  induction h : measure x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hx y hy
    rw [loop] at hy
    obtain ⟨r, hr, hk⟩ := bind_eq_ok hy
    have hb := hBody x hx r hr
    cases r with
    | done z =>
      have hk' : z = y := Result.ok_injective (by simpa using hk)
      subst hk'; exact hb
    | cont x' => exact ih (measure x') (h ▸ hb.2) x' rfl hb.1 y (by simpa using hk)

/-! ### Operation facts from `… = ok v` -/

theorem I64_add_eq_ok {x y z : I64} (h : x + y = ok z) :
    z.val = x.val + y.val := by
  have e := IScalar.add_equiv x y
  rw [h] at e; simp at e; exact e.2.2.1

theorem I128_add_eq_ok {x y z : I128} (h : x + y = ok z) :
    z.val = x.val + y.val ∧ I128.min ≤ x.val + y.val ∧ x.val + y.val ≤ I128.max := by
  have e := IScalar.add_equiv x y
  rw [h] at e; simp [IScalar.inBounds] at e
  refine ⟨e.2.2.1, ?_, ?_⟩ <;> scalar_tac

/-! ## Entries -/

/-- Raw value at flat position `t` (0 outside the list) — the entry function behind `toMat`. -/
def ent (l : List I64) (t : ℕ) : ℤ := (l.getD t 0#i64).val

theorem ent_push (l : List I64) (x : I64) (t : ℕ) :
    ent (l ++ [x]) t = if t < l.length then ent l t else if t = l.length then x.val else 0 := by
  unfold ent
  split
  · rw [List.getD_append _ _ _ _ (by assumption)]
  · split
    · subst_vars; simp
    · rw [List.getD_append_right _ _ _ _ (by omega)]
      simp [List.getD]; rename_i h1 h2
      have : t - l.length ≠ 0 := by omega
      rw [List.getElem?_cons]; simp [this]

theorem ent_eq_getElem {l : List I64} {t : ℕ} (h : t < l.length) : ent l t = (l[t]).val := by
  simp [ent, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem ent_bounds (l : List I64) (t : ℕ) : I64.min ≤ ent l t ∧ ent l t ≤ I64.max := by
  unfold ent; constructor <;> scalar_tac

theorem list_ext_ent {l1 l2 : List I64} (hl : l1.length = l2.length)
    (h : ∀ t < l1.length, ent l1 t = ent l2 t) : l1 = l2 := by
  apply List.ext_getElem hl
  intro t h1 h2
  apply IScalar.eq_of_val_eq
  rw [← ent_eq_getElem h1, ← ent_eq_getElem h2]; exact h t h1

theorem idx_lt {r c i j : ℕ} (hi : i < r) (hj : j < c) : i * c + j < r * c := by
  have : (i + 1) * c ≤ r * c := Nat.mul_le_mul_right c hi
  rw [Nat.add_mul, one_mul] at this; omega

/-- Every flat index below `r·c` is `i·c + j` for a row `i < r` and column `j < c`. -/
theorem idx_split {r c t : ℕ} (ht : t < r * c) :
    ∃ (i : Fin r) (j : Fin c), t = i.val * c + j.val := by
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; simp at ht
    · exact h
  refine ⟨⟨t / c, ?_⟩, ⟨t % c, Nat.mod_lt _ hc⟩, ?_⟩
  · exact (Nat.div_lt_iff_lt_mul hc).mpr ht
  · simp [Nat.div_add_mod']

open Spec.Fixmat in
theorem toMat_apply (l : List I64) (r c : ℕ) (i : Fin r) (j : Fin c) :
    toMat l r c i j = ent l (i.val * c + j.val) := rfl

open Spec.Fixmat in
theorem realMat_apply (l : List I64) (r c : ℕ) (i : Fin r) (j : Fin c) :
    realMat l r c i j = (ent l (i.val * c + j.val) : ℚ) / 2 ^ 16 := rfl

/-! ## `mat_add` -/
open fixmat

theorem mat_add_loop_spec (a b : Slice I64) (rows cols : Usize) (out : alloc.vec.Vec I64) (i : Usize)
    (ha : a.val.length = rows.val * cols.val) (hb : b.val.length = rows.val * cols.val)
    (hi : i.val ≤ rows.val * cols.val) (hlen : out.val.length = i.val)
    (hout : ∀ t < i.val, ent out.val t = ent a.val t + ent b.val t)
    (hfit : ∀ t, i.val ≤ t → t < rows.val * cols.val →
      I64.min ≤ ent a.val t + ent b.val t ∧ ent a.val t + ent b.val t ≤ I64.max) :
    mat_add_loop a b rows cols out i ⦃ v => v.val.length = rows.val * cols.val ∧
      ∀ t < rows.val * cols.val, ent v.val t = ent a.val t + ent b.val t ⦄ := by
  unfold mat_add_loop
  apply loop.spec_decr_nat
    (measure := fun (p : alloc.vec.Vec I64 × Usize) => rows.val * cols.val - p.2.val)
    (inv := fun (p : alloc.vec.Vec I64 × Usize) => p.2.val ≤ rows.val * cols.val ∧
      p.1.val.length = p.2.val ∧ (∀ t < p.2.val, ent p.1.val t = ent a.val t + ent b.val t) ∧
      ∀ t, p.2.val ≤ t → t < rows.val * cols.val →
        I64.min ≤ ent a.val t + ent b.val t ∧ ent a.val t + ent b.val t ≤ I64.max)
  · rintro ⟨out, i⟩ ⟨hi, hlen, hout, hfit⟩
    simp only at hi hlen hout hfit
    simp only [mat_add_loop.body]
    have hrc : rows.val * cols.val ≤ Usize.max := by have := a.property; scalar_tac
    step as ⟨ n, hn ⟩
    split
    · rename_i hlt
      have hia : i.val < a.val.length := by scalar_tac
      have hib : i.val < b.val.length := by scalar_tac
      step as ⟨ x, hx ⟩
      step as ⟨ y, hy ⟩
      have hf := hfit i.val le_rfl (by scalar_tac)
      have hxa : x.val = ent a.val i.val := by rw [ent_eq_getElem hia, hx]
      have hyb : y.val = ent b.val i.val := by rw [ent_eq_getElem hib, hy]
      step as ⟨ z, hz ⟩
      step as ⟨ out1, hout1 ⟩
      step as ⟨ i1, hi1 ⟩
      refine ⟨by scalar_tac, by simp [hout1]; scalar_tac, ?_, ?_, by scalar_tac⟩
      · intro t ht
        rw [hout1, ent_push]
        split
        · exact hout t (by scalar_tac)
        · split
          · rename_i h1 h2
            have : t = i.val := by rw [h2, hlen]
            subst this; rw [hz, hxa, hyb]
          · scalar_tac
      · intro t h1 h2; exact hfit t (by scalar_tac) h2
    · simp only [WP.spec_ok]
      refine ⟨by scalar_tac, fun t ht => hout t (by scalar_tac)⟩
  · exact ⟨hi, hlen, hout, hfit⟩

theorem mat_add_loop_partial (a b : Slice I64) (rows cols : Usize) (out : alloc.vec.Vec I64) (i : Usize)
    (ha : a.val.length = rows.val * cols.val) (hb : b.val.length = rows.val * cols.val)
    (hi : i.val ≤ rows.val * cols.val) (hlen : out.val.length = i.val)
    (hout : ∀ t < i.val, ent out.val t = ent a.val t + ent b.val t) :
    ∀ v, mat_add_loop a b rows cols out i = ok v → v.val.length = rows.val * cols.val ∧
      ∀ t < rows.val * cols.val, ent v.val t = ent a.val t + ent b.val t := by
  unfold mat_add_loop
  refine loop_partial
    (measure := fun (p : alloc.vec.Vec I64 × Usize) => rows.val * cols.val - p.2.val)
    (inv := fun (p : alloc.vec.Vec I64 × Usize) => p.2.val ≤ rows.val * cols.val ∧
      p.1.val.length = p.2.val ∧ (∀ t < p.2.val, ent p.1.val t = ent a.val t + ent b.val t))
    (post := fun (v : alloc.vec.Vec I64) => v.val.length = rows.val * cols.val ∧
      ∀ t < rows.val * cols.val, ent v.val t = ent a.val t + ent b.val t) _ ?_ (out, i) ?_
  · rintro ⟨out, i⟩ ⟨hi, hlen, hout⟩ r hr
    simp only at hi hlen hout
    simp only [mat_add_loop.body] at hr
    have hrc : rows.val * cols.val ≤ Usize.max := by have := a.property; scalar_tac
    obtain ⟨n, hn1, hr⟩ := bind_eq_ok' hr
    have hn := of_spec_eq_ok (Usize.mul_spec (by scalar_tac)) hn1
    split at hr
    · have hia : i.val < a.val.length := by scalar_tac
      have hib : i.val < b.val.length := by scalar_tac
      obtain ⟨x, hx1, hr⟩ := bind_eq_ok' hr
      have hx := of_spec_eq_ok (Slice.index_usize_spec a i hia) hx1
      obtain ⟨y, hy1, hr⟩ := bind_eq_ok' hr
      have hy := of_spec_eq_ok (Slice.index_usize_spec b i hib) hy1
      obtain ⟨z, hz1, hr⟩ := bind_eq_ok' hr
      have hz := I64_add_eq_ok hz1
      obtain ⟨out1, ho1, hr⟩ := bind_eq_ok' hr
      have hout1 := of_spec_eq_ok (alloc.vec.Vec.push_spec out z (by scalar_tac)) ho1
      obtain ⟨i1, hi2, hr⟩ := bind_eq_ok' hr
      have hi1 := of_spec_eq_ok (Usize.add_spec (by scalar_tac)) hi2
      have hr' := Result.ok_injective hr; subst hr'
      simp only
      have hxa : x.val = ent a.val i.val := by rw [ent_eq_getElem hia, hx]
      have hyb : y.val = ent b.val i.val := by rw [ent_eq_getElem hib, hy]
      refine ⟨⟨by scalar_tac, by simp [hout1]; scalar_tac, ?_⟩, by scalar_tac⟩
      intro t ht
      rw [hout1, ent_push]
      split
      · exact hout t (by scalar_tac)
      · split
        · rename_i h1 h2
          have : t = i.val := by rw [h2, hlen]
          subst this; rw [hz, hxa, hyb]
        · scalar_tac
    · have hr' := Result.ok_injective hr; subst hr'
      simp only
      exact ⟨by scalar_tac, fun t ht => hout t (by scalar_tac)⟩
  · exact ⟨hi, hlen, hout⟩

/-! ## Definitions R1, R2, R4 -/
open Spec.Fixmat

theorem _root_.Spec.Fixmat.R1_proof : Spec.Fixmat.R1 := by
  intro x; unfold toReal; field_simp

theorem _root_.Spec.Fixmat.R4_proof : Spec.Fixmat.R4 := by
  intro a r c ha i j
  exact ⟨ha ▸ idx_lt i.isLt j.isLt, rfl, rfl⟩

/-! ## Addition: R8, R13, R14, R15, R22 -/

theorem mat_add_exact (a b : Slice I64) (r c : Usize) (ha : Shape a r c) (hb : Shape b r c) :
    ∀ v, mat_add a b r c = ok v → v.val.length = r.val * c.val ∧
      ∀ t < r.val * c.val, ent v.val t = ent a.val t + ent b.val t := by
  intro v hv
  exact mat_add_loop_partial a b r c _ _ ha hb (by simp) (by simp) (by simp) v hv

theorem mat_add_total (a b : Slice I64) (r c : Usize) (ha : Shape a r c) (hb : Shape b r c)
    (hfit : ∀ t < r.val * c.val,
      I64.min ≤ ent a.val t + ent b.val t ∧ ent a.val t + ent b.val t ≤ I64.max) :
    mat_add a b r c ⦃ v => v.val.length = r.val * c.val ∧
      ∀ t < r.val * c.val, ent v.val t = ent a.val t + ent b.val t ⦄ := by
  unfold mat_add
  exact mat_add_loop_spec a b r c _ _ ha hb (by simp) (by simp) (by simp)
    (fun t _ ht => hfit t ht)

theorem realMat_add_of (v a b : List I64) (r c : ℕ)
    (h : ∀ t < r * c, ent v t = ent a t + ent b t) :
    realMat v r c = realMat a r c + realMat b r c := by
  ext i j
  simp only [Matrix.add_apply, realMat_apply, h _ (idx_lt i.isLt j.isLt)]
  push_cast; ring

theorem _root_.Spec.Fixmat.R8_proof : Spec.Fixmat.R8 := by
  intro a b r c ha hb hfit
  apply WP.spec_mono (mat_add_total a b r c ha hb ?_)
  · rintro v ⟨hl, hv⟩; exact ⟨hl, realMat_add_of _ _ _ _ _ hv⟩
  · intro t ht
    obtain ⟨i, j, rfl⟩ := idx_split ht
    have := hfit i j
    simpa [Matrix.add_apply, toMat_apply] using this

theorem _root_.Spec.Fixmat.R22_proof : Spec.Fixmat.R22 := by
  intro a b r c ha hb v hv
  exact realMat_add_of _ _ _ _ _ (mat_add_exact a b r c ha hb v hv).2

theorem _root_.Spec.Fixmat.R15_proof : Spec.Fixmat.R15 := by
  intro a r c ha
  have hz : ∀ t, ent (zeroLike a).val t = 0 := by
    intro t; simp [zeroLike, ent, List.getD_eq_getElem?_getD]
  have hzs : Shape (zeroLike a) r c := by simp [Shape, zeroLike] at *; exact ha
  apply WP.spec_mono (mat_add_total a (zeroLike a) r c ha hzs ?_)
  · rintro v ⟨hl, hv⟩
    apply list_ext_ent (by rw [hl, ha])
    intro t ht; rw [hv t (hl ▸ ht), hz]; simp
  · intro t _; rw [hz, add_zero]; exact ent_bounds _ _

theorem _root_.Spec.Fixmat.R13_proof : Spec.Fixmat.R13 := by
  intro a b r c ha hb
  have side : ∀ (x y : Slice I64), Shape x r c → Shape y r c → ∀ v, mat_add x y r c = ok v →
      mat_add y x r c ⦃ w => w.val = v.val ⦄ := by
    intro x y hx hy v hv
    obtain ⟨hl, he⟩ := mat_add_exact x y r c hx hy v hv
    apply WP.spec_mono (mat_add_total y x r c hy hx ?_)
    · rintro w ⟨hl', he'⟩
      apply list_ext_ent (by rw [hl, hl'])
      intro t ht; rw [he' t (hl' ▸ ht), he t (hl' ▸ ht), add_comm]
    · intro t ht; rw [add_comm, ← he t ht]; exact ent_bounds _ _
  exact ⟨side a b ha hb, side b a hb ha⟩

theorem _root_.Spec.Fixmat.R14_proof : Spec.Fixmat.R14 := by
  intro a b c r cols ha hb hc v hv w hw
  obtain ⟨ab, hab1, hv⟩ := bind_eq_ok' hv
  obtain ⟨bc, hbc1, hw⟩ := bind_eq_ok' hw
  obtain ⟨hl1, he1⟩ := mat_add_exact a b r cols ha hb ab hab1
  obtain ⟨hl2, he2⟩ := mat_add_exact b c r cols hb hc bc hbc1
  have hs1 : Shape (alloc.vec.Vec.deref ab) r cols := by simpa [Shape, alloc.vec.Vec.deref] using hl1
  have hs2 : Shape (alloc.vec.Vec.deref bc) r cols := by simpa [Shape, alloc.vec.Vec.deref] using hl2
  obtain ⟨hl3, he3⟩ := mat_add_exact _ c r cols hs1 hc v hv
  obtain ⟨hl4, he4⟩ := mat_add_exact a _ r cols ha hs2 w hw
  apply list_ext_ent (by rw [hl3, hl4])
  intro t ht
  rw [hl3] at ht
  rw [he3 t ht, he4 t ht]
  simp only [alloc.vec.Vec.deref, Slice.from_val]
  rw [he1 t ht, he2 t ht]; ring

/-! ## Index arithmetic -/

theorem idx_inj {c a a' i i' : ℕ} (hi : i < c) (hi' : i' < c) (h : a * c + i = a' * c + i') :
    a = a' ∧ i = i' := by
  have hc : 0 < c := by omega
  have k1 : (a * c + i) / c = a := by
    rw [Nat.mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt hi, Nat.add_zero]
  have k2 : (a' * c + i') / c = a' := by
    rw [Nat.mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt hi', Nat.add_zero]
  have m1 : (a * c + i) % c = i := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  have m2 : (a' * c + i') % c = i' := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi']
  exact ⟨by rw [← k1, ← k2, h], by rw [← m1, ← m2, h]⟩

/-- "`out` holds the first `len` entries of the row-major `R × C` matrix `f`": generic
invariant for the nested output loops (transpose, identity, mul). -/
def Filled (out : List I64) (len C : ℕ) (f : ℕ → ℕ → ℤ) : Prop :=
  out.length = len ∧ ∀ i j, j < C → i * C + j < len → ent out (i * C + j) = f i j

theorem Filled.push {out : List I64} {C : ℕ} {f : ℕ → ℕ → ℤ} {i j : ℕ} {x : I64}
    (h : Filled out (i * C + j) C f) (hj : j < C) (hx : x.val = f i j) :
    Filled (out ++ [x]) (i * C + j + 1) C f := by
  obtain ⟨hl, hf⟩ := h
  refine ⟨by simp [hl], ?_⟩
  intro i' j' hj' hlt
  rw [ent_push]
  split
  · exact hf i' j' hj' (by omega)
  · split
    · rename_i h1 h2
      obtain ⟨rfl, rfl⟩ := idx_inj hj' hj (by rw [h2, hl])
      exact hx
    · rename_i h1 h2; omega

theorem Filled.row {out : List I64} {C : ℕ} {f : ℕ → ℕ → ℤ} {i : ℕ}
    (h : Filled out (i * C + C) C f) : Filled out ((i + 1) * C) C f := by
  rw [show (i + 1) * C = i * C + C by ring]; exact h

theorem Filled.ent {out : List I64} {R C : ℕ} {f : ℕ → ℕ → ℤ} (h : Filled out (R * C) C f)
    {i j : ℕ} (hi : i < R) (hj : j < C) : ent out (i * C + j) = f i j :=
  h.2 i j hj (idx_lt hi hj)

/-! ## `mat_transpose` -/

theorem mat_transpose_inner (a : Slice I64) (rows cols j : Usize) (out : alloc.vec.Vec I64)
    (i : Usize) (ha : a.val.length = rows.val * cols.val) (hj : j.val < cols.val)
    (hi : i.val ≤ rows.val)
    (hout : Filled out.val (j.val * rows.val + i.val) rows.val
      (fun j' i' => ent a.val (i' * cols.val + j'))) :
    mat_transpose_loop0_loop0 a rows cols out j i ⦃ v =>
      Filled v.val ((j.val + 1) * rows.val) rows.val (fun j' i' => ent a.val (i' * cols.val + j')) ⦄ := by
  unfold mat_transpose_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : alloc.vec.Vec I64 × Usize) => rows.val - p.2.val)
    (inv := fun (p : alloc.vec.Vec I64 × Usize) => p.2.val ≤ rows.val ∧
      Filled p.1.val (j.val * rows.val + p.2.val) rows.val (fun j' i' => ent a.val (i' * cols.val + j')))
  · rintro ⟨out, i⟩ ⟨hi, hout⟩
    simp only at hi hout
    simp only [mat_transpose_loop0_loop0.body]
    have hrc : rows.val * cols.val ≤ Usize.max := by have := a.property; scalar_tac
    split
    · rename_i hlt
      have hidx : i.val * cols.val + j.val < rows.val * cols.val := idx_lt (by scalar_tac) hj
      have hm : i.val * cols.val ≤ Usize.max := by
        have := Nat.mul_le_mul_right cols.val (show i.val ≤ rows.val by scalar_tac); omega
      step as ⟨ p, hp ⟩
      step as ⟨ q, hq ⟩
      step as ⟨ x, hx ⟩
      have hlen : out.val.length < Usize.max := by
        have h1 := hout.1
        have : j.val * rows.val + i.val < rows.val * cols.val := by
          rw [Nat.mul_comm rows.val]; exact idx_lt hj (by scalar_tac)
        omega
      step as ⟨ out1, hout1 ⟩
      step as ⟨ i1, hi1 ⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hout1, hi1, ← Nat.add_assoc]
      apply Filled.push hout (by scalar_tac)
      rw [hx, ← ent_eq_getElem (by scalar_tac)]; congr 1; scalar_tac
    · simp only [WP.spec_ok]
      have : i.val = rows.val := by scalar_tac
      rw [this] at hout; exact hout.row
  · exact ⟨hi, hout⟩

theorem mat_transpose_outer (a : Slice I64) (rows cols : Usize) (out : alloc.vec.Vec I64)
    (j : Usize) (ha : a.val.length = rows.val * cols.val) (hj : j.val ≤ cols.val)
    (hout : Filled out.val (j.val * rows.val) rows.val
      (fun j' i' => ent a.val (i' * cols.val + j'))) :
    mat_transpose_loop0 a rows cols out j ⦃ v =>
      Filled v.val (cols.val * rows.val) rows.val (fun j' i' => ent a.val (i' * cols.val + j')) ⦄ := by
  unfold mat_transpose_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : alloc.vec.Vec I64 × Usize) => cols.val - p.2.val)
    (inv := fun (p : alloc.vec.Vec I64 × Usize) => p.2.val ≤ cols.val ∧
      Filled p.1.val (p.2.val * rows.val) rows.val (fun j' i' => ent a.val (i' * cols.val + j')))
  · rintro ⟨out, j⟩ ⟨hj, hout⟩
    simp only at hj hout
    simp only [mat_transpose_loop0.body]
    split
    · apply WP.spec_bind (mat_transpose_inner a rows cols j out 0#usize ha (by scalar_tac) (by simp)
          (by simpa using hout))
      intro out1 hout1
      step as ⟨ j1, hj1 ⟩
      exact ⟨by scalar_tac, by rw [hj1]; exact hout1, by scalar_tac⟩
    · simp only [WP.spec_ok]
      have : j.val = cols.val := by scalar_tac
      rw [this] at hout; exact hout
  · exact ⟨hj, hout⟩

theorem mat_transpose_spec (a : Slice I64) (r c : Usize) (ha : Shape a r c) :
    mat_transpose a r c ⦃ v =>
      Filled v.val (c.val * r.val) r.val (fun j' i' => ent a.val (i' * c.val + j')) ⦄ := by
  unfold mat_transpose
  exact mat_transpose_outer a r c _ _ ha (by simp) ⟨by simp, by simp⟩

theorem _root_.Spec.Fixmat.R9_proof : Spec.Fixmat.R9 := by
  intro a r c ha
  apply WP.spec_mono (mat_transpose_spec a r c ha)
  intro v hv
  refine ⟨hv.1, ?_⟩
  ext i j
  simp only [Matrix.transpose_apply, realMat_apply, hv.ent i.isLt j.isLt]

theorem _root_.Spec.Fixmat.R19_proof : Spec.Fixmat.R19 := by
  intro a r c ha
  apply WP.spec_bind (mat_transpose_spec a r c ha)
  intro t ht
  have hts : Shape (alloc.vec.Vec.deref t) c r := by
    simp [Shape, alloc.vec.Vec.deref, ht.1]
  apply WP.spec_mono (mat_transpose_spec _ c r hts)
  intro v hv
  apply list_ext_ent (by rw [hv.1, ha, Nat.mul_comm])
  intro x hx
  rw [hv.1] at hx
  obtain ⟨i, j, rfl⟩ := idx_split hx
  rw [hv.ent i.isLt j.isLt]
  simp only [alloc.vec.Vec.deref, Slice.from_val]
  exact ht.ent j.isLt i.isLt

/-! ## `ONE`, `mat_identity` -/

@[step] theorem ONE_spec : fixmat.ONE ⦃ o => o.val = 65536 ⦄ := by
  rw [fixmat.ONE]; step*

theorem _root_.Spec.Fixmat.R2_proof : Spec.Fixmat.R2 := by
  refine ⟨by unfold fixmat.FRAC_BITS; rfl, ?_⟩
  apply WP.spec_mono ONE_spec
  intro o ho; refine ⟨ho, ?_⟩; unfold toReal; rw [ho]; norm_num

def idEnt (i j : ℕ) : ℤ := if i = j then 65536 else 0

theorem mat_identity_inner (n i : Usize) (out : alloc.vec.Vec I64) (j : Usize)
    (hn : n.val * n.val ≤ Usize.max) (hi : i.val < n.val) (hj : j.val ≤ n.val)
    (hout : Filled out.val (i.val * n.val + j.val) n.val idEnt) :
    mat_identity_loop0_loop0 n out i j ⦃ v => Filled v.val ((i.val + 1) * n.val) n.val idEnt ⦄ := by
  unfold mat_identity_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : alloc.vec.Vec I64 × Usize) => n.val - p.2.val)
    (inv := fun (p : alloc.vec.Vec I64 × Usize) => p.2.val ≤ n.val ∧
      Filled p.1.val (i.val * n.val + p.2.val) n.val idEnt)
  · rintro ⟨out, j⟩ ⟨hj, hout⟩
    simp only at hj hout
    simp only [mat_identity_loop0_loop0.body]
    split
    · rename_i hlt
      have hlen : out.val.length < Usize.max := by
        have := idx_lt hi (show j.val < n.val by scalar_tac); rw [hout.1]; omega
      split
      · rename_i heq
        step as ⟨ o, ho ⟩
        step as ⟨ out1, hout1 ⟩
        step as ⟨ j1, hj1 ⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hout1, hj1, ← Nat.add_assoc]
        apply Filled.push hout (by scalar_tac)
        simp [idEnt, ho, heq]
      · rename_i hne
        step as ⟨ out1, hout1 ⟩
        step as ⟨ j1, hj1 ⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hout1, hj1, ← Nat.add_assoc]
        apply Filled.push hout (by scalar_tac)
        have : i.val ≠ j.val := fun h => hne (by scalar_tac)
        simp [idEnt, this]
    · simp only [WP.spec_ok]
      have : j.val = n.val := by scalar_tac
      rw [this] at hout; exact hout.row
  · exact ⟨hj, hout⟩

theorem mat_identity_spec (n : Usize) (hn : n.val * n.val ≤ Usize.max) :
    mat_identity n ⦃ v => Filled v.val (n.val * n.val) n.val idEnt ⦄ := by
  unfold mat_identity mat_identity_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : alloc.vec.Vec I64 × Usize) => n.val - p.2.val)
    (inv := fun (p : alloc.vec.Vec I64 × Usize) => p.2.val ≤ n.val ∧
      Filled p.1.val (p.2.val * n.val) n.val idEnt)
  · rintro ⟨out, i⟩ ⟨hi, hout⟩
    simp only at hi hout
    simp only [mat_identity_loop0.body]
    split
    · apply WP.spec_bind (mat_identity_inner n i out 0#usize hn (by scalar_tac) (by simp)
          (by simpa using hout))
      intro out1 hout1
      step as ⟨ i1, hi1 ⟩
      exact ⟨by scalar_tac, by rw [hi1]; exact hout1, by scalar_tac⟩
    · simp only [WP.spec_ok]
      have : i.val = n.val := by scalar_tac
      rw [this] at hout; exact hout
  · exact ⟨by simp, by simp, by simp⟩

theorem _root_.Spec.Fixmat.R10_proof : Spec.Fixmat.R10 := by
  intro n hn
  apply WP.spec_mono (mat_identity_spec n hn)
  intro v hv
  refine ⟨hv.1, ?_⟩
  ext i j
  rw [realMat_apply, hv.ent i.isLt j.isLt, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp [idEnt]; norm_num
  · have : i.val ≠ j.val := fun h' => h (Fin.ext h')
    simp [idEnt, this, h]

/-! ## `dot` -/

/-- Exact partial dot product `Σ_{l<L} A[i][l]·B[l][j]` of row `i` of `a` (`·×k`) and column `j`
of `b` (`k×n`), as raw integers. -/
def psum (a b : List I64) (i j k n L : ℕ) : ℤ :=
  ∑ l ∈ Finset.range L, ent a (i * k + l) * ent b (l * n + j)

def Fits128 (x : ℤ) : Prop := I128.min ≤ x ∧ x ≤ I128.max

/-- `dot` succeeds exactly when every prefix sum fits in `i128` and the rounded result fits in
`i64`. -/
def DotOk (a b : List I64) (i j k n : ℕ) : Prop :=
  (∀ L ≤ k, Fits128 (psum a b i j k n L)) ∧
  I64.min ≤ psum a b i j k n k / 65536 ∧ psum a b i j k n k / 65536 ≤ I64.max

theorem i64_mul_bounds (x y : I64) : I128.min ≤ x.val * y.val ∧ x.val * y.val ≤ I128.max := by
  have hx1 : -2^63 ≤ x.val := by scalar_tac
  have hx2 : x.val ≤ 2^63 - 1 := by scalar_tac
  have hy1 : -2^63 ≤ y.val := by scalar_tac
  have hy2 : y.val ≤ 2^63 - 1 := by scalar_tac
  have : I128.min = -2^127 := by scalar_tac
  have : I128.max = 2^127 - 1 := by scalar_tac
  constructor <;> nlinarith

@[step] theorem cast_i64_i128 (x : I64) : lift (IScalar.cast .I128 x) ⦃ y => y.val = x.val ⦄ := by
  apply IScalar.cast_inBounds_spec
  have h1 : -2^63 ≤ x.val := by scalar_tac
  have h2 : x.val ≤ 2^63 - 1 := by scalar_tac
  simp only [IScalar.min, IScalar.max, IScalarTy.numBits]
  constructor <;> omega

theorem psum_succ (a b : List I64) (i j k n L : ℕ) :
    psum a b i j k n (L + 1) = psum a b i j k n L + ent a (i * k + L) * ent b (L * n + j) := by
  simp [psum, Finset.sum_range_succ]

theorem dot_loop_spec (a b : Slice I64) (i j k n : Usize) (m : ℕ) (acc : I128) (l : Usize)
    (ha : a.val.length = m * k.val) (hb : b.val.length = k.val * n.val)
    (hi : i.val < m) (hj : j.val < n.val) (hl : l.val ≤ k.val)
    (hacc : acc.val = psum a.val b.val i.val j.val k.val n.val l.val)
    (hfit : ∀ L ≤ k.val, Fits128 (psum a.val b.val i.val j.val k.val n.val L)) :
    dot_loop a b i j k n acc l ⦃ r => r.val = psum a.val b.val i.val j.val k.val n.val k.val ⦄ := by
  unfold dot_loop
  apply loop.spec_decr_nat
    (measure := fun (p : I128 × Usize) => k.val - p.2.val)
    (inv := fun (p : I128 × Usize) => p.2.val ≤ k.val ∧
      p.1.val = psum a.val b.val i.val j.val k.val n.val p.2.val)
  · rintro ⟨acc, l⟩ ⟨hl, hacc⟩
    simp only at hl hacc
    simp only [dot_loop.body]
    split
    · rename_i hlt
      have hia : i.val * k.val + l.val < a.val.length := ha ▸ idx_lt hi (by scalar_tac)
      have hib : l.val * n.val + j.val < b.val.length := hb ▸ idx_lt (by scalar_tac) hj
      have hamax := a.property
      have hbmax := b.property
      step as ⟨ p1, hp1 ⟩
      step as ⟨ p2, hp2 ⟩
      step as ⟨ x, hx ⟩
      step as ⟨ x', hx' ⟩
      step as ⟨ p3, hp3 ⟩
      step as ⟨ p4, hp4 ⟩
      step as ⟨ y, hy ⟩
      step as ⟨ y', hy' ⟩
      have hm := i64_mul_bounds x y
      step as ⟨ z, hz ⟩
      have hxa : x.val = ent a.val (i.val * k.val + l.val) := by
        rw [ent_eq_getElem hia, hx]; congr 2; scalar_tac
      have hyb : y.val = ent b.val (l.val * n.val + j.val) := by
        rw [ent_eq_getElem hib, hy]; congr 2; scalar_tac
      have hsucc : acc.val + z.val = psum a.val b.val i.val j.val k.val n.val (l.val + 1) := by
        rw [psum_succ, hacc, hz, hx', hy', hxa, hyb]
      have hf := hfit (l.val + 1) (by scalar_tac)
      step as ⟨ acc1, hacc1 ⟩
      step as ⟨ l1, hl1 ⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hacc1, hsucc, hl1]
    · simp only [WP.spec_ok]
      have : l.val = k.val := by scalar_tac
      rw [hacc, this]
  · exact ⟨hl, hacc⟩

@[step] theorem massert_spec' (b : Prop) [Decidable b] (h : b) : massert b ⦃ _ => True ⦄ := by
  simp [massert, h]

theorem massert_eq_ok {b : Prop} [Decidable b] {u : Unit} (h : massert b = ok u) : b := by
  unfold massert at h; split at h
  · assumption
  · simp at h

theorem FRAC_BITS_val : fixmat.FRAC_BITS.val = 16 := by unfold fixmat.FRAC_BITS; rfl

theorem shr16 (x : I128) (r : I128) (h : r.val = x.val >>> fixmat.FRAC_BITS.val) :
    r.val = x.val / 65536 := by
  rw [h, FRAC_BITS_val, Int.shiftRight_eq_div_pow]; norm_num

theorem cast_i128_i64_val (r : I128) (h1 : I64.min ≤ r.val) (h2 : r.val ≤ I64.max) :
    (IScalar.cast .I64 r).val = r.val := by
  rw [IScalar.cast_val_eq]
  have : I64.min = -2^63 := by scalar_tac
  have : I64.max = 2^63 - 1 := by scalar_tac
  apply Int.bmod_eq_of_le <;> simp [IScalarTy.numBits] <;> omega

theorem dot_spec (a b : Slice I64) (i j k n : Usize) (m : ℕ)
    (ha : a.val.length = m * k.val) (hb : b.val.length = k.val * n.val)
    (hi : i.val < m) (hj : j.val < n.val) (hok : DotOk a.val b.val i.val j.val k.val n.val) :
    dot a b i j k n ⦃ r => r.val = psum a.val b.val i.val j.val k.val n.val k.val / 65536 ⦄ := by
  unfold dot
  apply WP.spec_bind (dot_loop_spec a b i j k n m _ _ ha hb hi hj (by simp) (by simp [psum]) hok.1)
  intro acc hacc
  have hfb : fixmat.FRAC_BITS.val < 128 := by rw [FRAC_BITS_val]; omega
  step as ⟨ r, hr ⟩
  have hr' := shr16 acc r hr
  rw [hacc] at hr'
  have hmin : I64.min = -2^63 := by scalar_tac
  have hmax : I64.max = 2^63 - 1 := by scalar_tac
  have hMAX : core.num.I64.MAX.val = 2^63 - 1 := by
    unfold core.num.I64.MAX IScalar.ofInt; rw [IScalar.ofInt_val_eq]; rfl
  have hMIN : core.num.I64.MIN.val = -2^63 := by
    unfold core.num.I64.MIN IScalar.ofInt; rw [IScalar.ofInt_val_eq]; rfl
  obtain ⟨_, h1, h2⟩ := hok
  step as ⟨ mx, hmx ⟩
  apply WP.spec_bind (massert_spec' _ (by intro h; have := h; scalar_tac))
  intro _ _
  step as ⟨ mn, hmn ⟩
  apply WP.spec_bind (massert_spec' _ (by intro h; scalar_tac))
  intro _ _
  simp only [WP.spec_ok]
  rw [cast_i128_i64_val r (by rw [hr']; exact h1) (by rw [hr']; exact h2), hr']

theorem dot_loop_partial (a b : Slice I64) (i j k n : Usize) (m : ℕ) (acc : I128) (l : Usize)
    (ha : a.val.length = m * k.val) (hb : b.val.length = k.val * n.val)
    (hi : i.val < m) (hj : j.val < n.val) (hl : l.val ≤ k.val)
    (hacc : acc.val = psum a.val b.val i.val j.val k.val n.val l.val)
    (hfit : ∀ L ≤ l.val, Fits128 (psum a.val b.val i.val j.val k.val n.val L)) :
    ∀ r, dot_loop a b i j k n acc l = ok r →
      r.val = psum a.val b.val i.val j.val k.val n.val k.val ∧
      ∀ L ≤ k.val, Fits128 (psum a.val b.val i.val j.val k.val n.val L) := by
  unfold dot_loop
  refine loop_partial
    (measure := fun (p : I128 × Usize) => k.val - p.2.val)
    (inv := fun (p : I128 × Usize) => p.2.val ≤ k.val ∧
      p.1.val = psum a.val b.val i.val j.val k.val n.val p.2.val ∧
      ∀ L ≤ p.2.val, Fits128 (psum a.val b.val i.val j.val k.val n.val L))
    (post := fun (r : I128) => r.val = psum a.val b.val i.val j.val k.val n.val k.val ∧
      ∀ L ≤ k.val, Fits128 (psum a.val b.val i.val j.val k.val n.val L)) _ ?_ (acc, l) ?_
  · rintro ⟨acc, l⟩ ⟨hl, hacc, hfit⟩ r hr
    simp only at hl hacc hfit
    simp only [dot_loop.body] at hr
    split at hr
    · rename_i hlt
      have hia : i.val * k.val + l.val < a.val.length := ha ▸ idx_lt hi (by scalar_tac)
      have hib : l.val * n.val + j.val < b.val.length := hb ▸ idx_lt (by scalar_tac) hj
      have hamax := a.property
      have hbmax := b.property
      obtain ⟨p1, e, hr⟩ := bind_eq_ok' hr
      have hp1 := of_spec_eq_ok (Usize.mul_spec (by scalar_tac)) e
      obtain ⟨p2, e, hr⟩ := bind_eq_ok' hr
      have hp2 := of_spec_eq_ok (Usize.add_spec (by scalar_tac)) e
      obtain ⟨x, e, hr⟩ := bind_eq_ok' hr
      have hx := of_spec_eq_ok (Slice.index_usize_spec a p2 (by scalar_tac)) e
      obtain ⟨x', e, hr⟩ := bind_eq_ok' hr
      have hx' := of_spec_eq_ok (cast_i64_i128 x) e
      obtain ⟨p3, e, hr⟩ := bind_eq_ok' hr
      have hp3 := of_spec_eq_ok (Usize.mul_spec (by scalar_tac)) e
      obtain ⟨p4, e, hr⟩ := bind_eq_ok' hr
      have hp4 := of_spec_eq_ok (Usize.add_spec (by scalar_tac)) e
      obtain ⟨y, e, hr⟩ := bind_eq_ok' hr
      have hy := of_spec_eq_ok (Slice.index_usize_spec b p4 (by scalar_tac)) e
      obtain ⟨y', e, hr⟩ := bind_eq_ok' hr
      have hy' := of_spec_eq_ok (cast_i64_i128 y) e
      have hm := i64_mul_bounds x y
      obtain ⟨z, e, hr⟩ := bind_eq_ok' hr
      have hz := of_spec_eq_ok (I128.mul_spec (by scalar_tac) (by scalar_tac)) e
      obtain ⟨acc1, e, hr⟩ := bind_eq_ok' hr
      obtain ⟨hacc1, hf1, hf2⟩ := I128_add_eq_ok e
      obtain ⟨l1, e, hr⟩ := bind_eq_ok' hr
      have hl1' := of_spec_eq_ok (Usize.add_spec (by scalar_tac)) e
      have hl1 : l1.val = l.val + 1 := by scalar_tac
      have hr' := Result.ok_injective hr; subst hr'
      simp only
      have hxa : x.val = ent a.val (i.val * k.val + l.val) := by
        rw [ent_eq_getElem hia, hx]; congr 2; scalar_tac
      have hyb : y.val = ent b.val (l.val * n.val + j.val) := by
        rw [ent_eq_getElem hib, hy]; congr 2; scalar_tac
      have hsucc : acc.val + z.val = psum a.val b.val i.val j.val k.val n.val (l.val + 1) := by
        rw [psum_succ, hacc, hz, hx', hy', hxa, hyb]
      refine ⟨⟨by scalar_tac, by rw [hacc1, hsucc, hl1], ?_⟩, by scalar_tac⟩
      intro L hL
      rw [hl1] at hL
      rcases Nat.lt_or_eq_of_le hL with h | h
      · exact hfit L (by omega)
      · rw [h, ← hsucc]; exact ⟨hf1, hf2⟩
    · have hr' := Result.ok_injective hr; subst hr'
      simp only
      have : l.val = k.val := by scalar_tac
      rw [this] at hacc hfit
      exact ⟨hacc, hfit⟩
  · exact ⟨hl, hacc, hfit⟩

theorem dot_partial (a b : Slice I64) (i j k n : Usize) (m : ℕ)
    (ha : a.val.length = m * k.val) (hb : b.val.length = k.val * n.val)
    (hi : i.val < m) (hj : j.val < n.val) :
    ∀ r, dot a b i j k n = ok r → DotOk a.val b.val i.val j.val k.val n.val ∧
      r.val = psum a.val b.val i.val j.val k.val n.val k.val / 65536 := by
  intro r hr
  unfold dot at hr
  obtain ⟨acc, e, hr⟩ := bind_eq_ok' hr
  obtain ⟨hacc, hfit⟩ := dot_loop_partial a b i j k n m _ _ ha hb hi hj (by simp) (by simp [psum])
    (by intro L hL; have : L = 0 := by simpa using hL
        subst this; simp [psum, Fits128]; constructor <;> scalar_tac) acc e
  have hfb : fixmat.FRAC_BITS.val < 128 := by rw [FRAC_BITS_val]; omega
  obtain ⟨s, e, hr⟩ := bind_eq_ok' hr
  have hs := shr16 acc s (of_spec_eq_ok (I128.ShiftRight_spec acc _ hfb) e).1
  rw [hacc] at hs
  have hMAX : core.num.I64.MAX.val = 2^63 - 1 := by
    unfold core.num.I64.MAX IScalar.ofInt; rw [IScalar.ofInt_val_eq]; rfl
  have hMIN : core.num.I64.MIN.val = -2^63 := by
    unfold core.num.I64.MIN IScalar.ofInt; rw [IScalar.ofInt_val_eq]; rfl
  have hmin : I64.min = -2^63 := by scalar_tac
  have hmax : I64.max = 2^63 - 1 := by scalar_tac
  obtain ⟨mx, e, hr⟩ := bind_eq_ok' hr
  have hmx := of_spec_eq_ok (cast_i64_i128 _) e
  obtain ⟨u, e, hr⟩ := bind_eq_ok' hr
  have h1 := massert_eq_ok e
  obtain ⟨mn, e, hr⟩ := bind_eq_ok' hr
  have hmn := of_spec_eq_ok (cast_i64_i128 _) e
  obtain ⟨u, e, hr⟩ := bind_eq_ok' hr
  have h2 := massert_eq_ok e
  have hr' := Result.ok_injective hr; subst hr'
  have lo : I64.min ≤ s.val := by
    have : ¬ s.val < mn.val := fun h => h2 h
    rw [hmn, hMIN] at this; omega
  have hi' : s.val ≤ I64.max := by
    have : ¬ s.val > mx.val := fun h => h1 h
    rw [hmx, hMAX] at this; omega
  refine ⟨⟨hfit, by rw [← hs]; exact lo, by rw [← hs]; exact hi'⟩, ?_⟩
  rw [cast_i128_i64_val s lo hi', hs]

/-! ## `mat_mul` -/

def mulF (a b : List I64) (k n : ℕ) (i j : ℕ) : ℤ := psum a b i j k n k / 65536

/-- Every entry produced so far had a successful `dot`. -/
def AllOk (a b : List I64) (k n len : ℕ) : Prop :=
  ∀ i j, j < n → i * n + j < len → DotOk a b i j k n

theorem AllOk.push {a b : List I64} {k n i j : ℕ} (h : AllOk a b k n (i * n + j)) (hj : j < n)
    (hd : DotOk a b i j k n) : AllOk a b k n (i * n + j + 1) := by
  intro i' j' hj' hlt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h' | h'
  · exact h i' j' hj' h'
  · obtain ⟨rfl, rfl⟩ := idx_inj hj' hj h'; exact hd

theorem mat_mul_inner (a b : Slice I64) (m : ℕ) (k n : Usize) (out : alloc.vec.Vec I64) (i j : Usize)
    (ha : a.val.length = m * k.val) (hb : b.val.length = k.val * n.val) (hmn : m * n.val ≤ Usize.max)
    (hi : i.val < m) (hj : j.val ≤ n.val)
    (hall : ∀ i' < m, ∀ j' < n.val, DotOk a.val b.val i' j' k.val n.val)
    (hout : Filled out.val (i.val * n.val + j.val) n.val (mulF a.val b.val k.val n.val)) :
    mat_mul_loop0_loop0 a b k n out i j ⦃ v =>
      Filled v.val ((i.val + 1) * n.val) n.val (mulF a.val b.val k.val n.val) ⦄ := by
  unfold mat_mul_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : alloc.vec.Vec I64 × Usize) => n.val - p.2.val)
    (inv := fun (p : alloc.vec.Vec I64 × Usize) => p.2.val ≤ n.val ∧
      Filled p.1.val (i.val * n.val + p.2.val) n.val (mulF a.val b.val k.val n.val))
  · rintro ⟨out, j⟩ ⟨hj, hout⟩
    simp only at hj hout
    simp only [mat_mul_loop0_loop0.body]
    split
    · rename_i hlt
      apply WP.spec_bind (dot_spec a b i j k n m ha hb hi (by scalar_tac) (hall _ hi _ (by scalar_tac)))
      intro x hx
      have hlen : out.val.length < Usize.max := by
        have := idx_lt hi (show j.val < n.val by scalar_tac); rw [hout.1]; omega
      step as ⟨ out1, hout1 ⟩
      step as ⟨ j1, hj1 ⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hout1, hj1, ← Nat.add_assoc]
      exact Filled.push hout (by scalar_tac) hx
    · simp only [WP.spec_ok]
      have : j.val = n.val := by scalar_tac
      rw [this] at hout; exact hout.row
  · exact ⟨hj, hout⟩

theorem mat_mul_spec (a b : Slice I64) (m k n : Usize)
    (ha : Shape a m k) (hb : Shape b k n) (hmn : m.val * n.val ≤ Usize.max)
    (hall : ∀ i < m.val, ∀ j < n.val, DotOk a.val b.val i j k.val n.val) :
    mat_mul a b m k n ⦃ v =>
      Filled v.val (m.val * n.val) n.val (mulF a.val b.val k.val n.val) ⦄ := by
  unfold mat_mul mat_mul_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : alloc.vec.Vec I64 × Usize) => m.val - p.2.val)
    (inv := fun (p : alloc.vec.Vec I64 × Usize) => p.2.val ≤ m.val ∧
      Filled p.1.val (p.2.val * n.val) n.val (mulF a.val b.val k.val n.val))
  · rintro ⟨out, i⟩ ⟨hi, hout⟩
    simp only at hi hout
    simp only [mat_mul_loop0.body]
    split
    · apply WP.spec_bind (mat_mul_inner a b m.val k n out i 0#usize ha hb hmn (by scalar_tac)
        (by simp) hall (by simpa using hout))
      intro out1 hout1
      step as ⟨ i1, hi1 ⟩
      exact ⟨by scalar_tac, by rw [hi1]; exact hout1, by scalar_tac⟩
    · simp only [WP.spec_ok]
      have : i.val = m.val := by scalar_tac
      rw [this] at hout; exact hout
  · exact ⟨by simp, by simp, by simp⟩

theorem mat_mul_inner_partial (a b : Slice I64) (m : ℕ) (k n : Usize) (out : alloc.vec.Vec I64)
    (i j : Usize) (ha : a.val.length = m * k.val) (hb : b.val.length = k.val * n.val)
    (hi : i.val < m) (hj : j.val ≤ n.val)
    (hout : Filled out.val (i.val * n.val + j.val) n.val (mulF a.val b.val k.val n.val))
    (hok : AllOk a.val b.val k.val n.val (i.val * n.val + j.val)) :
    ∀ v, mat_mul_loop0_loop0 a b k n out i j = ok v →
      Filled v.val ((i.val + 1) * n.val) n.val (mulF a.val b.val k.val n.val) ∧
      AllOk a.val b.val k.val n.val ((i.val + 1) * n.val) := by
  unfold mat_mul_loop0_loop0
  refine loop_partial
    (measure := fun (p : alloc.vec.Vec I64 × Usize) => n.val - p.2.val)
    (inv := fun (p : alloc.vec.Vec I64 × Usize) => p.2.val ≤ n.val ∧
      Filled p.1.val (i.val * n.val + p.2.val) n.val (mulF a.val b.val k.val n.val) ∧
      AllOk a.val b.val k.val n.val (i.val * n.val + p.2.val))
    (post := fun (v : alloc.vec.Vec I64) =>
      Filled v.val ((i.val + 1) * n.val) n.val (mulF a.val b.val k.val n.val) ∧
      AllOk a.val b.val k.val n.val ((i.val + 1) * n.val)) _ ?_ (out, j) ?_
  · rintro ⟨out, j⟩ ⟨hj, hout, hok⟩ r hr
    simp only at hj hout hok
    simp only [mat_mul_loop0_loop0.body] at hr
    split at hr
    · rename_i hlt
      obtain ⟨x, e, hr⟩ := bind_eq_ok' hr
      obtain ⟨hd, hx⟩ := dot_partial a b i j k n m ha hb hi (by scalar_tac) x e
      obtain ⟨out1, e, hr⟩ := bind_eq_ok' hr
      have hout1 : out1.val = out.val ++ [x] := by
        unfold alloc.vec.Vec.push at e
        dsimp only at e
        split at e
        · have := Result.ok_injective e; subst this; simp [List.concat_eq_append]
        · simp at e
      obtain ⟨j1, e, hr⟩ := bind_eq_ok' hr
      have hj1' := of_spec_eq_ok (Usize.add_spec (by
        have := out1.property; rw [hout1] at this; simp at this
        scalar_tac)) e
      have hj1 : j1.val = j.val + 1 := by scalar_tac
      have hr' := Result.ok_injective hr; subst hr'
      simp only
      refine ⟨⟨by scalar_tac, ?_, ?_⟩, by scalar_tac⟩
      · rw [hout1, hj1, ← Nat.add_assoc]; exact Filled.push hout (by scalar_tac) hx
      · rw [hj1, ← Nat.add_assoc]; exact hok.push (by scalar_tac) hd
    · have hr' := Result.ok_injective hr; subst hr'
      simp only
      have : j.val = n.val := by scalar_tac
      rw [this] at hout hok
      refine ⟨hout.row, ?_⟩
      rw [show (i.val + 1) * n.val = i.val * n.val + n.val by ring]; exact hok
  · exact ⟨hj, hout, hok⟩

theorem mat_mul_partial (a b : Slice I64) (m k n : Usize) (ha : Shape a m k) (hb : Shape b k n) :
    ∀ v, mat_mul a b m k n = ok v →
      Filled v.val (m.val * n.val) n.val (mulF a.val b.val k.val n.val) ∧
      ∀ i < m.val, ∀ j < n.val, DotOk a.val b.val i j k.val n.val := by
  intro v hv
  unfold mat_mul mat_mul_loop0 at hv
  have h := loop_partial
    (measure := fun (p : alloc.vec.Vec I64 × Usize) => m.val - p.2.val)
    (inv := fun (p : alloc.vec.Vec I64 × Usize) => p.2.val ≤ m.val ∧
      Filled p.1.val (p.2.val * n.val) n.val (mulF a.val b.val k.val n.val) ∧
      AllOk a.val b.val k.val n.val (p.2.val * n.val))
    (post := fun (v : alloc.vec.Vec I64) =>
      Filled v.val (m.val * n.val) n.val (mulF a.val b.val k.val n.val) ∧
      AllOk a.val b.val k.val n.val (m.val * n.val)) _ ?_ _
      ⟨by simp, ⟨by simp, fun _ _ _ h => by simp at h⟩, fun _ _ _ h => by simp at h⟩ v hv
  · exact ⟨h.1, fun i hi j hj => h.2 i j hj (idx_lt hi hj)⟩
  · rintro ⟨out, i⟩ ⟨hi, hout, hok⟩ r hr
    simp only at hi hout hok
    simp only [mat_mul_loop0.body] at hr
    split at hr
    · obtain ⟨out1, e, hr⟩ := bind_eq_ok' hr
      obtain ⟨hout1, hok1⟩ := mat_mul_inner_partial a b m.val k n out i 0#usize ha hb
        (by scalar_tac) (by simp) (by simpa using hout) (by simpa using hok) out1 e
      obtain ⟨i1, e, hr⟩ := bind_eq_ok' hr
      have hi1' := of_spec_eq_ok (Usize.add_spec (by scalar_tac)) e
      have hi1 : i1.val = i.val + 1 := by scalar_tac
      have hr' := Result.ok_injective hr; subst hr'
      simp only
      exact ⟨⟨by scalar_tac, by rw [hi1]; exact hout1, by rw [hi1]; exact hok1⟩, by scalar_tac⟩
    · have hr' := Result.ok_injective hr; subst hr'
      simp only
      have : i.val = m.val := by scalar_tac
      rw [this] at hout hok
      exact ⟨hout, hok⟩

/-! ## Multiplication: R11, R21 -/

theorem realMul_apply (a b : List I64) (m k n : ℕ) (i : Fin m) (j : Fin n) :
    (realMat a m k * realMat b k n) i j * 2 ^ 16 = (psum a b i.val j.val k n k : ℚ) / 65536 := by
  rw [Matrix.mul_apply]
  simp only [realMat_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun l => (ent a (i.val * k + l) : ℚ) / 2 ^ 16 * ((ent b (l * n + j.val) : ℚ) / 2 ^ 16)) k]
  unfold psum; push_cast
  rw [Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl; intros; ring

theorem floor_div65536 (x : ℤ) : ⌊(x : ℚ) / 65536⌋ = x / 65536 := by
  have : (x : ℚ) / 65536 = (x : ℚ) / ((65536 : ℕ) : ℚ) := by norm_num
  rw [this, Rat.floor_intCast_div_natCast]; rfl

theorem mul_entries (a b : Slice I64) (m k n : Usize) (v : alloc.vec.Vec I64)
    (hv : Filled v.val (m.val * n.val) n.val (mulF a.val b.val k.val n.val)) (i : Fin m.val) (j : Fin n.val) :
    toMat v.val m.val n.val i j =
      ⌊(realMat a.val m.val k.val * realMat b.val k.val n.val) i j * 2 ^ 16⌋ := by
  rw [toMat_apply, hv.ent i.isLt j.isLt, realMul_apply, floor_div65536]; rfl

theorem _root_.Spec.Fixmat.R11_proof : Spec.Fixmat.R11 := by
  intro a b m k n ha hb v hv
  obtain ⟨hf, _⟩ := mat_mul_partial a b m k n ha hb v hv
  exact ⟨hf.1, mul_entries a b m k n v hf⟩

theorem _root_.Spec.Fixmat.R21_proof : Spec.Fixmat.R21 := by
  intro a b m k n ha hb v hv i j
  have h := (Spec.Fixmat.R11_proof a b m k n ha hb v hv).2 i j
  have hr : realMat v.val m.val n.val i j = (toMat v.val m.val n.val i j : ℚ) / 2 ^ 16 := rfl
  set P := (realMat a.val m.val k.val * realMat b.val k.val n.val) i j
  have h1 := Int.floor_le (P * 2 ^ 16)
  have h2 := Int.lt_floor_add_one (P * 2 ^ 16)
  rw [← h] at h1 h2
  rw [hr]
  constructor
  · rw [div_le_iff₀ (by norm_num)]; exact h1
  · have : (toMat v.val m.val n.val i j : ℚ) / 2 ^ 16 + 1 / 2 ^ 16 =
        ((toMat v.val m.val n.val i j : ℚ) + 1) / 2 ^ 16 := by ring
    rw [this, lt_div_iff₀ (by norm_num)]; exact h2

/-! ## Identity laws: R16, R17 -/

theorem fits128_small (x : ℤ) (h1 : -2^80 ≤ x) (h2 : x ≤ 2^80) : Fits128 x := by
  have : I128.min = -2^127 := by scalar_tac
  have : I128.max = 2^127 - 1 := by scalar_tac
  constructor <;> omega

theorem ent_scaled_bounds (l : List I64) (t : ℕ) :
    -2^80 ≤ ent l t * 65536 ∧ ent l t * 65536 ≤ 2^80 := by
  have := ent_bounds l t
  have : I64.min = -2^63 := by scalar_tac
  have : I64.max = 2^63 - 1 := by scalar_tac
  constructor <;> omega

/-- `A · I`: only the diagonal term `l = j` contributes. -/
theorem psum_id_right (a e : List I64) (n i j : ℕ) (hj : j < n)
    (he : Filled e (n * n) n idEnt) :
    ∀ L ≤ n, psum a e i j n n L = if j < L then ent a (i * n + j) * 65536 else 0 := by
  intro L
  induction L with
  | zero => intro _; simp [psum]
  | succ L ih =>
    intro hL
    rw [psum_succ, ih (by omega), he.ent (by omega) hj]
    unfold idEnt
    by_cases h : L = j
    · subst h; simp
    · have : ¬ j < L + 1 ∨ j < L := by omega
      by_cases h' : j < L <;> simp [h, h'] <;> omega

/-- `I · A`: only the diagonal term `l = i` contributes. -/
theorem psum_id_left (e a : List I64) (m n i j : ℕ) (hi : i < m)
    (he : Filled e (m * m) m idEnt) :
    ∀ L ≤ m, psum e a i j m n L = if i < L then 65536 * ent a (i * n + j) else 0 := by
  intro L
  induction L with
  | zero => intro _; simp [psum]
  | succ L ih =>
    intro hL
    rw [psum_succ, ih (by omega), he.ent hi (by omega)]
    unfold idEnt
    by_cases h : i = L
    · subst h; simp
    · by_cases h' : i < L <;> simp [h, h'] <;> omega

theorem deref_val (v : alloc.vec.Vec I64) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem _root_.Spec.Fixmat.R16_proof : Spec.Fixmat.R16 := by
  intro a m n ha hn
  apply WP.spec_bind (mat_identity_spec n hn)
  intro e he
  have hes : Shape (alloc.vec.Vec.deref e) n n := by simp [Shape, deref_val, he.1]
  rw [← deref_val e] at he
  have hps := fun i j (hj : j < n.val) => psum_id_right a.val (alloc.vec.Vec.deref e).val n.val i j hj he
  have hmn : m.val * n.val ≤ Usize.max := by have := a.property; rw [← ha]; exact this
  apply WP.spec_mono (mat_mul_spec a _ m n n ha hes hmn ?_)
  · intro v hv
    apply list_ext_ent (by rw [hv.1, ha])
    intro t ht; rw [hv.1] at ht
    obtain ⟨i, j, rfl⟩ := idx_split ht
    rw [hv.ent i.isLt j.isLt, mulF, hps i j j.isLt n.val le_rfl]
    simp [j.isLt]
  · intro i hi j hj
    refine ⟨fun L hL => ?_, ?_, ?_⟩
    · rw [hps i j hj L hL]; split
      · exact fits128_small _ (ent_scaled_bounds _ _).1 (ent_scaled_bounds _ _).2
      · exact fits128_small 0 (by norm_num) (by norm_num)
    all_goals (rw [hps i j hj n.val le_rfl]; simp [hj]; have := ent_bounds a.val (i * n.val + j))
    · exact this.1
    · exact this.2

theorem _root_.Spec.Fixmat.R17_proof : Spec.Fixmat.R17 := by
  intro a m n ha hm
  apply WP.spec_bind (mat_identity_spec m hm)
  intro e he
  have hes : Shape (alloc.vec.Vec.deref e) m m := by simp [Shape, deref_val, he.1]
  rw [← deref_val e] at he
  have hps := fun i j (hi : i < m.val) => psum_id_left (alloc.vec.Vec.deref e).val a.val m.val n.val i j hi he
  have hmn : m.val * n.val ≤ Usize.max := by have := a.property; rw [← ha]; exact this
  apply WP.spec_mono (mat_mul_spec _ a m m n hes ha hmn ?_)
  · intro v hv
    apply list_ext_ent (by rw [hv.1, ha])
    intro t ht; rw [hv.1] at ht
    obtain ⟨i, j, rfl⟩ := idx_split ht
    rw [hv.ent i.isLt j.isLt, mulF, hps i j i.isLt m.val le_rfl]
    simp [i.isLt]
  · intro i hi j hj
    refine ⟨fun L hL => ?_, ?_, ?_⟩
    · rw [hps i j hi L hL]; split
      · rw [mul_comm]; exact fits128_small _ (ent_scaled_bounds _ _).1 (ent_scaled_bounds _ _).2
      · exact fits128_small 0 (by norm_num) (by norm_num)
    all_goals (rw [hps i j hi m.val le_rfl]; simp [hi]; have := ent_bounds a.val (i * n.val + j))
    · exact this.1
    · exact this.2

/-! ## `(A·B)ᵀ = Bᵀ·Aᵀ`: R20 -/

/-- With `bT = bᵀ` and `aT = aᵀ`, every prefix sum of `Bᵀ·Aᵀ` at `(j, i)` equals the one of
`A·B` at `(i, j)`: the same products, in the same order (factors swapped). -/
theorem psum_transpose (a b bT aT : List I64) (m k n i j : ℕ) (hi : i < m) (hj : j < n)
    (hbT : Filled bT (n * k) k (fun j' l' => ent b (l' * n + j')))
    (haT : Filled aT (k * m) m (fun l' i' => ent a (i' * k + l'))) :
    ∀ L ≤ k, psum bT aT j i k m L = psum a b i j k n L := by
  intro L hL
  unfold psum
  apply Finset.sum_congr rfl
  intro l hl
  have hl' : l < k := by simp at hl; omega
  rw [hbT.ent hj hl', haT.ent hl' hi, mul_comm]

theorem dotOk_transpose (a b bT aT : List I64) (m k n i j : ℕ) (hi : i < m) (hj : j < n)
    (hbT : Filled bT (n * k) k (fun j' l' => ent b (l' * n + j')))
    (haT : Filled aT (k * m) m (fun l' i' => ent a (i' * k + l'))) :
    DotOk bT aT j i k m ↔ DotOk a b i j k n := by
  have h := psum_transpose a b bT aT m k n i j hi hj hbT haT
  unfold DotOk
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun L hL => h L hL ▸ h1 L hL, h k le_rfl ▸ h2, h k le_rfl ▸ h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun L hL => (h L hL).symm ▸ h1 L hL, (h k le_rfl).symm ▸ h2, (h k le_rfl).symm ▸ h3⟩

theorem _root_.Spec.Fixmat.R20_proof : Spec.Fixmat.R20 := by
  intro a b m k n ha hb
  -- the two transposes on the right-hand side always succeed
  obtain ⟨bT, hbT1, hbT⟩ := eq_ok_of_spec (mat_transpose_spec b k n hb)
  obtain ⟨aT, haT1, haT⟩ := eq_ok_of_spec (mat_transpose_spec a m k ha)
  have hbTs : Shape (alloc.vec.Vec.deref bT) n k := by simp [Shape, deref_val, hbT.1]
  have haTs : Shape (alloc.vec.Vec.deref aT) k m := by simp [Shape, deref_val, haT.1]
  rw [← deref_val bT] at hbT
  rw [← deref_val aT] at haT
  have hok := fun i j (hi : i < m.val) (hj : j < n.val) =>
    dotOk_transpose a.val b.val (alloc.vec.Vec.deref bT).val (alloc.vec.Vec.deref aT).val
      m.val k.val n.val i j hi hj hbT haT
  have hps := fun i j (hi : i < m.val) (hj : j < n.val) =>
    psum_transpose a.val b.val (alloc.vec.Vec.deref bT).val (alloc.vec.Vec.deref aT).val
      m.val k.val n.val i j hi hj hbT haT k.val le_rfl
  have rhs_eq : ∀ (f : alloc.vec.Vec I64 → alloc.vec.Vec I64 → Result (alloc.vec.Vec I64)),
      (do let bt ← mat_transpose b k n; let at' ← mat_transpose a m k; f bt at') = f bT aT := by
    intro f; rw [hbT1, haT1]; simp
  rw [rhs_eq (fun bt at' => mat_mul bt.deref at'.deref n k m)]
  constructor
  · -- left returns w  ⟹  right returns the same
    intro w hw
    obtain ⟨p, hp1, hw⟩ := bind_eq_ok' hw
    obtain ⟨hp, hall⟩ := mat_mul_partial a b m k n ha hb p hp1
    have hps' : Shape (alloc.vec.Vec.deref p) m n := by simp [Shape, deref_val, hp.1]
    have hwT := of_spec_eq_ok (mat_transpose_spec _ m n hps') hw
    have hnm : n.val * m.val ≤ Usize.max := by have := w.property; rw [← hwT.1]; exact this
    apply WP.spec_mono (mat_mul_spec _ _ n k m hbTs haTs hnm
      (fun j hj i hi => (hok i j hi hj).mpr (hall i hi j hj)))
    intro v hv
    apply list_ext_ent (by rw [hv.1, hwT.1])
    intro t ht; rw [hv.1] at ht
    obtain ⟨j, i, rfl⟩ := idx_split ht
    rw [hv.ent j.isLt i.isLt, hwT.ent j.isLt i.isLt, deref_val p, hp.ent i.isLt j.isLt]
    simp only [mulF]; rw [hps i j i.isLt j.isLt]
  · -- right returns v  ⟹  left returns the same
    intro v hv
    obtain ⟨hv', hall⟩ := mat_mul_partial _ _ n k m hbTs haTs v hv
    have hmn : m.val * n.val ≤ Usize.max := by
      have := v.property; rw [hv'.1, Nat.mul_comm] at this; exact this
    apply WP.spec_bind (mat_mul_spec a b m k n ha hb hmn
      (fun i hi j hj => (hok i j hi hj).mp (hall j hj i hi)))
    intro p hp
    have hps' : Shape (alloc.vec.Vec.deref p) m n := by simp [Shape, deref_val, hp.1]
    apply WP.spec_mono (mat_transpose_spec _ m n hps')
    intro w hw
    apply list_ext_ent (by rw [hv'.1, hw.1])
    intro t ht; rw [hw.1] at ht
    obtain ⟨j, i, rfl⟩ := idx_split ht
    rw [hv'.ent j.isLt i.isLt, hw.ent j.isLt i.isLt, deref_val p, hp.ent i.isLt j.isLt]
    simp only [mulF]; rw [hps i j i.isLt j.isLt]

/-! ## Total correctness of mul (R24, T4.5) -/

theorem _root_.Spec.Fixmat.R24_proof : Spec.Fixmat.R24 := by
  intro a b m k n ha hb hmn hall
  apply WP.spec_mono (mat_mul_spec a b m k n ha hb hmn (fun i hi j hj => hall i hi j hj))
  intro v hv
  exact ⟨hv.1, mul_entries a b m k n v hv⟩

end Proofs.Fixmat

import Spec.Turnstile
/-!
# Proofs: turnstile   (statements in Spec/Turnstile.lean, from design/turnstile.md)

The same invariant for both implementations: a locked turnstile has taken exactly as many coins
as it let people through, an unlocked one exactly one more. Each proof goes through the system
`#pdd_actor` built from that implementation's code (`system_init`, `system_step`).
-/
open PDD Aeneas Aeneas.Std

namespace Proofs.Turnstile

/-! ## TypeScript -/
section TS
open ts.turnstile

def Inv (s : State) : Prop :=
  (s.mode = Mode.locked ∧ s.coins = s.passes) ∨ (s.mode = Mode.unlocked ∧ s.coins = s.passes + 1)

theorem inv_step (s t : State) (m : Msg) (h : Inv s) (hs : step s m = some t) : Inv t := by
  obtain ⟨md, c, p⟩ := s
  cases m <;> cases md <;> simp [step] at hs <;> subst hs <;> simp [Inv] at h ⊢ <;> omega

theorem inductive_inv : exec.toLTS.Inductive Inv := by
  refine ⟨fun s h => ?_, fun s m t hI h => inv_step s t m hI ((system_step s t m).1 h).2⟩
  rw [(system_init s).1 h]; simp [Inv, ts.turnstile.init]

theorem _root_.Spec.Turnstile.T1_proof : Spec.Turnstile.T1 :=
  exec.toLTS.invariant_of_inductive inductive_inv fun s h => by
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

theorem _root_.Spec.Turnstile.T2_proof : Spec.Turnstile.T2 :=
  exec.toLTS.invariant_of_inductive inductive_inv fun s _ => by
    right
    obtain ⟨md, c, p⟩ := s
    cases md
    · exact ⟨Msg.coin, _, (system_step _ _ _).2 ⟨by simp [allMsgs], by simp [step]; rfl⟩⟩
    · exact ⟨Msg.push, _, (system_step _ _ _).2 ⟨by simp [allMsgs], by simp [step]; rfl⟩⟩

end TS

/-! ## Rust (Aeneas: counts are `u64`, `+ 1` panics at the top) -/
section Rust
open turnstile_rs

def RInv (s : State) : Prop :=
  (s.mode = Mode.Locked ∧ s.coins.val = s.passes.val) ∨
  (s.mode = Mode.Unlocked ∧ s.coins.val = s.passes.val + 1)

/-- `x + 1` on a `u64`: a value one more, or a panic (never anything else). -/
theorem add_one_cases (x : U64) :
    (∃ z : U64, x + 1#u64 = Result.ok z ∧ z.val = x.val + 1) ∨ (∀ z : U64, x + 1#u64 ≠ Result.ok z) := by
  have h := UScalar.add_equiv x 1#u64
  cases hr : x + 1#u64 with
  | ret z => rw [hr] at h; simp at h; exact Or.inl ⟨z, rfl, by simpa using h.2.1⟩
  | vis i k => right; intro z e; exact vis_not_ok e
  | div => right; intro z e; exact absurd e.symm ok_not_div

theorem add_one_ok (x : U64) (hx : x.val < U64.max) : ∃ z : U64, x + 1#u64 = Result.ok z := by
  have h := UScalar.add_equiv x 1#u64
  cases hr : x + 1#u64 with
  | ret z => exact ⟨z, rfl⟩
  | vis i k =>
      rw [hr] at h; cases i with
      | fail e => simp [UScalar.inBounds] at h; rw [U64.max_eq] at hx; omega
  | div => rw [hr] at h; simp at h

theorem rinv_step (s t : State) (m : Msg) (h : RInv s) (hs : step s m = .ok (some t)) : RInv t := by
  obtain ⟨md, c, p⟩ := s
  cases m <;> cases md <;> simp only [step] at hs
  · rcases add_one_cases c with ⟨z, hz, hv⟩ | hn
    · rw [hz] at hs; simp [Result.ok.injEq] at hs; subst hs; simp [RInv] at h ⊢; omega
    · cases hr : c + 1#u64 using Result.cases with
      | ret z => exact absurd hr (hn z)
      | vis i k => rw [hr] at hs; simp [vis_not_ok] at hs
      | div => rw [hr] at hs; simp at hs
  · simp [Result.ok.injEq] at hs
  · simp [Result.ok.injEq] at hs
  · rcases add_one_cases p with ⟨z, hz, hv⟩ | hn
    · rw [hz] at hs; simp [Result.ok.injEq] at hs; subst hs; simp [RInv] at h ⊢; omega
    · cases hr : p + 1#u64 using Result.cases with
      | ret z => exact absurd hr (hn z)
      | vis i k => rw [hr] at hs; simp [vis_not_ok] at hs
      | div => rw [hr] at hs; simp at hs

theorem rinductive : exec.toLTS.Inductive RInv := by
  refine ⟨fun s h => ?_, fun s m t hI h => rinv_step s t m hI ((system_step s t m).1 h).2⟩
  have e := (system_init s).1 h
  simp only [turnstile_rs.init, Result.ok.injEq] at e
  subst e; left; simp

theorem _root_.Spec.Turnstile.R1_proof : Spec.Turnstile.R1 :=
  exec.toLTS.invariant_of_inductive rinductive fun s h => by
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

theorem _root_.Spec.Turnstile.R2_proof : Spec.Turnstile.R2 :=
  exec.toLTS.invariant_of_inductive rinductive fun s _ => by
    by_cases hb : s.coins.val = U64.max ∨ s.passes.val = U64.max
    · exact Or.inl hb
    right
    simp only [not_or] at hb
    obtain ⟨md, c, p⟩ := s
    simp only at hb
    have hc : c.val < U64.max := by have := c.hBounds; simp at this; rw [U64.max_eq] at hb ⊢; omega
    have hp : p.val < U64.max := by have := p.hBounds; simp at this; rw [U64.max_eq] at hb ⊢; omega
    cases md
    · obtain ⟨z, hz⟩ := add_one_ok c hc
      exact ⟨Msg.Coin, _, (system_step _ _ _).2 ⟨by simp [allMsgs], by simp [step, hz]; rfl⟩⟩
    · obtain ⟨z, hz⟩ := add_one_ok p hp
      exact ⟨Msg.Push, _, (system_step _ _ _).2 ⟨by simp [allMsgs], by simp [step, hz]; rfl⟩⟩

end Rust

end Proofs.Turnstile

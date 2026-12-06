import Spec.FindashApp
/-! Proofs for the sign-in rules (`Spec.FindashApp.L1`–`L5`) on finance-dashboard's `src/core/auth.ts`. -/
namespace Proofs.FindashAppAuth
open ts.findash_app Spec.FindashApp

theorem sessionUser_some (ss : List StoredSession) (h now u : String) (hs : sessionUser ss h now = some u) :
    ∃ s ∈ ss, s.tokenHash = h ∧ s.userId = u ∧ now < s.expiresAt := by
  unfold sessionUser at hs
  cases hf : List.find? (fun x => (x.tokenHash == h) && decide (now < x.expiresAt)) ss with
  | none => simp [hf] at hs
  | some s =>
    simp only [hf, Option.some.injEq] at hs
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
    exact ⟨s, hm, hp.1, hs, hp.2⟩

theorem _root_.Spec.FindashApp.L1_proof : Spec.FindashApp.L1 := by
  refine ⟨sessionUser_some, ?_⟩
  intro hash hinj issued t now u h
  obtain ⟨s, hs, hh, hu, he⟩ := sessionUser_some _ _ _ _ h
  obtain ⟨⟨tok, usr, exp⟩, hmem, rfl⟩ := List.mem_map.mp hs
  simp only at hh hu he
  exact ⟨exp, by rw [← hinj hh, ← hu]; exact hmem, he⟩

theorem _root_.Spec.FindashApp.L2_proof : Spec.FindashApp.L2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro d m f u
    cases hp : u.passwordHash <;> simp [loginResult, loginPlan, hp]
  · intro d u
    cases hp : u.passwordHash <;> simp [loginPlan, hp]
  · intro d; rfl

theorem loginPlan_userId (user : Option AuthUser) (d i : String) (h : (loginPlan user d).userId = some i) :
    ∃ u hh, user = some u ∧ u.passwordHash = some hh ∧ u.id = i := by
  cases user with
  | none => simp [loginPlan] at h
  | some u =>
    cases hp : u.passwordHash with
    | none => simp [loginPlan, hp] at h
    | some hh => simp [loginPlan, hp] at h; exact ⟨u, hh, rfl, hp, h⟩

theorem _root_.Spec.FindashApp.L3_proof : Spec.FindashApp.L3 := by
  intro user d m f i h
  unfold loginResult at h
  by_cases hf : f ≥ maxFailures
  · simp [hf] at h
  · simp only [hf, decide_false, Bool.false_eq_true, ite_false] at h
    cases hpl : (loginPlan user d).userId with
    | none => simp [hpl] at h
    | some id =>
      simp only [hpl] at h
      cases m
      · simp at h
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false, Option.some.injEq] at h
        subst h
        refine ⟨rfl, by simp [maxFailures] at hf; omega, loginPlan_userId user d id hpl⟩

theorem _root_.Spec.FindashApp.L6_proof : Spec.FindashApp.L6 := by
  intro p m f
  unfold loginResult
  by_cases hf : f ≥ maxFailures
  · simp [hf]
  · have hlt : f < maxFailures := lt_of_not_ge hf
    cases hp : p.userId <;> cases m <;> simp [hf, hlt, hp]

theorem hasEmail_iff (u : AuthUser) (e : String) : hasEmail u e = true ↔ u.email = some e := by
  unfold hasEmail; cases u.email <;> simp

theorem signUpPlan_cases (users : List AuthUser) (email ownerId newId : String) :
    ((∃ u ∈ users, u.email = some (normalizeEmail email)) ∧ signUpPlan users email ownerId newId = ⟨.taken, ""⟩) ∨
    ((¬ ∃ u ∈ users, u.email = some (normalizeEmail email)) ∧
      (∃ o ∈ users, o.id = ownerId ∧ o.passwordHash = none ∧ o.email = none) ∧
      signUpPlan users email ownerId newId = ⟨.claim, ownerId⟩) ∨
    ((¬ ∃ u ∈ users, u.email = some (normalizeEmail email)) ∧
      (¬ ∃ o ∈ users, o.id = ownerId ∧ o.passwordHash = none ∧ o.email = none) ∧
      signUpPlan users email ownerId newId = ⟨.create, newId⟩) := by
  have taken_iff : (users.any fun u => hasEmail u (normalizeEmail email)) = true ↔
      ∃ u ∈ users, u.email = some (normalizeEmail email) := by
    rw [List.any_eq_true]
    exact ⟨fun ⟨u, hu, he⟩ => ⟨u, hu, (hasEmail_iff u _).mp he⟩, fun ⟨u, hu, he⟩ => ⟨u, hu, (hasEmail_iff u _).mpr he⟩⟩
  have claim_iff : (users.any fun u => (u.id == ownerId) && unclaimed u) = true ↔
      ∃ o ∈ users, o.id = ownerId ∧ o.passwordHash = none ∧ o.email = none := by
    rw [List.any_eq_true]
    simp [unclaimed, Option.isNone_iff_eq_none]
  unfold signUpPlan
  simp only
  split_ifs with h1 h2
  · exact Or.inl ⟨taken_iff.mp h1, rfl⟩
  · exact Or.inr (Or.inl ⟨fun h => h1 (taken_iff.mpr h), claim_iff.mp h2, rfl⟩)
  · exact Or.inr (Or.inr ⟨fun h => h1 (taken_iff.mpr h), fun h => h2 (claim_iff.mpr h), rfl⟩)

theorem _root_.Spec.FindashApp.L4_proof : Spec.FindashApp.L4 := by
  intro users email ownerId newId
  rcases signUpPlan_cases users email ownerId newId with ⟨ht, hp⟩ | ⟨ht, ⟨o, ho, hoid, hop, hoe⟩, hp⟩ | ⟨ht, hc, hp⟩
  · rw [hp]; dsimp only
    refine ⟨⟨fun _ => ht, fun _ => rfl⟩, fun h => absurd h (by decide), fun h => absurd h (by decide), ?_⟩
    intro _ _ _ _ h; exact absurd rfl h
  · rw [hp]; dsimp only
    refine ⟨⟨fun h => absurd h (by decide), fun h => absurd h ht⟩, fun _ => ⟨rfl, o, ho, hoid, hop, hoe⟩, fun h => absurd h (by decide), ?_⟩
    intro hnd _ v hv _ hvid
    have hvo : v = o := List.inj_on_of_nodup_map hnd hv ho (by rw [hvid, hoid])
    subst hvo
    exact ⟨hop, hoe⟩
  · rw [hp]; dsimp only
    refine ⟨⟨fun h => absurd h (by decide), fun h => absurd h ht⟩, fun h => absurd h (by decide), fun _ => rfl, ?_⟩
    intro _ hfresh v hv _ hvid
    exact absurd (List.mem_map.mpr ⟨v, hv, hvid⟩) hfresh

theorem _root_.Spec.FindashApp.L5_proof : Spec.FindashApp.L5 := by
  intro n
  unfold passwordProblem minPasswordLength maxPasswordLength
  by_cases h1 : n < 12
  · simp only [h1, decide_true, ite_true, reduceCtorEq, false_iff]; omega
  · by_cases h2 : n > 256
    · simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, reduceCtorEq, false_iff]
      omega
    · simp only [h1, h2, decide_false, Bool.false_eq_true, ite_false, true_iff]
      omega

end Proofs.FindashAppAuth

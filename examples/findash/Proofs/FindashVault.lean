import Spec.FindashVault
/-! Proofs for `Spec.FindashVault`: the storage layout keeps every user's secrets guarded, so by
`PDD.Secrecy.secrecy` no attacker of the spec can derive them. -/
namespace Proofs.FindashVault
open PDD.Secrecy Spec.FindashVault

theorem isVal_secret (u : String) (b : Bool) (m : Msg) (nm : String)
    (hn : nm = "password" ∨ nm = "session-token") (h : isVal u nm m = true) : secretOf u b m = true := by
  cases m with
  | atom nm' o n =>
    simp only [isVal, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    rcases hn with rfl | rfl <;> simp [secretOf]
  | _ => simp [isVal] at h

theorem closed (u : String) (b : Bool) : Closed (secretOf u b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a c h; simp [secretOf] at h
  · intro k m h; simp [secretOf] at h
  · intro s h; simp [secretOf] at h
  · intro p m h; simp [secretOf] at h
  · intro t m h; simp [secretOf] at h
  · intro t m s h
    left
    simp only [secretOf, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨_, hp⟩, _⟩ | ⟨_, ht⟩
    · exact isVal_secret u b m _ (Or.inl rfl) hp
    · exact isVal_secret u b m _ (Or.inr rfl) ht

theorem good_of_all (S : Msg → Bool) (m : Msg) (h : (exposed S m).all (fun x => !S x) = true) : Good S m := by
  intro x hx
  have := List.all_eq_true.mp h x hx
  simpa using this

/-- A value of user `v` (as stored) keeps `u`'s secrets guarded. -/
theorem good_stored (u v : String) (b : Bool) (ss vs bs : List Nat) :
    ∀ m ∈ stored v ss vs bs, Good (secretOf u b) m := by
  intro m hm
  unfold stored at hm
  simp only [List.mem_append] at hm
  apply good_of_all
  rcases eq_or_ne v u with rfl | hv
  · rcases hm with ((h | h) | h) | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [exposed, secretOf, isVal, verifier, passwordKek, saltVerify, saltKek, sk, dataKey, pw, val, tokenKey,
          plaidToken]
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> simp [exposed, secretOf, isVal, sessionId, sessionKek, token, sk, val, sessionInfo]
    · obtain ⟨n, _, rfl⟩ := List.mem_map.mp h
      simp [exposed, secretOf, isVal, dataKey, vaultImage, val]
    · obtain ⟨n, _, rfl⟩ := List.mem_map.mp h
      simp [exposed, secretOf, isVal, sk, batch, val]
  · have hv' : u ≠ v := hv.symm
    rcases hm with ((h | h) | h) | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [exposed, secretOf, isVal, verifier, passwordKek, saltVerify, saltKek, sk, dataKey, pw, val, tokenKey,
          plaidToken, hv, hv']
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;>
        simp [exposed, secretOf, isVal, sessionId, sessionKek, token, sk, val, sessionInfo, hv, hv']
    · obtain ⟨n, _, rfl⟩ := List.mem_map.mp h
      simp [exposed, secretOf, isVal, dataKey, vaultImage, val, hv, hv']
    · obtain ⟨n, _, rfl⟩ := List.mem_map.mp h
      simp [exposed, secretOf, isVal, sk, batch, val, hv, hv']

theorem good_knows (u : String) (admin : Bool) (w : World) (hu : u ≠ "server") (hp : u ≠ "public") :
    ∀ m, Knows u admin w m → Good (secretOf u (!admin)) m := by
  intro m hk
  rcases hk with ⟨e, _, he⟩ | ⟨nm, v, n, hv, hs, rfl⟩ | rfl | ⟨ha, rfl⟩
  · exact good_stored u e.1 _ _ _ _ m he
  · apply good_of_all; simp [exposed, secretOf, hv, hs]
  · apply good_of_all; simp [exposed, secretOf, sessionInfo, val, hp.symm]
  · subst ha; apply good_of_all; simp [exposed, secretOf, tokenKey, val, hu.symm]

theorem _root_.Spec.FindashVault.V1_proof : Spec.FindashVault.V1 := by
  intro w u hu hp m hm
  exact secrecy _ (closed u true) _ (good_knows u false w hu hp) m hm

theorem _root_.Spec.FindashVault.V2_proof : Spec.FindashVault.V2 := by
  intro w u hu hp m hm
  exact secrecy _ (closed u false) _ (good_knows u true w hu hp) m hm

/-! ## The model catches broken layouts (so V1/V2 are not vacuous) -/

/-- If the key-encryption key reused the verifier's salt, the stored verifier *is* that key: the
private key falls out of the stored values. -/
theorem mutant_same_salt (u : String) :
    let K := fun m => m = Msg.kdf "scrypt" (pw u) (saltVerify u) ∨
      m = .enc (.kdf "scrypt" (pw u) (saltVerify u)) (sk u)
    Derives K (sk u) :=
  .decrypt (.know (Or.inr rfl)) (.know (Or.inl rfl))

/-- If the session were looked up by the same hash it is encrypted under, the stored lookup key
would open the stored private key. -/
theorem mutant_session_key (u : String) (i : Nat) :
    let K := fun m => m = Msg.hash "session-id" (token u i) ∨ m = .enc (.hash "session-id" (token u i)) (sk u)
    Derives K (sk u) :=
  .decrypt (.know (Or.inr rfl)) (.know (Or.inl rfl))

end Proofs.FindashVault

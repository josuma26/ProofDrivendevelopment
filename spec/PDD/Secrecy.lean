import Mathlib.Tactic.Common
/-!
# PDD.Secrecy — what an attacker can learn from stored ciphertexts (symbolic cryptography)

Messages are terms; cryptography is *perfect* (the Dolev–Yao model): an attacker can decrypt only
with the key, open a sealed box only with the private key, and can never invert a hash, a key
derivation or a public key. Breaking the primitives themselves (AES-GCM, X25519, scrypt, SHA-256)
is outside the model: those are assumptions, stated as such in the specs that use this file.

`Derives K m`: the attacker, knowing the messages `K`, can compute `m`.

`secrecy`: if every message the attacker starts with keeps every secret of `S` *guarded* (only
inside an encryption under a secret key, a box sealed to a secret private key, a hash or a key
derivation), then no secret is ever derivable — whatever the attacker does. `S` must be closed
downwards (a compound secret has a secret part), which every real secret set is.
-/
namespace PDD.Secrecy

inductive Msg where
  | atom (name : String) (owner : String) (n : Nat)   -- a value: a password, a key, a row of data …
  | pair (a b : Msg)
  | enc (key m : Msg)            -- authenticated symmetric encryption (AES-256-GCM)
  | pk (sk : Msg)                -- the public key of a private key (X25519)
  | box (pub m : Msg)            -- a box sealed to a public key (ephemeral ECDH + HKDF + AES-GCM)
  | hash (tag : String) (m : Msg)          -- SHA-256 with a domain tag
  | kdf (tag : String) (m salt : Msg)      -- key derivation (scrypt/HKDF) with a domain tag
  deriving DecidableEq, Repr, Inhabited

open Msg

inductive Derives (K : Msg → Prop) : Msg → Prop
  | know {m} : K m → Derives K m
  | pair {a b} : Derives K a → Derives K b → Derives K (pair a b)
  | fst {a b} : Derives K (pair a b) → Derives K a
  | snd {a b} : Derives K (pair a b) → Derives K b
  | encrypt {k m} : Derives K k → Derives K m → Derives K (enc k m)
  | decrypt {k m} : Derives K (enc k m) → Derives K k → Derives K m
  | pubkey {s} : Derives K s → Derives K (pk s)
  | boxUp {p m} : Derives K p → Derives K m → Derives K (box p m)
  | unbox {s m} : Derives K (box (pk s) m) → Derives K s → Derives K m
  | hash {t m} : Derives K m → Derives K (.hash t m)
  | kdf {t m s} : Derives K m → Derives K s → Derives K (kdf t m s)

/-- The parts of `m` an attacker holding `m` sees without a key it may lack: everything except
what is under a secret key, sealed to a secret private key, hashed or derived. -/
def exposed (S : Msg → Bool) : Msg → List Msg
  | atom a o n => [atom a o n]
  | pair a b => pair a b :: (exposed S a ++ exposed S b)
  | enc k m => enc k m :: (if S k then [] else exposed S m)
  | pk s => [pk s]
  | box p m => box p m :: (match p with
      | pk s => if S s then [] else exposed S m
      | _ => exposed S m)
  | .hash t m => [.hash t m]
  | .kdf t m s => [.kdf t m s]

/-- `m` keeps every secret guarded. -/
def Good (S : Msg → Bool) (m : Msg) : Prop := ∀ x ∈ exposed S m, S x = false

instance (S : Msg → Bool) (m : Msg) : Decidable (Good S m) := by unfold Good; infer_instance

/-- A secret set is closed downwards: a compound secret has a secret part. -/
def Closed (S : Msg → Bool) : Prop :=
  (∀ a b, S (pair a b) → S a ∨ S b) ∧ (∀ k m, S (enc k m) → S k ∨ S m) ∧ (∀ s, S (pk s) → S s) ∧
  (∀ p m, S (box p m) → S p ∨ S m) ∧ (∀ t m, S (.hash t m) → S m) ∧ (∀ t m s, S (kdf t m s) → S m ∨ S s)

theorem self_exposed (S : Msg → Bool) (m : Msg) : m ∈ exposed S m := by
  cases m <;> simp [exposed]

theorem good_not_secret {S : Msg → Bool} {m : Msg} (h : Good S m) : S m = false :=
  h m (self_exposed S m)

theorem good_derives (S : Msg → Bool) (hS : Closed S) (K : Msg → Prop) (hK : ∀ m, K m → Good S m) :
    ∀ m, Derives K m → Good S m := by
  obtain ⟨hpair, henc, hpk, hseal, hhash, hkdf⟩ := hS
  intro m hd
  induction hd with
  | know h => exact hK _ h
  | pair _ _ iha ihb =>
    intro x hx
    simp only [exposed, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · cases hp : S (pair _ _)
      · rfl
      · rcases hpair _ _ hp with h | h
        · rw [good_not_secret iha] at h; cases h
        · rw [good_not_secret ihb] at h; cases h
    · exact iha x hx
    · exact ihb x hx
  | fst _ ih => intro x hx; exact ih x (by simp only [exposed, List.mem_cons, List.mem_append]; right; left; exact hx)
  | snd _ ih => intro x hx; exact ih x (by simp only [exposed, List.mem_cons, List.mem_append]; right; right; exact hx)
  | encrypt _ _ ihk ihm =>
    intro x hx
    have hk := good_not_secret ihk
    simp only [exposed, hk, Bool.false_eq_true, ite_false, List.mem_cons] at hx
    rcases hx with rfl | hx
    · cases hp : S (enc _ _)
      · rfl
      · rcases henc _ _ hp with h | h
        · rw [hk] at h; cases h
        · rw [good_not_secret ihm] at h; cases h
    · exact ihm x hx
  | decrypt _ _ ihe ihk =>
    intro x hx
    have hk := good_not_secret ihk
    exact ihe x (by simp only [exposed, hk, Bool.false_eq_true, ite_false, List.mem_cons]; right; exact hx)
  | pubkey _ ih =>
    intro x hx
    simp only [exposed, List.mem_singleton] at hx
    subst hx
    cases hp : S (pk _)
    · rfl
    · have := hpk _ hp; rw [good_not_secret ih] at this; cases this
  | boxUp _ _ ihp ihm =>
    rename_i p m _ _
    intro x hx
    simp only [exposed, List.mem_cons] at hx
    rcases hx with rfl | hx
    · cases hp : S (box p m)
      · rfl
      · rcases hseal _ _ hp with h | h
        · rw [good_not_secret ihp] at h; cases h
        · rw [good_not_secret ihm] at h; cases h
    · cases p with
      | pk s =>
        simp only at hx
        split_ifs at hx
        · simp at hx
        · exact ihm x hx
      | _ => exact ihm x hx
  | unbox _ _ ihe ihs =>
    rename_i s m _ _
    intro x hx
    have hs := good_not_secret ihs
    exact ihe x (by simp only [exposed, hs, Bool.false_eq_true, ite_false, List.mem_cons]; right; exact hx)
  | hash _ ih =>
    intro x hx
    simp only [exposed, List.mem_singleton] at hx
    subst hx
    cases hp : S (.hash _ _)
    · rfl
    · have := hhash _ _ hp; rw [good_not_secret ih] at this; cases this
  | kdf _ _ ihm ihs =>
    intro x hx
    simp only [exposed, List.mem_singleton] at hx
    subst hx
    cases hp : S (kdf _ _ _)
    · rfl
    · rcases hkdf _ _ _ hp with h | h
      · rw [good_not_secret ihm] at h; cases h
      · rw [good_not_secret ihs] at h; cases h

/-- **Secrecy.** If everything the attacker starts with keeps the secrets guarded, no secret is
ever derivable. -/
theorem secrecy (S : Msg → Bool) (hS : Closed S) (K : Msg → Prop) (hK : ∀ m, K m → Good S m) :
    ∀ m, S m = true → ¬ Derives K m := by
  intro m hm hd
  rw [good_not_secret (good_derives S hS K hK m hd)] at hm
  cases hm

end PDD.Secrecy

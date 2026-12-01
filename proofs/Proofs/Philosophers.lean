import Spec.Philosophers
import Mathlib.Data.Finset.Max
/-! Proofs for `Spec.Philosophers` (approved: E1, R2, R7, R8). -/

namespace Proofs.Philosophers
open PDD Spec.Philosophers

/-! ## Forks (R2) -/

theorem succ_mod_lt {n i : ℕ} (hn : 2 ≤ n) : (i + 1) % n < n := Nat.mod_lt _ (by omega)

/-- With at least two philosophers, a philosopher's two forks differ. -/
theorem fork_ne {n i : ℕ} (hn : 2 ≤ n) (hi : i < n) : i ≠ (i + 1) % n := by
  rcases Nat.lt_or_ge (i + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : i + 1 = n := by omega
    rw [this, Nat.mod_self]; omega

theorem first_lt_second {n i : ℕ} (hn : 2 ≤ n) (hi : i < n) : firstFork n i < secondFork n i := by
  have := fork_ne hn hi
  unfold firstFork secondFork; omega

theorem first_lt {n i : ℕ} (hn : 2 ≤ n) (hi : i < n) : firstFork n i < n := by
  unfold firstFork; have := succ_mod_lt (i := i) hn; omega

theorem second_lt {n i : ℕ} (hn : 2 ≤ n) (hi : i < n) : secondFork n i < n := by
  unfold secondFork; have := succ_mod_lt (i := i) hn; omega

theorem _root_.Spec.Philosophers.R2_proof : Spec.Philosophers.R2 := by
  intro n i hn hi
  refine ⟨?_, first_lt_second hn hi⟩
  unfold firstFork secondFork
  rcases Nat.le_total i ((i + 1) % n) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, Finset.pair_comm]

/-! ## The executable model matches the rules (E1) -/

/-- One philosopher's moves in `next`. -/
def branch (n : ℕ) (s : List Phase) (i : ℕ) : List (Act × List Phase) :=
  match (s[i]? : Option Phase) with
  | some Phase.thinking =>
    if decide (Free n s (firstFork n i)) then [(Act.pick i, s.set i Phase.hungry)] else []
  | some Phase.hungry =>
    if decide (Free n s (secondFork n i)) then [(Act.take i, s.set i Phase.eating)] else []
  | some Phase.eating => [(Act.release i, s.set i Phase.thinking)]
  | none => []

theorem next_eq (n : ℕ) (s : List Phase) : next n s = (List.range n).flatMap (branch n s) := rfl

theorem mem_branch (n : ℕ) (s : List Phase) (i : ℕ) (a : Act) (t : List Phase) :
    (a, t) ∈ branch n s i ↔
    (a = .pick i ∧ s[i]? = some .thinking ∧ Free n s (firstFork n i) ∧ t = s.set i .hungry) ∨
    (a = .take i ∧ s[i]? = some .hungry ∧ Free n s (secondFork n i) ∧ t = s.set i .eating) ∨
    (a = .release i ∧ s[i]? = some .eating ∧ t = s.set i .thinking) := by
  unfold branch
  rcases h : (s[i]? : Option Phase) with _ | p
  · simp
  · cases p <;> simp <;> tauto

theorem step_iff (n : ℕ) (s : List Phase) (a : Act) (t : List Phase) :
    (table n).toLTS.step s a t ↔ Step n s a t := by
  show (a, t) ∈ next n s ↔ _
  rw [next_eq, List.mem_flatMap]
  simp only [List.mem_range]
  constructor
  · rintro ⟨i, hi, hmem⟩
    rw [mem_branch] at hmem
    rcases hmem with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact ⟨hi, h⟩
  · intro h
    cases a with
    | pick i => exact ⟨i, h.1, (mem_branch _ _ _ _ _).mpr (Or.inl ⟨rfl, h.2⟩)⟩
    | take i => exact ⟨i, h.1, (mem_branch _ _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl, h.2⟩))⟩
    | release i => exact ⟨i, h.1, (mem_branch _ _ _ _ _).mpr (Or.inr (Or.inr ⟨rfl, h.2⟩))⟩

theorem _root_.Spec.Philosophers.E1_proof : Spec.Philosophers.E1 := by
  intro n
  refine ⟨fun s => ?_, step_iff n⟩
  simp [ExecLTS.toLTS, table, Init]

/-! ## Who holds what -/

/-- What a philosopher in phase `p` holds. -/
def HoldsP (n : ℕ) (p : Phase) (i f : ℕ) : Prop :=
  (p = .hungry ∧ f = firstFork n i) ∨ (p = .eating ∧ (f = firstFork n i ∨ f = secondFork n i))

theorem holds_iff {n : ℕ} {s : List Phase} {i f : ℕ} :
    Holds n s i f ↔ ∃ p, s[i]? = some p ∧ HoldsP n p i f := by
  unfold Holds HoldsP
  constructor
  · rintro (⟨h, hf⟩ | ⟨h, hf⟩)
    · exact ⟨_, h, Or.inl ⟨rfl, hf⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, hf⟩⟩
  · rintro ⟨p, h, (⟨rfl, hf⟩ | ⟨rfl, hf⟩)⟩
    · exact Or.inl ⟨h, hf⟩
    · exact Or.inr ⟨h, hf⟩

theorem holds_set {n : ℕ} {s : List Phase} {i k f : ℕ} {p : Phase} (hi : i < s.length) :
    Holds n (s.set i p) k f ↔ if k = i then HoldsP n p i f else Holds n s k f := by
  rw [holds_iff, List.getElem?_set]
  by_cases hk : k = i
  · subst hk; simp [hi]
  · have : i ≠ k := fun h => hk h.symm
    simp [this, hk, holds_iff]

theorem holdsP_thinking {n i f : ℕ} : ¬ HoldsP n .thinking i f := by
  simp [HoldsP]

theorem lt_of_holds {n : ℕ} {s : List Phase} {i f : ℕ} (hl : s.length = n) (h : Holds n s i f) :
    i < n := by
  obtain ⟨p, hp, _⟩ := holds_iff.mp h
  rw [← hl]; exact (List.getElem?_eq_some_iff.mp hp).1

/-! ## Mutual exclusion (R7) -/

/-- The inductive invariant: the state has `n` entries and no fork is held twice. -/
def Inv (n : ℕ) (s : List Phase) : Prop :=
  s.length = n ∧ ∀ i j f, Holds n s i f → Holds n s j f → i = j

theorem inv_inductive (n : ℕ) : (table n).toLTS.Inductive (Inv n) := by
  constructor
  · intro s h0
    have hs : s = List.replicate n .thinking := by simpa [ExecLTS.toLTS, table] using h0
    subst hs
    refine ⟨by simp, fun i j f hi _ => ?_⟩
    obtain ⟨p, hp, hP⟩ := holds_iff.mp hi
    have : p = .thinking := by
      rw [List.getElem?_replicate] at hp; split at hp <;> simp_all
    subst this; exact absurd hP holdsP_thinking
  · rintro s a t ⟨hl, hmx⟩ hstep
    rw [step_iff] at hstep
    cases a with
    | pick i =>
      obtain ⟨hi, hs, hfree, rfl⟩ := hstep
      have hi' : i < s.length := hl ▸ hi
      refine ⟨by simp [hl], fun k l f hk hl' => ?_⟩
      rw [holds_set hi'] at hk hl'
      by_cases hki : k = i <;> by_cases hli : l = i <;> simp only [hki, hli, ↓reduceIte] at hk hl'
      · rw [hki, hli]
      · exfalso
        have hf : f = firstFork n i := by simpa [HoldsP] using hk
        exact hfree l (lt_of_holds hl hl') (hf ▸ hl')
      · exfalso
        have hf : f = firstFork n i := by simpa [HoldsP] using hl'
        exact hfree k (lt_of_holds hl hk) (hf ▸ hk)
      · exact hmx k l f hk hl'
    | take i =>
      obtain ⟨hi, hs, hfree, rfl⟩ := hstep
      have hi' : i < s.length := hl ▸ hi
      have hown : Holds n s i (firstFork n i) := Or.inl ⟨hs, rfl⟩
      refine ⟨by simp [hl], fun k l f hk hl' => ?_⟩
      rw [holds_set hi'] at hk hl'
      -- a fork held by the newly eating `i` and by someone else `o` in the old state
      have clash : ∀ o, o ≠ i → HoldsP n .eating i f → Holds n s o f → False := by
        intro o ho hP hO
        rcases (by simpa [HoldsP] using hP : f = firstFork n i ∨ f = secondFork n i) with hf | hf
        · exact ho (hmx o i f hO (hf ▸ hown))
        · exact hfree o (lt_of_holds hl hO) (hf ▸ hO)
      by_cases hki : k = i <;> by_cases hli : l = i <;> simp only [hki, hli, ↓reduceIte] at hk hl'
      · rw [hki, hli]
      · exact (clash l hli hk hl').elim
      · exact (clash k hki hl' hk).elim
      · exact hmx k l f hk hl'
    | release i =>
      obtain ⟨hi, hs, rfl⟩ := hstep
      have hi' : i < s.length := hl ▸ hi
      refine ⟨by simp [hl], fun k l f hk hl' => ?_⟩
      rw [holds_set hi'] at hk hl'
      by_cases hki : k = i <;> by_cases hli : l = i <;> simp only [hki, hli, ↓reduceIte] at hk hl'
      · rw [hki, hli]
      · exact absurd hk holdsP_thinking
      · exact absurd hl' holdsP_thinking
      · exact hmx k l f hk hl'

theorem _root_.Spec.Philosophers.R7_proof : Spec.Philosophers.R7 := by
  intro n _
  exact (table n).toLTS.invariant_of_inductive (inv_inductive n)
    fun s h i _ j _ f _ hi hj => h.2 i j f hi hj

/-! ## Deadlock freedom (R8) -/

theorem phase_of_lt {s : List Phase} {n i : ℕ} (hl : s.length = n) (hi : i < n) :
    ∃ p, s[i]? = some p :=
  ⟨s[i]'(hl ▸ hi), List.getElem?_eq_getElem (hl ▸ hi)⟩

/-- In a state where nobody can move, nobody is eating and every fork holder is hungry. -/
theorem _root_.Spec.Philosophers.R8_proof : Spec.Philosophers.R8 := by
  intro n hn
  unfold LTS.DeadlockFree
  refine (table n).toLTS.invariant_of_inductive (inv_inductive n) fun s ⟨hl, _⟩ => ?_
  right
  by_contra hstuck
  have nostep : ∀ a t, ¬ Step n s a t := fun a t h => hstuck ⟨a, t, (step_iff n s a t).mpr h⟩
  -- nobody eats (else `release`)
  have hE : ∀ i < n, s[i]? ≠ some .eating := fun i hi h =>
    nostep (.release i) _ ⟨hi, h, rfl⟩
  -- every holder is hungry and holds exactly its first fork
  have hHold : ∀ j f, Holds n s j f → s[j]? = some .hungry ∧ f = firstFork n j := by
    intro j f h
    rcases h with h | ⟨h, _⟩
    · exact h
    · exact absurd h (hE j (lt_of_holds hl (Or.inr ⟨h, Or.inl rfl⟩)))
  have notFree : ∀ f, ¬ Free n s f → ∃ j < n, s[j]? = some .hungry ∧ f = firstFork n j := by
    intro f hf
    unfold Free at hf; push Not at hf
    obtain ⟨j, hj, h⟩ := hf
    exact ⟨j, hj, hHold j f h⟩
  let H := (Finset.range n).filter fun i => s[i]? = some .hungry
  by_cases hne : H.Nonempty
  · -- the hungry philosopher whose first fork is highest
    obtain ⟨i, hiH, hmax⟩ := Finset.exists_max_image H (firstFork n) hne
    simp only [H, Finset.mem_filter, Finset.mem_range] at hiH
    have hblocked : ¬ Free n s (secondFork n i) :=
      fun hf => nostep (.take i) _ ⟨hiH.1, hiH.2, hf, rfl⟩
    obtain ⟨j, hj, hjH, heq⟩ := notFree _ hblocked
    have hle : firstFork n j ≤ firstFork n i :=
      hmax j (by simp [H, Finset.mem_filter, hj, hjH])
    have := first_lt_second hn hiH.1
    omega
  · -- nobody hungry, nobody eating: philosopher 0 is thinking and its first fork is free
    have h0 : 0 < n := by unfold EnoughPhilosophers at hn; omega
    obtain ⟨p, hp⟩ := phase_of_lt hl h0
    have hp' : p = .thinking := by
      cases p
      · rfl
      · exact absurd ⟨0, by simp [H, h0, hp]⟩ hne
      · exact absurd hp (hE 0 h0)
    subst hp'
    have hblocked : ¬ Free n s (firstFork n 0) :=
      fun hf => nostep (.pick 0) _ ⟨h0, hp, hf, rfl⟩
    obtain ⟨j, hj, hjH, _⟩ := notFree _ hblocked
    exact hne ⟨j, by simp [H, hj, hjH]⟩

end Proofs.Philosophers

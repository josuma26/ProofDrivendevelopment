import Spec.Elevator
/-!
# Proofs: elevator   (statements in Spec/Elevator.lean, from design/elevator.md)

One inductive invariant `Inv` of the code's transition system gives all three requirements: it
holds initially (`system_init`), and every step the OCaml `step` function can take keeps it
(`system_step`). Positions are 63-bit `int`s: the floor stays in 0..3, so `+ 1` / `- 1` never wrap.
-/
open PDD ml.elevator Elevator

namespace Proofs.Elevator

/-- The invariant: an open door means stopped, moving means a target, floor and target in 0..3. -/
def Inv (s : state) : Prop :=
  (s.door = door.Open → s.moving = false) ∧ (s.moving = true → s.target ≠ none) ∧
  0 ≤ s.floor.toInt ∧ s.floor.toInt ≤ 3 ∧ ∀ t, s.target = some t → 0 ≤ t.toInt ∧ t.toInt ≤ 3

theorem toInt_top : top.toInt = 3 := by
  show (3 : ML.int).toInt = 3
  rw [ML.int.toInt_ofNat_of_lt 3 (by decide)]; rfl

theorem toInt_zero : (0 : ML.int).toInt = 0 := by rw [ML.int.toInt_ofNat_of_lt 0 (by decide)]; rfl

theorem inv_init : Inv init := by
  refine ⟨by decide, by decide, ?_, ?_, by simp [init]⟩
  · show 0 ≤ (0 : ML.int).toInt; rw [toInt_zero]
  · show (0 : ML.int).toInt ≤ 3; rw [toInt_zero]; decide

theorem inv_step (s t : state) (m : msg) (hI : Inv s) (h : step s m = some t) : Inv t := by
  obtain ⟨hd, hm, f0, f3, ht⟩ := hI
  obtain ⟨floor, target, dr, mv⟩ := s
  simp only at hd hm f0 f3 ht
  cases m with
  | Call f =>
      simp only [step] at h
      split_ifs at h with h1 h2
      cases h
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, ML.int.lt_def, gt_iff_lt, toInt_top,
        not_lt] at h1
      rw [toInt_zero] at h1
      refine ⟨hd, fun _ => by simp, f0, f3, ?_⟩
      intro t' e; cases e; omega
  | Open_door =>
      simp only [step] at h
      split_ifs at h with h1
      cases h
      exact ⟨fun _ => by simpa using h1, fun e => absurd e (by simpa using h1), f0, f3, ht⟩
  | Close_door =>
      simp only [step] at h
      split_ifs at h
      cases h
      exact ⟨fun e => (nomatch e), hm, f0, f3, ht⟩
  | Tick =>
      simp only [step] at h
      cases target with
      | none => simp at h
      | some g =>
          obtain ⟨g0, g3⟩ := ht g rfl
          simp only at h
          split_ifs at h with h1 h2 h3
          · cases h
            exact ⟨fun _ => rfl, fun e => (nomatch e), f0, f3, fun _ e => (nomatch e)⟩
          · cases h
            have hc : dr ≠ door.Open := by simpa using h1
            have h3' : floor.toInt < g.toInt := h3
            have e := ML.int.toInt_add_one floor (by omega)
            exact ⟨fun e => absurd e hc, fun _ => by simp, by simp only; omega, by simp only; omega, ht⟩
          · cases h
            have hc : dr ≠ door.Open := by simpa using h1
            have h3' : ¬ floor.toInt < g.toInt := h3
            have hne : g.toInt ≠ floor.toInt := fun e => h2 (by simpa using ML.int.toInt_inj.mp e)
            have e := ML.int.toInt_sub_one floor (by omega)
            exact ⟨fun e => absurd e hc, fun _ => by simp, by simp only; omega, by simp only; omega, ht⟩

theorem inductive_inv : exec.toLTS.Inductive Inv := by
  refine ⟨fun s h => ?_, fun s m t hI h => ?_⟩
  · have := (system_init s).1 h; subst this; exact inv_init
  · exact inv_step s t m hI ((system_step s t m).1 h).2

theorem _root_.Spec.Elevator.S1_proof : Spec.Elevator.S1 :=
  exec.toLTS.invariant_of_inductive inductive_inv fun _ h => h.1

theorem _root_.Spec.Elevator.S2_proof : Spec.Elevator.S2 :=
  exec.toLTS.invariant_of_inductive inductive_inv fun s h => by
    obtain ⟨_, _, f0, f3, _⟩ := h
    rw [ML.int.le_def, ML.int.le_def]
    rw [ML.int.toInt_ofNat_of_lt 0 (by decide), ML.int.toInt_ofNat_of_lt 3 (by decide)]
    exact ⟨by simpa using f0, by simpa using f3⟩

/-- Every state satisfying the invariant accepts a message: a car with a target and a closed door
accepts a tick; otherwise it is stopped (moving needs a target) and accepts the door button. -/
theorem _root_.Spec.Elevator.S3_proof : Spec.Elevator.S3 :=
  exec.toLTS.invariant_of_inductive inductive_inv fun s h => by
    obtain ⟨hd, hm, _, _, _⟩ := h
    right
    show ∃ a t, exec.toLTS.step s a t
    obtain ⟨floor, target, dr, mv⟩ := s
    simp only at hd hm
    by_cases hmv : mv = true
    · obtain ⟨g, rfl⟩ := Option.ne_none_iff_exists'.mp (hm hmv)
      have hc : dr ≠ door.Open := fun e => by simp [hd e] at hmv
      cases dr with
      | Open => exact absurd rfl hc
      | Closed =>
          refine ⟨msg.Tick, ?_⟩
          by_cases e : g = floor
          · exact ⟨_, (system_step _ _ _).2 ⟨by simp [msgs], by simp [step, e]; rfl⟩⟩
          · by_cases lt : g > floor
            · exact ⟨_, (system_step _ _ _).2 ⟨by simp [msgs], by simp [step, e, lt]; rfl⟩⟩
            · exact ⟨_, (system_step _ _ _).2 ⟨by simp [msgs], by simp [step, e, lt]; rfl⟩⟩
    · refine ⟨msg.Open_door, _, (system_step _ _ _).2 ⟨by simp [msgs], by simp [step, hmv]; rfl⟩⟩

end Proofs.Elevator

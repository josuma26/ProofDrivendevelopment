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

/-! ## L1: a call is answered (liveness)

The car's distance to its target `f` is the measure (`leadsTo_wf`). From a state with target `f`
at distance `k`: an open door is closed (WF1, weak fairness of the close button), then a tick is
possible; ticks keep becoming possible until one is taken (SF1, strong fairness of ticks), and a
tick brings the car one floor closer, or makes it arrive. Nothing else touches the target: calls
are refused while there is one, the door buttons move nothing. -/

def Done (f : ML.int) (s : state) : Prop := s.floor = f ∧ s.door = door.Open ∧ s.target = none

def dist (f : ML.int) (s : state) : ℕ := (f.toInt - s.floor.toInt).natAbs

/-- What the code can do to a car with target `f`. -/
theorem step_target (s t : state) (m : msg) (f : ML.int) (hI : Inv s) (hf : s.target = some f)
    (h : step s m = some t) :
    (m = msg.Open_door ∧ t.target = some f ∧ dist f t = dist f s ∧ t.door = door.Open) ∨
    (m = msg.Close_door ∧ t.target = some f ∧ dist f t = dist f s ∧ t.door = door.Closed) ∨
    (m = msg.Tick ∧ s.door = door.Closed ∧ (Done f t ∨ (t.target = some f ∧ dist f t < dist f s))) := by
  obtain ⟨hd, hm, f0, f3, ht⟩ := hI
  obtain ⟨floor, target, dr, mv⟩ := s
  simp only at hd hm f0 f3 ht hf
  subst hf
  obtain ⟨g0, g3⟩ := ht f rfl
  cases m with
  | Call g => simp [step] at h
  | Open_door =>
      simp only [step] at h; split_ifs at h; cases h
      exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  | Close_door =>
      simp only [step] at h; split_ifs at h; cases h
      exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  | Tick =>
      right; right
      simp only [step] at h
      split_ifs at h with h1 h2 h3
      all_goals refine ⟨rfl, by cases dr <;> simp_all, ?_⟩
      · cases h; left; exact ⟨(by simpa using h2 : f = floor).symm, rfl, rfl⟩
      · cases h; right
        have h3' : floor.toInt < f.toInt := h3
        have e := ML.int.toInt_add_one floor (by omega)
        refine ⟨rfl, ?_⟩; simp only [dist, e]; omega
      · cases h; right
        have h3' : ¬ floor.toInt < f.toInt := h3
        have hne : f.toInt ≠ floor.toInt := fun e => h2 (by simpa using ML.int.toInt_inj.mp e)
        have e := ML.int.toInt_sub_one floor (by omega)
        refine ⟨rfl, ?_⟩; simp only [dist, e]; omega

theorem reach_inv {s : state} (h : exec.toLTS.Reachable s) : Inv s :=
  exec.toLTS.reachable_of_inductive inductive_inv s h

theorem step_of {s t : state} {m : msg} (h : exec.toLTS.step s m t) : step s m = some t :=
  ((system_step s t m).1 h).2

/-- The close button is possible while the door is open. -/
theorem close_enabled (s : state) (h : s.door = door.Open) :
    exec.toLTS.EnabledBy (fun m => m == msg.Close_door) s :=
  ⟨msg.Close_door, _, rfl, (system_step _ _ _).2 ⟨by simp [msgs], by simp [step, h]; rfl⟩⟩

/-- A tick is possible when the car has a target and its door is closed. -/
theorem tick_enabled (s : state) (f : ML.int) (hf : s.target = some f) (h : s.door = door.Closed) :
    exec.toLTS.EnabledBy (fun m => m == msg.Tick) s := by
  obtain ⟨floor, target, dr, mv⟩ := s
  simp only at hf h; subst hf h
  by_cases e : f = floor
  · exact ⟨msg.Tick, _, rfl, (system_step _ _ _).2 ⟨by simp [msgs], by simp [step, e]; rfl⟩⟩
  · by_cases lt : f > floor
    · exact ⟨msg.Tick, _, rfl, (system_step _ _ _).2 ⟨by simp [msgs], by simp [step, e, lt]; rfl⟩⟩
    · exact ⟨msg.Tick, _, rfl, (system_step _ _ _).2 ⟨by simp [msgs], by simp [step, e, lt]; rfl⟩⟩

/-- WF1: an open door with target `f` at distance `k` is closed, keeping target and distance. -/
theorem closes (f : ML.int) (k : ℕ) :
    exec.toLTS.LeadsTo Spec.Elevator.fairness
      (fun s => s.target = some f ∧ dist f s = k ∧ s.door = door.Open)
      (fun s => s.target = some f ∧ dist f s = k ∧ s.door = door.Closed) := by
  refine LTS.wf1 (p := fun m => m == msg.Close_door) (by simp [Spec.Elevator.fairness]) ?_ ?_ ?_
  · rintro s a t hr ⟨hf, hk, ho⟩ - hst
    rcases step_target s t a f (reach_inv hr) hf (step_of hst) with
      ⟨-, h1, h2, h3⟩ | ⟨-, h1, h2, h3⟩ | ⟨-, hc, -⟩
    · left; exact ⟨h1, h2 ▸ hk, h3⟩
    · right; exact ⟨h1, h2 ▸ hk, h3⟩
    · rw [ho] at hc; cases hc
  · rintro s a t hr ⟨hf, hk, ho⟩ - hp hst
    have ha : a = msg.Close_door := by simpa using hp
    subst ha
    rcases step_target s t _ f (reach_inv hr) hf (step_of hst) with ⟨h, -⟩ | ⟨-, h1, h2, h3⟩ | ⟨h, -⟩
    · cases h
    · exact ⟨h1, h2 ▸ hk, h3⟩
    · cases h
  · rintro s - ⟨-, -, ho⟩ -; exact close_enabled s ho

/-- SF1 + WF1: from target `f` at distance `k`, the car arrives or gets closer. -/
theorem progress (f : ML.int) (k : ℕ) :
    exec.toLTS.LeadsTo Spec.Elevator.fairness
      (fun s => s.target = some f ∧ dist f s = k)
      (fun s => Done f s ∨ (s.target = some f ∧ dist f s < k)) := by
  refine LTS.sf1 (p := fun m => m == msg.Tick) (by simp [Spec.Elevator.fairness]) ?_ ?_ ?_
  · rintro s a t hr ⟨hf, hk⟩ - hst
    rcases step_target s t a f (reach_inv hr) hf (step_of hst) with ⟨-, h1, h2, -⟩ | ⟨-, h1, h2, -⟩ | ⟨-, -, h⟩
    · exact Or.inl ⟨h1, h2 ▸ hk⟩
    · exact Or.inl ⟨h1, h2 ▸ hk⟩
    · right; rcases h with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, hk ▸ h2⟩
  · rintro s a t hr ⟨hf, hk⟩ - hp hst
    have ha : a = msg.Tick := by simpa using hp
    subst ha
    rcases step_target s t _ f (reach_inv hr) hf (step_of hst) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
    · cases h
    · cases h
    · rcases h with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, hk ▸ h2⟩
  · -- a tick becomes possible: at once if the door is closed, after the door is closed otherwise
    have hopen := LTS.leadsTo_trans (closes f k) (LTS.leadsTo_of_imp (Q := fun s =>
        exec.toLTS.EnabledBy (fun m => m == msg.Tick) s ∨
          (Done f s ∨ (s.target = some f ∧ dist f s < k)))
      fun s _ ⟨hf, _, hc⟩ => Or.inl (tick_enabled s f hf hc))
    have hclosed : exec.toLTS.LeadsTo Spec.Elevator.fairness
        (fun s => s.target = some f ∧ dist f s = k ∧ s.door = door.Closed)
        (fun s => exec.toLTS.EnabledBy (fun m => m == msg.Tick) s ∨
          (Done f s ∨ (s.target = some f ∧ dist f s < k))) :=
      LTS.leadsTo_of_imp fun s _ ⟨hf, _, hc⟩ => Or.inl (tick_enabled s f hf hc)
    refine LTS.leadsTo_mono (LTS.leadsTo_or hopen hclosed) ?_ (fun _ h => h)
    rintro s ⟨⟨hf, hk⟩, -⟩
    by_cases hd : s.door = door.Open
    · exact Or.inl ⟨hf, hk, hd⟩
    · exact Or.inr ⟨hf, hk, by cases h : s.door <;> simp_all⟩

theorem _root_.Spec.Elevator.L1_proof : Spec.Elevator.L1 := fun f =>
  LTS.leadsTo_wf (dist f) fun k => progress f k

end Proofs.Elevator

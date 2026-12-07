import Spec.Rover
import Proofs.Fixmat
import Proofs.Cmdlink
open Aeneas Aeneas.Std Result PDD

/-! Proofs for `Spec.Rover`. -/

namespace Proofs.Rover
open Spec.Rover

/-! ## Models (R5) -/

theorem _root_.Spec.Rover.R5_proof : Spec.Rover.R5 :=
  ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## Planner and supervisor (R6, R7) -/

theorem desired_spec (v : I64) : rover.planner.desired v ⦃ r => r.val = desiredModel v.val ⦄ := by
  unfold rover.planner.desired desiredModel
  split
  · simp only [WP.spec_ok]; have : v.val < 0 := by scalar_tac
    simp; omega
  · simp only [WP.spec_ok]; have : 0 ≤ v.val := by scalar_tac
    simp [this]

theorem _root_.Spec.Rover.R6_proof : Spec.Rover.R6 := desired_spec

theorem desiredModel_nonneg (v : ℤ) : 0 ≤ desiredModel v := le_max_right _ _

theorem absLim_vmax (lim : rover.supervisor.Limits) (h : 0 ≤ lim.v_max.val) :
    ((absLim lim).vmax : ℤ) = lim.v_max.val := by
  simp [absLim, Int.toNat_of_nonneg h]

theorem limit_spec (lim : rover.supervisor.Limits) (st : Bool) (des d : I64) (hl : LimOk lim) :
    rover.supervisor.limit lim st des d ⦃ r => r.val = limitModel (absLim lim) st des.val d.val ⦄ := by
  have hv := absLim_vmax lim hl.1
  unfold rover.supervisor.limit
  split
  · rename_i hst; simp [limitModel, hst]
  · rename_i hst
    split
    · rename_i hd
      have : d.val < (absLim lim).dstop := by simp [absLim]; scalar_tac
      simp [limitModel, this]
    · rename_i hd
      have hd' : ¬ d.val < (absLim lim).dstop := by simp [absLim]; scalar_tac
      apply WP.spec_bind (Pₘ := fun cap : I64 =>
        cap.val = if d.val < (absLim lim).dslow then (absLim lim).vslow else (absLim lim).vmax)
      · split
        · rename_i hs; have : d.val < (absLim lim).dslow := by simp [absLim]; scalar_tac
          simp only [WP.spec_ok, if_pos this]; rfl
        · rename_i hs; have : ¬ d.val < (absLim lim).dslow := by simp [absLim]; scalar_tac
          simp only [WP.spec_ok, if_neg this, hv]
      intro cap hcap
      have hst' : ¬ st = true := by simpa using hst
      split
      · rename_i hgt
        have : cap.val < des.val := by scalar_tac
        simp only [WP.spec_ok, limitModel, hst', hd', ← hcap]
        simp [min_eq_right (le_of_lt this)]
      · rename_i hle
        have : des.val ≤ cap.val := by scalar_tac
        simp only [WP.spec_ok, limitModel, hst', hd', ← hcap]
        simp [min_eq_left this]

theorem _root_.Spec.Rover.R7_proof : Spec.Rover.R7 := fun lim st des d hl => limit_spec lim st des d hl

/-- The decided speed is between 0 and the applicable cap. -/
theorem limitModel_bounds (c : Cfg) (hc : CfgOk c) (st : Bool) (des d : ℤ) (hdes : 0 ≤ des) :
    0 ≤ limitModel c st des d ∧ limitModel c st des d ≤ (if d < c.dslow then c.vslow else c.vmax) := by
  obtain ⟨h1, h2, _, _, _⟩ := hc
  unfold limitModel
  split
  · constructor; · exact le_rfl
    split <;> omega
  · constructor
    · apply le_min hdes; split <;> omega
    · exact min_le_right _ _

/-! ## Kinematics and motor (R8, R9) via the verified matrix library -/
section Kin
open Proofs.Fixmat (ent psum DotOk Fits128 mulF Filled mat_mul_spec mat_add_total)

theorem vec2_ent (l : List I64) : vec2 l = (ent l 0, ent l 1) := rfl

theorem heading_bounds {h : Slice I64} (hH : HeadingOk (vec2 h.val)) (i : ℕ) (hi : i < 2) :
    -65536 ≤ ent h.val i ∧ ent h.val i ≤ 65536 := by
  obtain ⟨a, b, c, d⟩ := hH
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact ⟨a, b⟩
  · exact ⟨c, d⟩

/-- `⌊h·s/2¹⁶⌋` for a unit heading component and a non-negative speed stays within `[-s-1, s]`. -/
theorem disp_bounds (hv s : ℤ) (h1 : -65536 ≤ hv) (h2 : hv ≤ 65536) (hs : 0 ≤ s) :
    -s - 1 ≤ hv * s / 65536 ∧ hv * s / 65536 ≤ s := by
  constructor
  · have : -(65536 * s) ≤ hv * s := by nlinarith
    have h3 : (-(65536 * s)) / 65536 ≤ hv * s / 65536 := Int.ediv_le_ediv (by norm_num) this
    have : (-(65536 * s)) / 65536 = -s := by omega
    omega
  · have : hv * s ≤ 65536 * s := by nlinarith
    have h3 : hv * s / 65536 ≤ (65536 * s) / 65536 := Int.ediv_le_ediv (by norm_num) this
    have : (65536 * s) / 65536 = s := by omega
    omega

theorem advance_spec (pos h : Slice I64) (s : I64) (hp : pos.val.length = 2) (hh : h.val.length = 2)
    (hH : HeadingOk (vec2 h.val)) (hs : 0 ≤ s.val)
    (hfit : let p' := advanceModel (vec2 pos.val) (vec2 h.val) s.val
      I64.min ≤ p'.1 ∧ p'.1 ≤ I64.max ∧ I64.min ≤ p'.2 ∧ p'.2 ≤ I64.max) :
    rover.kinematics.advance pos h s ⦃ v => v.val.length = 2 ∧
      vec2 v.val = advanceModel (vec2 pos.val) (vec2 h.val) s.val ⦄ := by
  unfold rover.kinematics.advance
  apply WP.spec_bind (Pₘ := fun sl : Slice I64 => sl.val = [s]) (by simp [lift, Array.to_slice, Array.make])
  intro sl hsl
  have hmax : I64.max = 2 ^ 63 - 1 := by scalar_tac
  have hmin : I64.min = -2 ^ 63 := by scalar_tac
  have hsmax : s.val ≤ 2 ^ 63 - 1 := by scalar_tac
  have hdot : ∀ i < (2#usize).val, ∀ j < (1#usize).val,
      DotOk h.val sl.val i j (1#usize).val (1#usize).val := by
    intro i hi j hj
    have hi : i < 2 := by simpa using hi
    have hj : j < 1 := by simpa using hj
    simp only [show (1#usize).val = 1 by simp]
    have hj0 : j = 0 := by omega
    subst hj0
    have hb := heading_bounds hH i (by simpa using hi)
    have hp1 : psum h.val sl.val i 0 1 1 1 = ent h.val i * s.val := by
      simp [psum, ent, hsl]
    have hd := disp_bounds (ent h.val i) s.val hb.1 hb.2 hs
    have h128min : I128.min = -2 ^ 127 := by scalar_tac
    have h128max : I128.max = 2 ^ 127 - 1 := by scalar_tac
    refine ⟨fun L hL => ?_, ?_, ?_⟩
    · rcases Nat.lt_or_eq_of_le hL with h0 | h1
      · have : L = 0 := by omega
        subst this; simp [psum, Fits128, h128min, h128max]
      · subst h1; rw [hp1]; unfold Fits128
        rw [h128min, h128max]
        constructor <;> nlinarith [hb.1, hb.2, hs, hsmax]
    · rw [hp1, hmin]; omega
    · rw [hp1, hmax]; omega
  apply WP.spec_bind (mat_mul_spec h sl 2#usize 1#usize 1#usize
    (by simp [Spec.Fixmat.Shape, hh]) (by simp [Spec.Fixmat.Shape, hsl]) (by simp; scalar_tac) hdot)
  intro disp hdisp
  have hdl : disp.val.length = 2 := by simpa using hdisp.1
  have hde : ∀ i < 2, ent disp.val i = ent h.val i * s.val / 65536 := by
    intro i hi
    have := hdisp.ent (R := 2) (i := i) (j := 0) (by simpa using hi) (by simp)
    simpa [mulF, psum, ent, hsl] using this
  obtain ⟨f1, f2, f3, f4⟩ := hfit
  apply WP.spec_mono (mat_add_total pos (alloc.vec.Vec.deref disp) 2#usize 1#usize
    (by simp [Spec.Fixmat.Shape, hp]) (by simp [Spec.Fixmat.Shape, alloc.vec.Vec.deref, hdl]) ?_)
  · rintro v ⟨hl, hv⟩
    refine ⟨by simpa using hl, ?_⟩
    have e0 := hv 0 (by simp); have e1 := hv 1 (by simp)
    simp only [alloc.vec.Vec.deref, Slice.from_val] at e0 e1
    rw [vec2_ent, e0, e1, hde 0 (by omega), hde 1 (by omega)]
    simp [advanceModel, vec2_ent]
  · intro t ht
    have ht : t < 2 := by simpa using ht
    simp only [alloc.vec.Vec.deref, Slice.from_val]
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl
    · rw [hde 0 (by omega)]; simp only [advanceModel, vec2_ent] at f1 f2; exact ⟨f1, f2⟩
    · rw [hde 1 (by omega)]; simp only [advanceModel, vec2_ent] at f3 f4; exact ⟨f3, f4⟩

theorem drive_spec (pos h : Slice I64) (s : I64) (hp : pos.val.length = 2) (hh : h.val.length = 2)
    (hH : HeadingOk (vec2 h.val)) (hs : 0 ≤ s.val)
    (hfit : let p' := advanceModel (vec2 pos.val) (vec2 h.val) s.val
      I64.min ≤ p'.1 ∧ p'.1 ≤ I64.max ∧ I64.min ≤ p'.2 ∧ p'.2 ≤ I64.max) :
    rover.motor.drive pos h s ⦃ v => v.val.length = 2 ∧
      vec2 v.val = advanceModel (vec2 pos.val) (vec2 h.val) s.val ⦄ := by
  unfold rover.motor.drive
  exact advance_spec pos h s hp hh hH hs hfit

theorem _root_.Spec.Rover.R8_proof : Spec.Rover.R8 := fun pos h s hp hh hH hs hfit =>
  ⟨advance_spec pos h s hp hh hH hs hfit, drive_spec pos h s hp hh hH hs hfit⟩

theorem advanceModel_zero (p h : ℤ × ℤ) : advanceModel p h 0 = p := by simp [advanceModel]

theorem _root_.Spec.Rover.R9_proof : Spec.Rover.R9 := by
  intro pos h hp hh hH
  have hb : ∀ i, I64.min ≤ ent pos.val i ∧ ent pos.val i ≤ I64.max := fun i =>
    Proofs.Fixmat.ent_bounds pos.val i
  have h0 : (0#i64 : I64).val = 0 := by simp
  apply WP.spec_mono (drive_spec pos h 0#i64 hp hh hH (by rw [h0])
    (by simp only [h0, advanceModel_zero, vec2_ent]; exact ⟨(hb 0).1, (hb 0).2, (hb 1).1, (hb 1).2⟩))
  rintro v ⟨hl, hv⟩
  simp only [h0, advanceModel_zero] at hv
  apply Proofs.Fixmat.list_ext_ent (by rw [hl, hp])
  intro t ht
  rw [hl] at ht
  have : t = 0 ∨ t = 1 := by omega
  rcases this with rfl | rfl
  · exact congrArg Prod.fst hv
  · exact congrArg Prod.snd hv

end Kin

/-! ## Supervisor control and the whole cycle (R19, R10) -/

theorem control_spec (lim : rover.supervisor.Limits) (st : Bool) (des d : I64) (pos h : Slice I64)
    (hl : LimOk lim) (hp : pos.val.length = 2) (hh : h.val.length = 2) (hH : HeadingOk (vec2 h.val))
    (hdes : 0 ≤ des.val)
    (hfit : let p' := advanceModel (vec2 pos.val) (vec2 h.val) (limitModel (absLim lim) st des.val d.val)
      I64.min ≤ p'.1 ∧ p'.1 ≤ I64.max ∧ I64.min ≤ p'.2 ∧ p'.2 ≤ I64.max) :
    rover.supervisor.control lim st des d pos h ⦃ r =>
      r.1.val = limitModel (absLim lim) st des.val d.val ∧ r.2.val.length = 2 ∧
      vec2 r.2.val = advanceModel (vec2 pos.val) (vec2 h.val) (limitModel (absLim lim) st des.val d.val) ⦄ := by
  unfold rover.supervisor.control
  apply WP.spec_bind (limit_spec lim st des d hl)
  intro sp hsp
  have hnn : 0 ≤ sp.val := by rw [hsp]; exact (limitModel_bounds _ hl.2 st des.val d.val hdes).1
  apply WP.spec_bind (drive_spec pos h sp hp hh hH hnn (by rw [hsp]; exact hfit))
  intro v hv
  simp only [WP.spec_ok]
  exact ⟨hsp, hv.1, by rw [hv.2, hsp]⟩

theorem _root_.Spec.Rover.R19_proof : Spec.Rover.R19 :=
  fun lim st des d pos h hl hp hh hH hdes hfit => control_spec lim st des d pos h hl hp hh hH hdes hfit

theorem cycle_spec (q : cmdlink.Queue) (g : cmdlink.Gate) (sp : Bool) (vel : I64)
    (lim : rover.supervisor.Limits) (d : I64) (pos h : Slice I64)
    (hq : Spec.Cmdlink.QueueOk q) (hg : Spec.Cmdlink.GateOk g) (hl : LimOk lim)
    (hp : pos.val.length = 2) (hh : h.val.length = 2) (hH : HeadingOk (vec2 h.val))
    (hfit : let r := cycleModel (absLim lim) (Spec.Cmdlink.absCtl q g sp vel) d.val (vec2 pos.val) (vec2 h.val)
      I64.min ≤ r.2.2.1 ∧ r.2.2.1 ≤ I64.max ∧ I64.min ≤ r.2.2.2 ∧ r.2.2.2 ≤ I64.max) :
    rover.cycle q g sp vel lim d pos h ⦃ r =>
      Spec.Cmdlink.QueueOk r.2.1 ∧ Spec.Cmdlink.GateOk r.2.2.1 ∧ r.1.2.val.length = 2 ∧
      (Spec.Cmdlink.absCtl r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2, r.1.1.val, vec2 r.1.2.val) =
        cycleModel (absLim lim) (Spec.Cmdlink.absCtl q g sp vel) d.val (vec2 pos.val) (vec2 h.val) ⦄ := by
  unfold rover.cycle
  step with Proofs.Cmdlink.step_spec q g sp vel hq hg as ⟨ q1, g1, sp1, vel1, hq1, hcap1, hg1, habs ⟩
  apply WP.spec_bind (desired_spec vel1)
  intro des hdes
  simp only [cmdlink.is_stopped]
  apply WP.spec_bind (Pₘ := fun b : Bool => b = g1.stopped) (by simp)
  intro b hb
  subst hb
  have hst : g1.stopped = (Spec.Cmdlink.ctlStep (Spec.Cmdlink.absCtl q g sp vel)).gate.stopped := by
    rw [← habs]; rfl
  have hv1 : vel1.val = (Spec.Cmdlink.ctlStep (Spec.Cmdlink.absCtl q g sp vel)).vel := by
    rw [← habs]; rfl
  have hdes' : des.val = desiredModel (Spec.Cmdlink.ctlStep (Spec.Cmdlink.absCtl q g sp vel)).vel := by
    rw [hdes, hv1]
  have hfit' := hfit
  simp only [cycleModel] at hfit'
  rw [← hst, ← hdes'] at hfit'
  apply WP.spec_bind (control_spec lim g1.stopped des d pos h hl hp hh hH
    (by rw [hdes]; exact desiredModel_nonneg _) hfit')
  rintro ⟨s1, v1⟩ ⟨hs1, hl1, hv1'⟩
  simp only [WP.spec_ok]
  refine ⟨hq1, hg1, hl1, ?_⟩
  simp only [cycleModel, ← habs]
  rw [hs1, hv1']
  simp only [Spec.Cmdlink.absCtl, Spec.Cmdlink.absGate] at hst hdes' ⊢
  rw [hdes]

theorem _root_.Spec.Rover.R10_proof : Spec.Rover.R10 :=
  fun q g sp vel lim d pos h hq hg hl hp hh hH hfit => cycle_spec q g sp vel lim d pos h hq hg hl hp hh hH hfit

/-! ## System level: safety invariants (R11–R16), link refinement (R20), sample (C1) -/
section Sys
open Spec.Cmdlink

/-- Non-controller link actions leave the gate and velocity alone and only add to `sent`. -/
theorem link_step_frame {C K : ℕ} {l l' : Sys} {a : Act} (ha : a ≠ .control) (h : SysStep C K l a l') :
    l'.gate = l.gate ∧ l'.vel = l.vel ∧ ∀ m ∈ l.sent, m ∈ l'.sent := by
  cases a with
  | send m => obtain ⟨_, _, _, rfl⟩ := h; exact ⟨rfl, rfl, fun x hx => List.mem_append_left _ hx⟩
  | inject m => obtain ⟨_, _, rfl⟩ := h; exact ⟨rfl, rfl, fun x hx => hx⟩
  | replay m => obtain ⟨_, _, rfl⟩ := h; exact ⟨rfl, rfl, fun x hx => hx⟩
  | estop => subst h; exact ⟨rfl, rfl, fun x hx => hx⟩
  | control => exact absurd rfl ha

/-- The rover's inductive invariant. -/
structure RInv (C : ℕ) (c : Cfg) (s : RState) : Prop where
  link : Proofs.Cmdlink.Inv C c.vmax s.link
  distPos : 0 < s.dist
  distLe : s.dist ≤ s.d0
  speedNN : 0 ≤ s.speed
  speedCap : s.speed ≤ if s.seen < c.dslow then c.vslow else c.vmax
  stopZone : s.seen < c.dstop → s.speed = 0
  latch : s.link.gate.stopped = true → s.speed = 0 ∧ s.pos = s.prevPos
  origin : s.speed ≠ 0 → ∃ m ∈ s.link.sent, m.kind = 0 ∧ s.speed ≤ m.value
  travel1 : |s.pos.1 - s.pos0.1| ≤ 2 * (s.d0 - s.dist)
  travel2 : |s.pos.2 - s.pos0.2| ≤ 2 * (s.d0 - s.dist)
  margin : min s.d0 (min (c.dslow - c.vmax) (c.dstop - c.vslow)) ≤ s.dist

theorem travel_step (p0 p hv v D : ℤ) (hp : |p - p0| ≤ D) (h1 : -65536 ≤ hv) (h2 : hv ≤ 65536)
    (hv0 : 0 ≤ v) : |p + hv * v / 65536 - p0| ≤ D + 2 * v := by
  rcases Nat.lt_or_ge 0 v.toNat with hpos | hz
  · have hb := disp_bounds hv v h1 h2 hv0
    rw [abs_le] at hp ⊢
    constructor <;> omega
  · have : v = 0 := by omega
    subst this; simpa using hp

theorem rinv_inductive (C K : ℕ) (c : Cfg) (h : ℤ × ℤ) (hc : CfgOk c) (hH : HeadingOk h) :
    (roverSystem C K c h).Inductive (RInv C c) := by
  obtain ⟨cs0, cs1, cs2, cs3, cs4⟩ := hc
  constructor
  · rintro s ⟨hl, hd0, hdist, hseen, hsp, hpos, hprev⟩
    refine ⟨(Proofs.Cmdlink.inv_inductive C c.vmax K).1 _ hl, by omega, by omega, by omega, ?_, by simp [hsp],
      ?_, by simp [hsp], ?_, ?_, ?_⟩
    · rw [hsp]; split <;> omega
    · intro hst; rw [hl] at hst; simp at hst
    · rw [hpos, hdist]; simp
    · rw [hpos, hdist]; simp
    · rw [hdist]; exact min_le_left _ _
  · intro s a t hs hst
    cases a with
    | link a =>
      obtain ⟨ha, l', hl', rfl⟩ := hst
      obtain ⟨hg, -, hsent⟩ := link_step_frame ha hl'
      refine ⟨(Proofs.Cmdlink.inv_inductive C c.vmax K).2 _ _ _ hs.link hl', hs.distPos, hs.distLe,
        hs.speedNN, hs.speedCap, hs.stopZone, ?_, ?_, hs.travel1, hs.travel2, hs.margin⟩
      · intro hst; rw [hg] at hst; exact hs.latch hst
      · intro hne
        obtain ⟨m, hm, hk⟩ := hs.origin hne
        exact ⟨m, hsent m hm, hk⟩
    | cycle =>
      obtain ⟨l', hl', rfl⟩ := hst
      have hinv' := (Proofs.Cmdlink.inv_inductive C c.vmax K).2 s.link .control l' hs.link hl'
      set v := limitModel c l'.gate.stopped (desiredModel l'.vel) s.dist with hv
      have hb := limitModel_bounds c ⟨cs0, cs1, cs2, cs3, cs4⟩ l'.gate.stopped (desiredModel l'.vel) s.dist
        (desiredModel_nonneg _)
      rw [← hv] at hb
      have hstopz : s.dist < c.dstop → v = 0 := by
        intro hd; simp [hv, limitModel, hd]
      have hlatch : l'.gate.stopped = true → v = 0 := by
        intro hst; simp [hv, limitModel, hst]
      have hcap : v ≤ if s.dist < c.dslow then c.vslow else ↑c.vmax := hb.2
      have hdl := hs.distLe
      have hv0 := hb.1
      refine ⟨hinv', ?_, by simp only; omega, hb.1, hcap, hstopz, ?_, ?_, ?_, ?_, ?_⟩
      · simp only
        by_cases hd : s.dist < c.dstop
        · rw [hstopz hd]; simpa using hs.distPos
        · by_cases hd2 : s.dist < c.dslow
          · rw [if_pos hd2] at hcap; omega
          · rw [if_neg hd2] at hcap; omega
      · intro hst
        have h0 := hlatch hst
        refine ⟨h0, ?_⟩
        simp only; rw [h0, advanceModel_zero]
      · intro hne
        have hvpos : 0 < v := lt_of_le_of_ne hb.1 (Ne.symm hne)
        have hvle : v ≤ desiredModel l'.vel := by
          simp only [hv, limitModel]
          split
          · exact desiredModel_nonneg _
          · exact min_le_left _ _
        have hvel : 0 < l'.vel := by
          unfold desiredModel at hvle
          rcases le_total l'.vel 0 with h0 | h0
          · rw [max_eq_right h0] at hvle; omega
          · rw [max_eq_left h0] at hvle; omega
        obtain ⟨m, hm, hk, hval⟩ := hinv'.origin (ne_of_gt hvel)
        refine ⟨m, hinv'.appliedSent m hm, hk, ?_⟩
        rw [hval]; unfold desiredModel at hvle; rw [max_eq_left (le_of_lt hvel)] at hvle; exact hvle
      · simp only [advanceModel]
        have := travel_step s.pos0.1 s.pos.1 h.1 v (2 * (s.d0 - s.dist)) hs.travel1 hH.1 hH.2.1 hb.1
        convert this using 1; ring
      · simp only [advanceModel]
        have := travel_step s.pos0.2 s.pos.2 h.2 v (2 * (s.d0 - s.dist)) hs.travel2 hH.2.2.1 hH.2.2.2 hb.1
        convert this using 1; ring
      · -- margin: no move inside D_stop; at most V_slow inside D_slow; at most V_max outside
        simp only
        have hm := hs.margin
        rw [min_le_iff, min_le_iff] at hm ⊢
        by_cases hd : s.dist < c.dstop
        · rw [hstopz hd]; simpa using hm
        · by_cases hd2 : s.dist < c.dslow
          · rw [if_pos hd2] at hcap; right; right; omega
          · rw [if_neg hd2] at hcap; right; left; omega

theorem rover_inv {C K : ℕ} {c : Cfg} {h : ℤ × ℤ} (hc : CfgOk c) (hH : HeadingOk h) {s : RState}
    (hs : (roverSystem C K c h).Reachable s) : RInv C c s :=
  (roverSystem C K c h).reachable_of_inductive (rinv_inductive C K c h hc hH) s hs

theorem _root_.Spec.Rover.R11_proof : Spec.Rover.R11 := fun _ _ _ _ hc hH s hs => (rover_inv hc hH hs).latch
theorem _root_.Spec.Rover.R12_proof : Spec.Rover.R12 := by
  intro C K c h hc hH s hs
  have hi := rover_inv hc hH hs
  refine ⟨hi.stopZone, fun hd => ?_⟩
  have := hi.speedCap; rwa [if_pos hd] at this
theorem _root_.Spec.Rover.R13_proof : Spec.Rover.R13 := fun _ _ _ _ hc hH s hs =>
  ⟨(rover_inv hc hH hs).distPos, (rover_inv hc hH hs).margin⟩

/-- R23: a link step only replaces the command-link part of the state. -/
theorem _root_.Spec.Rover.R23_proof : Spec.Rover.R23 := by
  rintro C K c h s a t ⟨-, l', -, rfl⟩
  exact ⟨rfl, rfl⟩
theorem _root_.Spec.Rover.R14_proof : Spec.Rover.R14 := by
  intro C K c h hc hH s hs
  have hi := rover_inv hc hH hs
  refine ⟨hi.speedNN, ?_⟩
  have := hi.speedCap
  obtain ⟨_, h1, _⟩ := hc
  split at this <;> omega
theorem _root_.Spec.Rover.R15_proof : Spec.Rover.R15 := fun _ _ _ _ hc hH s hs => (rover_inv hc hH hs).origin
theorem _root_.Spec.Rover.R16_proof : Spec.Rover.R16 := fun _ _ _ _ hc hH s hs =>
  ⟨(rover_inv hc hH hs).travel1, (rover_inv hc hH hs).travel2⟩

theorem _root_.Spec.Rover.R20_proof : Spec.Rover.R20 := by
  intro C K c h
  constructor
  · intro s hs; exact hs.1
  · intro s a t _ hst
    right
    cases a with
    | link a => obtain ⟨_, l', hl', rfl⟩ := hst; exact ⟨a, hl'⟩
    | cycle => obtain ⟨l', hl', rfl⟩ := hst; exact ⟨.control, hl'⟩

theorem _root_.Spec.Rover.C1_proof : Spec.Rover.C1 := by
  intro C K c h
  have hsub := Spec.Cmdlink.C1_proof C c.vmax K
  constructor
  · intro s hs
    simp only [ExecLTS.toLTS, roverSample, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
    obtain ⟨d0, hd0, rfl⟩ := hs
    refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
    rcases hd0 with rfl | rfl <;> simp
  · intro s a t hst
    simp only [ExecLTS.toLTS, roverSample, roverNext, List.mem_append] at hst
    rcases hst with hlink | hcyc
    · obtain ⟨⟨a', l'⟩, hmem, he⟩ := List.mem_filterMap.mp hlink
      split at he
      · simp at he
      · rename_i hne
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨hne, l', hsub.2 _ _ _ hmem, rfl⟩
    · split at hcyc
      · rename_i l' hfind
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hcyc
        obtain ⟨rfl, rfl⟩ := hcyc
        obtain ⟨⟨a', l''⟩, hf, he⟩ := Option.map_eq_some_iff.mp hfind
        have hmem := List.mem_of_find?_eq_some hf
        have ha := List.find?_some hf
        simp only [decide_eq_true_eq] at ha
        simp only at he; subst he; subst ha
        exact ⟨l'', hsub.2 _ _ _ hmem, rfl⟩
      · simp at hcyc

end Sys

/-! ## Partial correctness of the Rust cycle (for the refinement R17) -/
section Partial
open Proofs.Fixmat (ent bind_eq_ok' mulF psum Filled mat_mul_partial mat_add_exact)

theorem advance_partial (pos h : Slice I64) (s : I64) (hp : pos.val.length = 2) (hh : h.val.length = 2)
    (v : alloc.vec.Vec I64) (hv : rover.kinematics.advance pos h s = ok v) :
    v.val.length = 2 ∧ vec2 v.val = advanceModel (vec2 pos.val) (vec2 h.val) s.val := by
  unfold rover.kinematics.advance at hv
  obtain ⟨sl, hsl1, hv⟩ := bind_eq_ok' hv
  have hsl : sl.val = [s] :=
    Proofs.Fixmat.of_spec_eq_ok (P := fun sl : Slice I64 => sl.val = [s])
      (by simp [lift, Array.to_slice, Array.make]) hsl1
  obtain ⟨disp, hd1, hv⟩ := bind_eq_ok' hv
  obtain ⟨hdisp, _⟩ := mat_mul_partial h sl 2#usize 1#usize 1#usize
    (by simp [Spec.Fixmat.Shape, hh]) (by simp [Spec.Fixmat.Shape, hsl]) disp hd1
  have hdl : disp.val.length = 2 := by simpa using hdisp.1
  have hde : ∀ i < 2, ent disp.val i = ent h.val i * s.val / 65536 := by
    intro i hi
    have := hdisp.ent (R := 2) (i := i) (j := 0) (by simpa using hi) (by simp)
    simpa [mulF, psum, ent, hsl] using this
  obtain ⟨hl, he⟩ := mat_add_exact pos (alloc.vec.Vec.deref disp) 2#usize 1#usize
    (by simp [Spec.Fixmat.Shape, hp]) (by simp [Spec.Fixmat.Shape, alloc.vec.Vec.deref, hdl]) v hv
  refine ⟨by simpa using hl, ?_⟩
  have e0 := he 0 (by simp); have e1 := he 1 (by simp)
  simp only [alloc.vec.Vec.deref, Slice.from_val] at e0 e1
  rw [vec2_ent, e0, e1, hde 0 (by omega), hde 1 (by omega)]
  simp [advanceModel, vec2_ent]

theorem cycle_partial (q : cmdlink.Queue) (g : cmdlink.Gate) (sp : Bool) (vel : I64)
    (lim : rover.supervisor.Limits) (d : I64) (pos h : Slice I64)
    (hq : Spec.Cmdlink.QueueOk q) (hg : Spec.Cmdlink.GateOk g) (hl : LimOk lim)
    (hp : pos.val.length = 2) (hh : h.val.length = 2) (res) (hres : rover.cycle q g sp vel lim d pos h = ok res) :
    cmdlink.step q g sp vel = ok res.2 ∧ res.1.2.val.length = 2 ∧
      (Spec.Cmdlink.absCtl res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2, res.1.1.val, vec2 res.1.2.val) =
        cycleModel (absLim lim) (Spec.Cmdlink.absCtl q g sp vel) d.val (vec2 pos.val) (vec2 h.val) := by
  unfold rover.cycle at hres
  obtain ⟨⟨q1, g1, sp1, vel1⟩, hstep, hres⟩ := bind_eq_ok' hres
  have habs := (Proofs.Cmdlink.of_spec_eq_ok (Proofs.Cmdlink.step_spec q g sp vel hq hg) hstep).2.2.2
  obtain ⟨des, hdes1, hres⟩ := bind_eq_ok' hres
  have hdes := Proofs.Fixmat.of_spec_eq_ok (desired_spec vel1) hdes1
  obtain ⟨b, hb1, hres⟩ := bind_eq_ok' hres
  have hb : b = g1.stopped := by simp [cmdlink.is_stopped] at hb1; exact hb1.symm
  subst hb
  obtain ⟨⟨s1, v1⟩, hctl, hres⟩ := bind_eq_ok' hres
  have hres' := Result.ok_injective hres
  subst hres'
  unfold rover.supervisor.control at hctl
  obtain ⟨sp', hsp1, hctl⟩ := bind_eq_ok' hctl
  have hsp := Proofs.Fixmat.of_spec_eq_ok (limit_spec lim g1.stopped des d hl) hsp1
  obtain ⟨v', hv1, hctl⟩ := bind_eq_ok' hctl
  have he := Result.ok_injective hctl
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  unfold rover.motor.drive at hv1
  obtain ⟨hvl, hvv⟩ := advance_partial pos h sp' hp hh v' hv1
  refine ⟨hstep, hvl, ?_⟩
  have hst : g1.stopped = (Spec.Cmdlink.ctlStep (Spec.Cmdlink.absCtl q g sp vel)).gate.stopped := by
    rw [← habs]; rfl
  have hv1' : vel1.val = (Spec.Cmdlink.ctlStep (Spec.Cmdlink.absCtl q g sp vel)).vel := by
    rw [← habs]; rfl
  simp only [cycleModel, ← habs]
  rw [hvv, hsp, hdes, hst, hv1']
  simp only [habs]

end Partial

/-! ## The running Rust rover refines the model (R17) and never crashes (R18) -/
section Impl
open Spec.Cmdlink

abbrev Vof (lim : rover.supervisor.Limits) : ℕ := lim.v_max.val.toNat

/-- A link action of the Rust system is the same action in the model, or invisible (refused push). -/
theorem impl_link_same {C V K : ℕ} {r r' : RSys} {a : Act} (h : Proofs.Cmdlink.IInv C V r)
    (hst : (implSystem C V K).step r a r') :
    absSys r' = absSys r ∨ SysStep C K (absSys r) a (absSys r') := by
  cases a with
  | send m =>
    obtain ⟨hsnd, hseq, hK, rm, b, q', hrm, hpush, rfl⟩ := Proofs.Cmdlink.impl_send hst
    have hp := Proofs.Cmdlink.of_spec_eq_ok (Proofs.Cmdlink.push_spec r.q rm h.qok) hpush
    right; refine ⟨hsnd, hseq, hK, ?_⟩
    simp only [absSys]
    rw [h.cap] at hp
    split at hp
    · rename_i hroom
      have : r.q.len.val < C := by simpa using hroom
      simp [this, hp.2.2.2, hrm]
    · rename_i hroom
      have : C ≤ r.q.len.val := by simp at hroom; omega
      simp [this, hp.2.2.2]
  | inject m =>
    obtain ⟨hns, rm, b, q', hrm, hpush, rfl⟩ := Proofs.Cmdlink.impl_inject hst
    have hp := Proofs.Cmdlink.of_spec_eq_ok (Proofs.Cmdlink.push_spec r.q rm h.qok) hpush
    rw [h.cap] at hp
    split at hp
    · rename_i hroom
      right; refine ⟨by simpa [absSys] using hroom, hns, ?_⟩
      simp [absSys, hp.2.2.2, hrm]
    · left; simp [absSys, hp.2.2.2]
  | replay m =>
    obtain ⟨hm, rm, b, q', hrm, hpush, rfl⟩ := Proofs.Cmdlink.impl_replay hst
    have hp := Proofs.Cmdlink.of_spec_eq_ok (Proofs.Cmdlink.push_spec r.q rm h.qok) hpush
    rw [h.cap] at hp
    split at hp
    · rename_i hroom
      right; refine ⟨by simpa [absSys] using hroom, by simpa [absSys] using hm, ?_⟩
      simp [absSys, hp.2.2.2, hrm]
    · left; simp [absSys, hp.2.2.2]
  | estop => rw [Proofs.Cmdlink.impl_estop hst]; right; rfl
  | control =>
    obtain ⟨res, hstep, rfl⟩ := Proofs.Cmdlink.impl_control hst
    obtain ⟨_, _, _, habs⟩ := Proofs.Cmdlink.of_spec_eq_ok (Proofs.Cmdlink.step_spec _ _ _ _ h.qok h.gok) hstep
    right
    simp only [SysStep]
    have hc : toCtl (absSys r) = absCtl r.q r.g r.sp r.vel := rfl
    rw [hc, ← habs]
    rfl

/-- The Rust cycle's command-link part is an `implSystem` controller step. -/
theorem cycle_link_step {C V K : ℕ} (r : RSys) (res : cmdlink.Queue × cmdlink.Gate × Bool × I64)
    (hstep : cmdlink.step r.q r.g r.sp r.vel = ok res) :
    (implSystem C V K).step r .control
      { r with q := res.1, g := res.2.1, sp := res.2.2.1, vel := res.2.2.2,
               applied := r.applied ++ (acceptedNext (absSys r)).toList } :=
  Proofs.Cmdlink.control_of_step r res hstep

/-- Implementation invariant. -/
structure IRInv (C : ℕ) (lim : rover.supervisor.Limits) (s : IRState) : Prop where
  cm : Proofs.Cmdlink.IInv C (Vof lim) s.r
  posLen : s.pos.val.length = 2
  d0max : s.d0 ≤ I64.max
  d0pos : 0 < s.d0
  m1 : I64.min + 2 * s.d0 ≤ s.pos0.1
  m2 : s.pos0.1 + 2 * s.d0 ≤ I64.max
  m3 : I64.min + 2 * s.d0 ≤ s.pos0.2
  m4 : s.pos0.2 + 2 * s.d0 ≤ I64.max

theorem irinv_inductive (C K : ℕ) (lim : rover.supervisor.Limits) (hs : Slice I64) (hC : 1 ≤ C)
    (hl : LimOk lim) (hh : hs.val.length = 2) : (implRover C K lim hs).Inductive (IRInv C lim) := by
  constructor
  · rintro s ⟨hinit, hd0, hd0m, -, -, -, hpl, -, -, a1, a2, a3, a4⟩
    exact ⟨(Proofs.Cmdlink.iinv_inductive C (Vof lim) K hC).1 _ hinit, hpl, hd0m, hd0,
      a1, a2, a3, a4⟩
  · intro s a t h hst
    cases a with
    | link a =>
      obtain ⟨_, r', hr', rfl⟩ := hst
      exact ⟨(Proofs.Cmdlink.iinv_inductive C (Vof lim) K hC).2 _ _ _ h.cm hr', h.posLen,
        h.d0max, h.d0pos, h.m1, h.m2, h.m3, h.m4⟩
    | cycle =>
      obtain ⟨dI, res, hdI, hres, rfl⟩ := hst
      obtain ⟨hstep, hpl, _⟩ := cycle_partial s.r.q s.r.g s.r.sp s.r.vel lim dI (alloc.vec.Vec.deref s.pos) hs h.cm.qok h.cm.gok hl
        (by simpa [alloc.vec.Vec.deref] using h.posLen) hh res hres
      exact ⟨
        (Proofs.Cmdlink.iinv_inductive C (Vof lim) K hC).2 _ _ _ h.cm (cycle_link_step (C := C) (K := K) s.r res.2 hstep),
        hpl, h.d0max, h.d0pos, h.m1, h.m2, h.m3, h.m4⟩

theorem impl_rinv {C K : ℕ} {lim : rover.supervisor.Limits} {hs : Slice I64} (hC : 1 ≤ C) (hl : LimOk lim)
    (hh : hs.val.length = 2) {s : IRState} (hr : (implRover C K lim hs).Reachable s) : IRInv C lim s :=
  (implRover C K lim hs).reachable_of_inductive (irinv_inductive C K lim hs hC hl hh) s hr

theorem _root_.Spec.Rover.R17_proof : Spec.Rover.R17 := by
  intro C K lim hs hl hh hH hC hCm
  have hV : (Vof lim : ℤ) ≤ I64.max := by
    have : lim.v_max.val ≤ I64.max := by scalar_tac
    have hm : I64.max = 2 ^ 63 - 1 := by scalar_tac
    simp only [Vof]; omega
  have h25 := Spec.Cmdlink.R25_proof C (Vof lim) K hC hCm hV
  constructor
  · rintro s ⟨hinit, hd0, -, hdist, hseen, hsp, -, hpos, hprev, -⟩
    refine ⟨h25.1 _ hinit, hd0, hdist, hseen, hsp, hpos, ?_⟩
    simp only [absIR]; rw [hprev, hpos]
  · intro s a t hr hst
    have h := impl_rinv hC hl hh hr
    cases a with
    | link a =>
      obtain ⟨ha, r', hr', rfl⟩ := hst
      rcases impl_link_same h.cm hr' with he | hstep
      · left; simp only [absIR, he]
      · right; exact ⟨.link a, ha, absSys r', hstep, rfl⟩
    | cycle =>
      obtain ⟨dI, res, hdI, hres, rfl⟩ := hst
      obtain ⟨hstep, _, hmodel⟩ := cycle_partial s.r.q s.r.g s.r.sp s.r.vel lim dI (alloc.vec.Vec.deref s.pos) hs h.cm.qok h.cm.gok hl
        (by simpa [alloc.vec.Vec.deref] using h.posLen) hh res hres
      obtain ⟨_, _, _, habs⟩ := Proofs.Cmdlink.of_spec_eq_ok
        (Proofs.Cmdlink.step_spec _ _ _ _ h.cm.qok h.cm.gok) hstep
      right
      refine ⟨.cycle, absSys { s.r with q := res.2.1, g := res.2.2.1, sp := res.2.2.2.1, vel := res.2.2.2.2,
                                        applied := s.r.applied ++ (acceptedNext (absSys s.r)).toList }, ?_, ?_⟩
      · simp only [absIR, SysStep]
        have hc : toCtl (absSys s.r) = absCtl s.r.q s.r.g s.r.sp s.r.vel := rfl
        rw [hc, ← habs]; rfl
      · simp only [cycleModel, Prod.mk.injEq] at hmodel
        obtain ⟨hctl, hspd, hpos⟩ := hmodel
        simp only [alloc.vec.Vec.deref, Slice.from_val] at hpos
        simp only [absIR, absSys]
        rw [hspd, hpos, hdI]
        have hg : (absGate res.2.2.1) = (ctlStep (absCtl s.r.q s.r.g s.r.sp s.r.vel)).gate := by rw [← hctl]; rfl
        have hvv : res.2.2.2.2.val = (ctlStep (absCtl s.r.q s.r.g s.r.sp s.r.vel)).vel := by rw [← hctl]; rfl
        rw [hg, hvv]

theorem _root_.Spec.Rover.R18_proof : Spec.Rover.R18 := by
  intro C K lim hs hl hh hH hC hCm s hr
  have h := impl_rinv hC hl hh hr
  refine ⟨fun rm => ?_, ?_⟩
  · obtain ⟨v, hv, _⟩ := Proofs.Cmdlink.eq_ok_of_spec (Proofs.Cmdlink.push_spec s.r.q rm h.cm.qok)
    exact ⟨v, hv⟩
  -- the abstract state is reachable in the model, so the model invariants hold for it …
  have href := Spec.Rover.R17_proof C K lim hs hl hh hH hC hCm
  have hR := href.reachable s hr
  have hi := rover_inv hl.2 hH hR
  have hmax : I64.max = 2 ^ 63 - 1 := by scalar_tac
  have hmin : I64.min = -2 ^ 63 := by scalar_tac
  have hd1 : 0 < s.dist := hi.distPos
  have hd2 : s.dist ≤ s.d0 := hi.distLe
  have hd3 := h.d0max
  -- … and so for the model's next state after a control cycle (bounded travel)
  let c := ctlStep (toCtl (absIR s).link)
  let l' : Sys := ⟨c.queue, c.gate, c.pending, c.vel, (absIR s).link.sent,
                    (absIR s).link.applied ++ (acceptedNext (absIR s).link).toList⟩
  let v := limitModel (absLim lim) l'.gate.stopped (desiredModel l'.vel) (absIR s).dist
  have hnext : (roverSystem C K (absLim lim) (vec2 hs.val)).Reachable
      ⟨l', (absIR s).dist - v, (absIR s).dist, v, advanceModel (absIR s).pos (vec2 hs.val) v,
       (absIR s).pos, (absIR s).d0, (absIR s).pos0⟩ :=
    LTS.Reachable.step hR (a := .cycle) ⟨l', rfl, rfl⟩
  have hi' := rover_inv hl.2 hH hnext
  have t1 := hi'.travel1; have t2 := hi'.travel2; have dp := hi'.distPos
  dsimp only at t1 t2 dp
  have hpos0 : (absIR s).pos0 = s.pos0 := rfl
  have hd0 : (absIR s).d0 = s.d0 := rfl
  have hdist : (absIR s).dist = s.dist := rfl
  rw [hpos0, hd0, hdist] at t1 t2
  rw [hdist] at dp
  generalize hP : advanceModel (absIR s).pos (vec2 hs.val) v = P at t1 t2
  rw [abs_le] at t1 t2
  -- the sensor reading fits in i64
  have hb : -2 ^ (IScalarTy.I64.numBits - 1) ≤ s.dist ∧ s.dist < 2 ^ (IScalarTy.I64.numBits - 1) := by
    simp [IScalarTy.numBits]; omega
  refine ⟨IScalar.ofIntCore s.dist hb, ?_⟩
  have hdv : (IScalar.ofIntCore s.dist hb : I64).val = s.dist := IScalar.ofInt_val_eq hb
  have heq : (cycleModel (absLim lim) (absCtl s.r.q s.r.g s.r.sp s.r.vel) s.dist
      (vec2 (alloc.vec.Vec.deref s.pos).val) (vec2 hs.val)).2.2 = P := by
    rw [← hP]; simp only [alloc.vec.Vec.deref, Slice.from_val]; rfl
  have m1 := h.m1; have m2 := h.m2; have m3 := h.m3; have m4 := h.m4
  obtain ⟨res, hres, _⟩ := Proofs.Cmdlink.eq_ok_of_spec (cycle_spec s.r.q s.r.g s.r.sp s.r.vel lim
    (IScalar.ofIntCore s.dist hb) (alloc.vec.Vec.deref s.pos) hs h.cm.qok h.cm.gok hl
    (by simpa [alloc.vec.Vec.deref] using h.posLen) hh hH (by
      show I64.min ≤ (cycleModel _ _ _ _ _).2.2.1 ∧ _
      rw [hdv, heq]
      refine ⟨by omega, by omega, by omega, by omega⟩))
  exact ⟨res, hdv, hres⟩

end Impl

/-! ## Liveness (R22) -/

theorem _root_.Spec.Rover.R21_proof : Spec.Rover.R21 := List.mem_singleton_self _

open Spec.Cmdlink in
/-- R22: a pending E-stop survives every operator/attacker/E-stop action, and the next control
cycle (weakly fair, R21) handles it before anything else: stopped, speed 0. -/
theorem _root_.Spec.Rover.R22_proof : Spec.Rover.R22 := by
  intro C K c h _ _
  apply LTS.wf1 (p := fun a => decide (a = RAct.cycle)) (by simp [roverFairness])
  · -- P is preserved unless Q (a cycle always gives Q)
    intro s a t _ hp _ hst
    cases a with
    | link a =>
      left
      obtain ⟨hne, l', hl, rfl⟩ := hst
      cases a <;> simp_all [SysStep]
    | cycle =>
      right
      obtain ⟨l', hl, rfl⟩ := hst
      simp_all [SysStep, ctlStep, toCtl, limitModel]
  · intro s a t _ hp _ ha hst
    simp at ha; subst ha
    obtain ⟨l', hl, rfl⟩ := hst
    simp_all [SysStep, ctlStep, toCtl, limitModel]
  · intro s _ _ _
    exact ⟨.cycle, _, by simp, _, rfl, rfl⟩

end Proofs.Rover

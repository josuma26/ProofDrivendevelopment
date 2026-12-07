import Spec.Cmdlink
open Aeneas Aeneas.Std Result PDD

/-! Proofs for `Spec.Cmdlink`. -/

namespace Proofs.Cmdlink
open Spec.Cmdlink cmdlink

/-! ## Definitions R4, R9, R10 -/

theorem STOP_eq : cmdlink.STOP = 1#u8 := by unfold cmdlink.STOP; rfl
theorem RESET_eq : cmdlink.RESET = 2#u8 := by unfold cmdlink.RESET; rfl
theorem MOVE_eq : cmdlink.MOVE = 0#u8 := by unfold cmdlink.MOVE; rfl

theorem _root_.Spec.Cmdlink.R4_proof : Spec.Cmdlink.R4 := by
  simp [Spec.Cmdlink.R4, STOP_eq, RESET_eq, MOVE_eq]

theorem _root_.Spec.Cmdlink.R9_proof : Spec.Cmdlink.R9 := fun _ _ => rfl
theorem _root_.Spec.Cmdlink.R10_proof : Spec.Cmdlink.R10 := fun _ => rfl

/-! ## Gate (R14, R15) -/

theorem _root_.Spec.Cmdlink.R15_proof : Spec.Cmdlink.R15 := by
  intro g; simp [cmdlink.emergency_stop, absGate]

theorem accept_spec (g : cmdlink.Gate) (m : cmdlink.Msg) (hg : GateOk g) :
    cmdlink.accept g m ⦃ r => (absGate r.2, r.1.map (·.val)) = gateStep (absGate g) (absMsg m) ⦄ := by
  unfold GateOk at hg
  unfold cmdlink.accept
  simp only [STOP_eq, RESET_eq, MOVE_eq]
  have hval : ∀ (x y : U8), x = y ↔ x.val = y.val := fun x y => UScalar.eq_equiv x y
  split
  · rename_i h
    simp only [WP.spec_ok]
    have : m.sender.val ≠ g.operator.val := by simpa [bne_iff_ne] using h
    simp [gateStep, Accepts, absMsg, absGate, this]
  split
  · rename_i h
    simp only [WP.spec_ok]
    have : ¬ g.last_seq.val < m.seq.val := by scalar_tac
    simp [gateStep, Accepts, absMsg, absGate, this]
  rename_i hs hq
  have hs' : m.sender.val = g.operator.val := by
    simp [bne_iff_ne] at hs; rw [hs]
  have hq' : g.last_seq.val < m.seq.val := by scalar_tac
  split
  · rename_i hk
    simp only [WP.spec_ok]
    have : m.kind.val = 1 := by rw [hk]; rfl
    simp [gateStep, Accepts, absMsg, absGate, this, hs', hq']
  split
  · rename_i hk1 hk
    simp only [WP.spec_ok]
    have : m.kind.val = 2 := by rw [hk]; rfl
    have h1 : m.kind.val ≠ 1 := by intro h; apply hk1; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
    simp [gateStep, Accepts, absMsg, absGate, this, hs', hq']
  rename_i hk1 hk2
  have h1 : m.kind.val ≠ 1 := by intro h; apply hk1; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
  have h2 : m.kind.val ≠ 2 := by intro h; apply hk2; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
  split
  · rename_i hk
    simp only [WP.spec_ok]
    have : m.kind.val ≠ 0 := by simpa [bne_iff_ne] using hk
    simp [gateStep, Accepts, absMsg, absGate, this, h1, h2]
  rename_i hk0
  have h0 : m.kind.val = 0 := by simpa [bne_iff_ne] using hk0
  split
  · rename_i hst
    simp only [WP.spec_ok]
    simp [gateStep, Accepts, absMsg, absGate, h0, h2, hst]
  rename_i hst
  split
  · rename_i hv
    simp only [WP.spec_ok]
    have : ¬ m.value.val ≤ g.max_speed.val := by scalar_tac
    simp [gateStep, Accepts, absMsg, absGate, h0, h1, h2, hst, this]
  rename_i hv
  step as ⟨ nm, hnm ⟩
  split
  · rename_i hlo
    simp only [WP.spec_ok]
    have : ¬ -g.max_speed.val ≤ m.value.val := by scalar_tac
    simp [gateStep, Accepts, absMsg, absGate, h0, h1, h2, hst, this]
  · rename_i hlo
    simp only [WP.spec_ok]
    have a1 : -g.max_speed.val ≤ m.value.val := by scalar_tac
    have a2 : m.value.val ≤ g.max_speed.val := by scalar_tac
    simp [gateStep, Accepts, absMsg, absGate, h0, h1, h2, hst, a1, a2, hs', hq']

theorem _root_.Spec.Cmdlink.R14_proof : Spec.Cmdlink.R14 := fun g m hg => accept_spec g m hg

/-! ## Ring buffer (R11, R12, R13) -/

/-- The `k`-th oldest slot of the ring buffer. -/
def slot (q : cmdlink.Queue) (k : ℕ) : cmdlink.Msg :=
  q.buf.val.getD ((q.head.val + k) % capOf q) zeroMsg

@[simp] theorem contents_length (q : cmdlink.Queue) : (contents q).length = q.len.val := by
  simp [contents]

theorem contents_getElem (q : cmdlink.Queue) (k : ℕ) (hk : k < (contents q).length) :
    (contents q)[k] = absMsg (slot q k) := by
  simp [contents, slot]

/-- Distinct positions `k < l < cap` of the ring map to distinct buffer slots. -/
theorem ring_ne {cap h k l : ℕ} (hkl : k < l) (hl : l < cap) :
    (h + k) % cap ≠ (h + l) % cap := by
  intro he
  have hd : cap ∣ (h + l) - (h + k) := (Nat.modEq_iff_dvd' (by omega)).mp he
  have : (h + l) - (h + k) = l - k := by omega
  rw [this] at hd
  have := Nat.le_of_dvd (by omega) hd
  omega

/-- The free slot is `(head + len) mod cap`, computed without overflowing `head + len`. -/
theorem free_slot_spec (q : cmdlink.Queue) (i : Usize) (hi : i.val = capOf q - q.len.val)
    (hcap : 0 < capOf q) (hhead : q.head.val < capOf q) (hroom : q.len.val < capOf q) :
    (if q.head ≥ i then q.head - i else q.head + q.len) ⦃ idx =>
      idx.val = (q.head.val + q.len.val) % capOf q ⦄ := by
  have hmax : capOf q ≤ Usize.max := by unfold capOf; scalar_tac
  split
  · rename_i hge
    step as ⟨ idx, hidx ⟩
    have h1 : capOf q ≤ q.head.val + q.len.val := by scalar_tac
    rw [hidx, Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
    scalar_tac
  · step as ⟨ idx, hidx ⟩
    rw [hidx, Nat.mod_eq_of_lt (by scalar_tac)]

theorem push_spec (q : cmdlink.Queue) (m : cmdlink.Msg) (hq : QueueOk q) :
    cmdlink.push q m ⦃ r =>
      QueueOk r.2 ∧ capOf r.2 = capOf q ∧
      (if (contents q).length < capOf q
       then r.1 = true ∧ contents r.2 = contents q ++ [absMsg m]
       else r.1 = false ∧ contents r.2 = contents q) ⦄ := by
  obtain ⟨hcap, hhead, hlen⟩ := hq
  have hc : (alloc.vec.Vec.len q.buf).val = capOf q := by simp [capOf]
  unfold cmdlink.push
  dsimp only
  split
  · rename_i hfull
    simp only [WP.spec_ok]
    have : ¬ q.len.val < capOf q := by rw [← hc]; scalar_tac
    simp [this, hcap, hhead, hlen, QueueOk]
  rename_i hroom
  have hroom' : q.len.val < capOf q := by rw [← hc]; scalar_tac
  step as ⟨ i, hi ⟩
  apply WP.spec_bind (free_slot_spec q i (by rw [hi, hc]) hcap hhead hroom')
  intro idx hidx
  have hb : idx.val < q.buf.length := by
    rw [hidx]; exact Nat.mod_lt _ hcap
  step as ⟨ old, back, hold, hback ⟩
  subst hback
  step as ⟨ l1, hl1 ⟩
  have hcap' : capOf { q with buf := q.buf.set idx m, len := l1 } = capOf q := by
    simp [capOf]
  simp only [contents_length, hroom', ↓reduceIte]
  refine ⟨⟨by rw [hcap']; exact hcap, by rw [hcap']; exact hhead, by rw [hcap']; scalar_tac⟩,
    hcap', ?_⟩
  apply List.ext_getElem (by simp; scalar_tac)
  intro k h1 h2
  rw [contents_getElem _ _ h1]
  simp only [contents_length] at h1
  rcases Nat.lt_or_ge k q.len.val with hk | hk
  · rw [List.getElem_append_left (by simpa using hk), contents_getElem _ _ (by simpa using hk)]
    congr 1
    simp only [slot, hcap']
    simp only [alloc.vec.Vec.set_val_eq, List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_ne]
    have := ring_ne (h := q.head.val) hk hroom'
    rw [← hidx] at this; exact fun h => this (by simpa using h.symm)
  · have hk' : k = q.len.val := by scalar_tac
    subst hk'
    rw [List.getElem_append_right (by simp)]
    simp only [contents_length, Nat.sub_self, List.getElem_cons_zero]
    congr 1
    simp only [slot, hcap', ← hidx]
    simp [alloc.vec.Vec.set_val_eq, List.getD_eq_getElem?_getD, hb]

theorem _root_.Spec.Cmdlink.R12_proof : Spec.Cmdlink.R12 := fun q m hq => push_spec q m hq

theorem pop_spec (q : cmdlink.Queue) (hq : QueueOk q) :
    cmdlink.pop q ⦃ r =>
      QueueOk r.2 ∧ capOf r.2 = capOf q ∧
      r.1.map absMsg = (contents q).head? ∧ contents r.2 = (contents q).tail ⦄ := by
  obtain ⟨hcap, hhead, hlen⟩ := hq
  have hc : (alloc.vec.Vec.len q.buf).val = capOf q := by simp [capOf]
  have hmax : capOf q ≤ Usize.max := by unfold capOf; scalar_tac
  unfold cmdlink.pop
  split
  · rename_i h0
    simp only [WP.spec_ok]
    have : q.len.val = 0 := by scalar_tac
    have hnil : contents q = [] := by simp [contents, this]
    simp [hnil, QueueOk, hcap, hhead, hlen]
  rename_i h0
  have hpos : 0 < q.len.val := by scalar_tac
  have hb : q.head.val < q.buf.length := hhead
  step as ⟨ x, hx ⟩
  step as ⟨ h1, hh1 ⟩
  apply WP.spec_bind (Pₘ := fun h' : Usize => h'.val = (q.head.val + 1) % capOf q)
  · split
    · rename_i heq
      simp only [WP.spec_ok]
      have : q.head.val + 1 = capOf q := by rw [← hc, ← hh1, heq]
      simp [this]
    · rename_i hne
      simp only [WP.spec_ok]
      have : q.head.val + 1 < capOf q := by
        have : h1.val ≠ capOf q := by rw [← hc]; intro h; exact hne (UScalar.eq_of_val_eq h)
        omega
      rw [hh1, Nat.mod_eq_of_lt this]
  intro h' hh'
  step as ⟨ l1, hl1 ⟩
  have hcap' : capOf { q with head := h', len := l1 } = capOf q := rfl
  refine ⟨⟨hcap, by rw [hcap', hh']; exact Nat.mod_lt _ hcap, by rw [hcap']; scalar_tac⟩, hcap', ?_, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simpa using hpos),
      contents_getElem _ _ (by simpa using hpos)]
    simp only [Option.map_some, slot, Nat.add_zero, Nat.mod_eq_of_lt hhead, hx,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
  · apply List.ext_getElem (by simp; scalar_tac)
    intro k ha hb'
    rw [contents_getElem _ _ ha, List.getElem_tail, contents_getElem _ _ (by simp at hb' ⊢; omega)]
    congr 1
    simp only [slot, hcap', hh']
    rw [Nat.mod_add_mod, show q.head.val + 1 + k = q.head.val + (k + 1) by omega]

theorem _root_.Spec.Cmdlink.R13_proof : Spec.Cmdlink.R13 := fun q hq => pop_spec q hq

theorem queue_new_spec (cap : Usize) (hcap : 0 < cap.val) :
    cmdlink.queue_new cap ⦃ q => QueueOk q ∧ capOf q = cap.val ∧ contents q = [] ⦄ := by
  unfold cmdlink.queue_new
  have hloop : ∀ (buf : alloc.vec.Vec cmdlink.Msg) (i : Usize), buf.val.length = i.val → i.val ≤ cap.val →
      cmdlink.queue_new_loop cap buf i ⦃ b => b.val.length = cap.val ⦄ := by
    intro buf i hl hi
    unfold cmdlink.queue_new_loop
    apply loop.spec_decr_nat
      (measure := fun (p : alloc.vec.Vec cmdlink.Msg × Usize) => cap.val - p.2.val)
      (inv := fun (p : alloc.vec.Vec cmdlink.Msg × Usize) => p.1.val.length = p.2.val ∧ p.2.val ≤ cap.val)
    · rintro ⟨b, j⟩ ⟨hl, hj⟩
      simp only at hl hj
      simp only [cmdlink.queue_new_loop.body]
      split
      · step as ⟨ b1, hb1 ⟩
        step as ⟨ j1, hj1 ⟩
        refine ⟨by simp [hb1, hl, hj1], by scalar_tac, by scalar_tac⟩
      · simp only [WP.spec_ok]; scalar_tac
    · exact ⟨hl, hi⟩
  apply WP.spec_bind (hloop _ _ (by simp) (by simp))
  intro b hb
  simp only [WP.spec_ok]
  refine ⟨⟨by simp [capOf, hb, hcap], by simp [capOf, hb, hcap], by simp⟩, by simp [capOf, hb], by simp [contents]⟩

theorem _root_.Spec.Cmdlink.R11_proof : Spec.Cmdlink.R11 := fun cap h => queue_new_spec cap h

/-! ## Controller step (R16) -/

theorem gateStep_maxSpeed (g : G) (m : M) : (gateStep g m).1.maxSpeed = g.maxSpeed := by
  unfold gateStep; split_ifs <;> rfl

theorem gateStep_operator (g : G) (m : M) : (gateStep g m).1.operator = g.operator := by
  unfold gateStep; split_ifs <;> rfl

theorem step_spec (q : cmdlink.Queue) (g : cmdlink.Gate) (sp : Bool) (vel : I64)
    (hq : QueueOk q) (hg : GateOk g) :
    cmdlink.step q g sp vel ⦃ r =>
      QueueOk r.1 ∧ capOf r.1 = capOf q ∧ GateOk r.2.1 ∧
      absCtl r.1 r.2.1 r.2.2.1 r.2.2.2 = ctlStep (absCtl q g sp vel) ⦄ := by
  unfold cmdlink.step
  split
  · rename_i hsp
    have he : (do let g1 ← cmdlink.emergency_stop g; ok (q, g1, false, 0#i64)) =
        ok (q, { g with stopped := true }, false, 0#i64) := by simp [cmdlink.emergency_stop]
    rw [he, WP.spec_ok]
    refine ⟨hq, rfl, hg, ?_⟩
    simp [absCtl, ctlStep, hsp, absGate]
  rename_i hsp
  have hsp' : sp = false := by simpa using hsp
  step with pop_spec q hq as ⟨ o, q1, hq1, hcap1, hhead, htail ⟩
  cases o with
  | none =>
    simp only [WP.spec_ok]
    have hnil : contents q = [] := by
      cases h : contents q with
      | nil => rfl
      | cons _ _ => simp [h] at hhead
    refine ⟨hq1, hcap1, hg, ?_⟩
    simp [absCtl, ctlStep, hsp', hnil, htail]
  | some m =>
    obtain ⟨rest, hcons⟩ : ∃ rest, contents q = absMsg m :: rest := by
      cases h : contents q with
      | nil => simp [h] at hhead
      | cons x rest => simp [h] at hhead; exact ⟨rest, by rw [hhead]⟩
    step with accept_spec g m hg as ⟨ o1, g1, hacc ⟩
    have hg1 : GateOk g1 := by
      have := congrArg (fun p => p.1.maxSpeed) hacc
      simp only [gateStep_maxSpeed, absGate] at this
      unfold GateOk at hg ⊢; rw [this]; exact hg
    have hfst : absGate g1 = (gateStep (absGate g) (absMsg m)).1 := by rw [← hacc]
    have hsnd : o1.map (·.val) = (gateStep (absGate g) (absMsg m)).2 := by rw [← hacc]
    cases o1 with
    | none =>
      simp only [WP.spec_ok]
      refine ⟨hq1, hcap1, hg1, ?_⟩
      simp only [absCtl, ctlStep, hsp', hcons, Bool.false_eq_true, ↓reduceIte, htail, List.tail_cons]
      rw [← hfst, ← hsnd]; rfl
    | some v =>
      simp only [WP.spec_ok]
      refine ⟨hq1, hcap1, hg1, ?_⟩
      simp only [absCtl, ctlStep, hsp', hcons, Bool.false_eq_true, ↓reduceIte, htail, List.tail_cons]
      rw [← hfst, ← hsnd]; rfl

theorem _root_.Spec.Cmdlink.R16_proof : Spec.Cmdlink.R16 :=
  fun q g sp vel hq hg => step_spec q g sp vel hq hg

/-! ## System-level security invariants (R17–R23) -/

/-- The inductive invariant behind every security requirement. -/
structure Inv (C V : ℕ) (s : Sys) : Prop where
  bounded : s.queue.length ≤ C
  op : s.gate.operator = OP
  speed : s.gate.maxSpeed = V
  queued : ∀ m ∈ s.queue, m.sender = OP → m ∈ s.sent
  appliedSent : ∀ m ∈ s.applied, m ∈ s.sent
  increasing : s.applied.Pairwise fun a b => a.seq < b.seq
  belowLast : ∀ m ∈ s.applied, m.seq ≤ s.gate.lastSeq
  velRange : -(V : ℤ) ≤ s.vel ∧ s.vel ≤ V
  latch : s.gate.stopped = true → s.vel = 0
  origin : s.vel ≠ 0 → ∃ m ∈ s.applied, m.kind = 0 ∧ m.value = s.vel

theorem inv_control (C V : ℕ) (s : Sys) (h : Inv C V s) :
    let c := ctlStep (toCtl s)
    Inv C V { s with queue := c.queue, gate := c.gate, pending := c.pending, vel := c.vel,
                     applied := s.applied ++ (acceptedNext s).toList } := by
  intro c
  by_cases hp : s.pending = true
  · have hc : c = ⟨s.queue, { s.gate with stopped := true }, false, 0⟩ := by
      simp [c, ctlStep, hp, toCtl]
    have ha : acceptedNext s = none := by simp [acceptedNext, hp]
    rw [hc, ha]
    exact ⟨h.bounded, h.op, h.speed, h.queued, by simpa using h.appliedSent, by simpa using h.increasing,
      by simpa using h.belowLast, by simp, by simp, by simp⟩
  have hp' : s.pending = false := by simpa using hp
  cases hq : s.queue with
  | nil =>
    have hc : c = toCtl s := by simp [c, ctlStep, hp', toCtl, hq]
    have ha : acceptedNext s = none := by simp [acceptedNext, hp', hq]
    rw [hc, ha]; simp only [toCtl, Option.toList_none, List.append_nil]
    exact h
  | cons m rest =>
    have hc : c = ⟨rest, (gateStep s.gate m).1, s.pending, (gateStep s.gate m).2.getD s.vel⟩ := by
      simp [c, ctlStep, hp', toCtl, hq]
    rw [hc]
    have hb : rest.length ≤ C := by have := h.bounded; rw [hq] at this; simp at this; omega
    have hqd : ∀ x ∈ rest, x.sender = OP → x ∈ s.sent := fun x hx => h.queued x (by rw [hq]; simp [hx])
    by_cases hacc : Accepts s.gate m
    · have ha : acceptedNext s = some m := by simp [acceptedNext, hp', hq, hacc]
      rw [ha]
      obtain ⟨hsnd, hseq, hkind⟩ := hacc
      have hmsent : m ∈ s.sent := h.queued m (by rw [hq]; simp) (by rw [hsnd, h.op])
      have hlast : ∀ x ∈ s.applied, x.seq < m.seq := fun x hx => lt_of_le_of_lt (h.belowLast x hx) hseq
      have common : ∀ (g' : G), g'.operator = OP → g'.maxSpeed = V → g'.lastSeq = m.seq →
          ∀ v' : ℤ, -(V : ℤ) ≤ v' ∧ v' ≤ V → (g'.stopped = true → v' = 0) →
          (v' ≠ 0 → m.kind = 0 ∧ m.value = v') →
          Inv C V { s with queue := rest, gate := g', vel := v', applied := s.applied ++ [m] } := by
        intro g' hop hsp hls v' hv hlat hor
        refine ⟨hb, hop, hsp, hqd, ?_, ?_, ?_, hv, hlat, ?_⟩
        · intro x hx; simp at hx; rcases hx with hx | rfl
          · exact h.appliedSent x hx
          · exact hmsent
        · rw [List.pairwise_append]; exact ⟨h.increasing, by simp, fun a hmem b hb' => by simp at hb'; subst hb'; exact hlast a hmem⟩
        · intro x hx; simp at hx; rw [hls]; rcases hx with hx | rfl
          · exact le_of_lt (hlast x hx)
          · exact le_rfl
        · intro hne; exact ⟨m, by simp, hor hne⟩
      have hA : Accepts s.gate m := ⟨hsnd, hseq, hkind⟩
      by_cases k1 : m.kind = 1
      · simp only [gateStep, hA, ↓reduceIte, k1, Option.getD_some]
        exact common { s.gate with lastSeq := m.seq, stopped := true } h.op h.speed rfl 0 (by simp)
          (fun _ => rfl) (fun h0 => absurd rfl h0)
      by_cases k2 : m.kind = 2
      · simp only [gateStep, hA, ↓reduceIte, k1, k2, Option.getD_some]
        exact common { s.gate with lastSeq := m.seq, stopped := false } h.op h.speed rfl 0 (by simp)
          (fun _ => rfl) (fun h0 => absurd rfl h0)
      · have hk0 : m.kind = 0 ∧ s.gate.stopped = false ∧ -s.gate.maxSpeed ≤ m.value ∧ m.value ≤ s.gate.maxSpeed := by
          rcases hkind with h1 | h2 | h0
          · exact absurd h1 k1
          · exact absurd h2 k2
          · exact h0
        obtain ⟨hk, hst, hlo, hhi⟩ := hk0
        rw [h.speed] at hlo hhi
        simp only [gateStep, hA, ↓reduceIte, k1, k2, Option.getD_some]
        exact common { s.gate with lastSeq := m.seq } h.op h.speed rfl m.value ⟨hlo, hhi⟩ (by simp [hst])
          (fun _ => ⟨hk, rfl⟩)
    · have ha : acceptedNext s = none := by simp [acceptedNext, hp', hq, hacc]
      rw [ha]
      simp only [gateStep, hacc, ↓reduceIte, Option.getD_none, Option.toList_none, List.append_nil]
      exact ⟨hb, h.op, h.speed, hqd, h.appliedSent, h.increasing, h.belowLast, h.velRange, h.latch, h.origin⟩

theorem inv_inductive (C V K : ℕ) : (system C V K).Inductive (Inv C V) := by
  constructor
  · intro s h0
    simp only [system, SysInit] at h0; subst h0
    exact ⟨by simp, rfl, rfl, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  · intro s a t h hst
    cases a with
    | send m =>
      obtain ⟨hs, _, _, rfl⟩ := hst
      refine ⟨?_, h.op, h.speed, ?_, ?_, h.increasing, h.belowLast, h.velRange, h.latch, h.origin⟩
      · split
        · simp; omega
        · exact h.bounded
      · intro x hx hxs
        split at hx
        · simp at hx; rcases hx with hx | rfl
          · exact List.mem_append_left _ (h.queued x hx hxs)
          · simp
        · exact List.mem_append_left _ (h.queued x hx hxs)
      · intro x hx; exact List.mem_append_left _ (h.appliedSent x hx)
    | inject m =>
      obtain ⟨hroom, hns, rfl⟩ := hst
      refine ⟨by simp; omega, h.op, h.speed, ?_, h.appliedSent, h.increasing, h.belowLast, h.velRange, h.latch, h.origin⟩
      intro x hx hxs; simp at hx; rcases hx with hx | rfl
      · exact h.queued x hx hxs
      · exact absurd hxs hns
    | replay m =>
      obtain ⟨hroom, hm, rfl⟩ := hst
      refine ⟨by simp; omega, h.op, h.speed, ?_, h.appliedSent, h.increasing, h.belowLast, h.velRange, h.latch, h.origin⟩
      intro x hx hxs; simp at hx; rcases hx with hx | rfl
      · exact h.queued x hx hxs
      · exact hm
    | estop =>
      subst hst
      exact ⟨h.bounded, h.op, h.speed, h.queued, h.appliedSent, h.increasing, h.belowLast, h.velRange, h.latch, h.origin⟩
    | control =>
      simp only [system, SysStep] at hst
      subst hst
      exact inv_control C V s h

theorem sys_inv {C V K : ℕ} {s : Sys} (hs : (system C V K).Reachable s) : Inv C V s :=
  (system C V K).reachable_of_inductive (inv_inductive C V K) s hs

theorem _root_.Spec.Cmdlink.R17_proof : Spec.Cmdlink.R17 := fun _ _ _ s hs => (sys_inv hs).bounded
theorem _root_.Spec.Cmdlink.R18_proof : Spec.Cmdlink.R18 := by
  intro C V K s hs hne
  obtain ⟨m, hm, hk⟩ := (sys_inv hs).origin hne
  exact ⟨m, (sys_inv hs).appliedSent m hm, hk⟩
theorem _root_.Spec.Cmdlink.R19_proof : Spec.Cmdlink.R19 := fun _ _ _ s hs => (sys_inv hs).appliedSent
theorem _root_.Spec.Cmdlink.R20_proof : Spec.Cmdlink.R20 := by
  intro C V K s hs
  exact (sys_inv hs).increasing.imp fun h he => by subst he; exact lt_irrefl _ h
theorem _root_.Spec.Cmdlink.R21_proof : Spec.Cmdlink.R21 := fun _ _ _ s hs => (sys_inv hs).velRange
theorem _root_.Spec.Cmdlink.R22_proof : Spec.Cmdlink.R22 := fun _ _ _ s hs => (sys_inv hs).latch
theorem _root_.Spec.Cmdlink.R23_proof : Spec.Cmdlink.R23 := by
  refine ⟨fun C V K s _ => ⟨_, rfl⟩, fun c hc => ?_⟩
  simp [ctlStep, hc]

/-! ## The exploration sample is a subsystem (C1) -/

theorem opChoices_mem {V seq : ℕ} {m : M} (h : m ∈ opChoices V seq) : m.sender = OP ∧ m.seq = seq := by
  simp only [opChoices, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with ⟨i, _, rfl⟩ | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem attacker_not_op {V K : ℕ} {m : M} (h : m ∈ attackerChoices V K) : m.sender ≠ OP := by
  simp only [attackerChoices, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp [OP]

theorem _root_.Spec.Cmdlink.C1_proof : Spec.Cmdlink.C1 := by
  intro C V K
  constructor
  · intro s h; simpa [ExecLTS.toLTS, sample, system, SysInit] using h
  · intro s a t h
    simp only [ExecLTS.toLTS, sample, sampleNext, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at h
    simp only [system]
    rcases h with ((hA | hB) | hC) | hE | hD
    · split at hA
      · rename_i hK
        obtain ⟨m, hm, he⟩ := List.mem_map.mp hA
        cases he
        obtain ⟨hs, hq⟩ := opChoices_mem hm
        refine ⟨hs, hq, by simpa [hq] using hK, ?_⟩
        simp
      · simp at hA
    · split at hB
      · rename_i hroom
        obtain ⟨m, hm, he⟩ := List.mem_map.mp hB
        cases he
        exact ⟨by simpa using hroom, attacker_not_op hm, rfl⟩
      · simp at hB
    · split at hC
      · rename_i hroom
        obtain ⟨m, hm, he⟩ := List.mem_map.mp hC
        cases he
        exact ⟨by simpa using hroom, List.mem_dedup.mp hm, rfl⟩
      · simp at hC
    · cases hE; rfl
    · cases hD; rfl

/-! ## The Rust implementation refines the system (R25), is secure (R26), never crashes (R27) -/

theorem eq_ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  match hm : m.match with
  | .ok x => rw [Result.match.isOk.mp hm] at h ⊢; exact ⟨x, rfl, by simpa using h⟩
  | .vis e k => rw [Result.match.isVis.mp hm] at h; simp at h
  | .div => rw [Result.match.isDiv.mp hm] at h; simp at h

theorem of_spec_eq_ok {α : Type} {m : Result α} {P : α → Prop} {v : α} (h : m ⦃ P ⦄)
    (hm : m = ok v) : P v := by
  subst hm; simpa using h

theorem ctlStep_gate (c : Ctl) :
    (ctlStep c).gate.operator = c.gate.operator ∧ (ctlStep c).gate.maxSpeed = c.gate.maxSpeed := by
  unfold ctlStep
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · exact ⟨gateStep_operator _ _, gateStep_maxSpeed _ _⟩

/-! ### The robot actor's code, read step by step (`link.init`, `link.step`) -/

theorem link_receive {r r' : cmdlink.link.Robot} {rm : cmdlink.Msg}
    (h : cmdlink.link.step r (.Receive rm) = ok r') :
    ∃ b q', cmdlink.push r.q rm = ok (b, q') ∧ r' = { r with q := q' } := by
  simp only [cmdlink.link.step] at h
  cases hp : cmdlink.push r.q rm using Result.cases with
  | ret x =>
      obtain ⟨b, q'⟩ := x; rw [hp] at h
      simp [Result.ok.injEq] at h
      exact ⟨b, q', rfl, h.symm⟩
  | vis i k => rw [hp] at h; simp [vis_not_ok] at h
  | div => rw [hp] at h; simp at h

theorem link_estop {r r' : cmdlink.link.Robot} (h : cmdlink.link.step r .Estop = ok r') :
    r' = { r with sp := true } := by
  simp only [cmdlink.link.step, Result.ok.injEq] at h; exact h.symm

theorem link_control_iff {r r' : cmdlink.link.Robot} :
    cmdlink.link.step r .Control = ok r' ↔
      ∃ res, cmdlink.step r.q r.g r.sp r.vel = ok res ∧
        r' = ⟨res.1, res.2.1, res.2.2.1, res.2.2.2⟩ := by
  simp only [cmdlink.link.step, cmdlink.controller_step]
  cases cmdlink.step r.q r.g r.sp r.vel using Result.cases with
  | ret x =>
      obtain ⟨q, g, b, i⟩ := x
      simp [Result.ok.injEq, eq_comm]
  | vis i k => simp [vis_not_ok]
  | div => simp

theorem link_init {cu : Usize} {vI : I64} {r : cmdlink.link.Robot}
    (h : cmdlink.link.init cu vI = ok r) :
    cmdlink.queue_new cu = ok r.q ∧ r.g = ⟨1#u32, vI, 0#u64, false⟩ ∧ r.sp = false ∧ r.vel = 0#i64 := by
  unfold cmdlink.link.init at h
  cases hq : cmdlink.queue_new cu using Result.cases with
  | ret q => rw [hq] at h; simp [Result.ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  | vis i k => rw [hq] at h; simp [vis_not_ok] at h
  | div => rw [hq] at h; simp at h

theorem rsys_eq {t : RSys} {r' : cmdlink.link.Robot} {s' a' : List M} (h : t.toRobot = r') (hs : t.sent = s') (ha : t.applied = a') :
    t = { toRobot := r', sent := s', applied := a' } := by
  obtain ⟨_, _, _⟩ := t; subst h hs ha; rfl

/-- `implSystem`'s steps in the shape the proofs use: a message received is `push`ed, the E-stop
sets the flag, a controller step is `cmdlink.step`. -/
theorem impl_send {C V K : ℕ} {r t : RSys} {m : M} (h : (implSystem C V K).step r (.send m) t) :
    m.sender = OP ∧ m.seq = r.sent.length + 1 ∧ m.seq ≤ K ∧ ∃ rm b q', absMsg rm = m ∧
      cmdlink.push r.q rm = ok (b, q') ∧ t = { r with q := q', sent := r.sent ++ [m] } := by
  obtain ⟨h1, h2, h3, rm, hrm, hc, hs, ha⟩ := h
  obtain ⟨b, q', hp, hr⟩ := link_receive hc
  exact ⟨h1, h2, h3, rm, b, q', hrm, hp, rsys_eq hr hs ha⟩

theorem impl_inject {C V K : ℕ} {r t : RSys} {m : M} (h : (implSystem C V K).step r (.inject m) t) :
    m.sender ≠ OP ∧ ∃ rm b q', absMsg rm = m ∧
      cmdlink.push r.q rm = ok (b, q') ∧ t = { r with q := q' } := by
  obtain ⟨h1, rm, hrm, hc, hs, ha⟩ := h
  obtain ⟨b, q', hp, hr⟩ := link_receive hc
  exact ⟨h1, rm, b, q', hrm, hp, rsys_eq hr hs ha⟩

theorem impl_replay {C V K : ℕ} {r t : RSys} {m : M} (h : (implSystem C V K).step r (.replay m) t) :
    m ∈ r.sent ∧ ∃ rm b q', absMsg rm = m ∧
      cmdlink.push r.q rm = ok (b, q') ∧ t = { r with q := q' } := by
  obtain ⟨h1, rm, hrm, hc, hs, ha⟩ := h
  obtain ⟨b, q', hp, hr⟩ := link_receive hc
  exact ⟨h1, rm, b, q', hrm, hp, rsys_eq hr hs ha⟩

theorem impl_estop {C V K : ℕ} {r t : RSys} (h : (implSystem C V K).step r .estop t) :
    t = { r with sp := true } := by
  obtain ⟨hc, hs, ha⟩ := h
  exact rsys_eq (link_estop hc) hs ha

theorem impl_control {C V K : ℕ} {r t : RSys} (h : (implSystem C V K).step r .control t) :
    ∃ res, cmdlink.step r.q r.g r.sp r.vel = ok res ∧
      t = { r with q := res.1, g := res.2.1, sp := res.2.2.1, vel := res.2.2.2,
                   applied := r.applied ++ (acceptedNext (absSys r)).toList } := by
  obtain ⟨hc, hs, ha⟩ := h
  obtain ⟨res, hst, hr⟩ := link_control_iff.1 hc
  exact ⟨res, hst, rsys_eq hr hs ha⟩

theorem control_of_step {C V K : ℕ} (r : RSys) (res : cmdlink.Queue × cmdlink.Gate × Bool × I64)
    (hstep : cmdlink.step r.q r.g r.sp r.vel = ok res) :
    (implSystem C V K).step r .control
      { r with q := res.1, g := res.2.1, sp := res.2.2.1, vel := res.2.2.2,
               applied := r.applied ++ (acceptedNext (absSys r)).toList } :=
  ⟨link_control_iff.2 ⟨res, hstep, rfl⟩, rfl, rfl⟩

theorem impl_init {C V K : ℕ} {r : RSys} (h : (implSystem C V K).init r) :
    (∃ cu : Usize, cu.val = C ∧ cmdlink.queue_new cu = ok r.q) ∧
    r.g.operator.val = OP ∧ r.g.max_speed.val = V ∧ r.g.last_seq.val = 0 ∧ r.g.stopped = false ∧
    r.sp = false ∧ r.vel.val = 0 ∧ r.sent = [] ∧ r.applied = [] := by
  obtain ⟨⟨cu, vI, hcu, hv, hi⟩, hs, ha⟩ := h
  obtain ⟨hq, hg, hsp, hvel⟩ := link_init ((cmdlink.link.system_init cu vI _).1 hi)
  refine ⟨⟨cu, hcu, hq⟩, ?_, ?_, ?_, ?_, hsp, ?_, hs, ha⟩ <;> simp [hg, hvel, hv, OP]

/-- Implementation invariant: a well-formed queue of capacity `C`; a well-formed gate that keeps
the operator's id and the maximum speed `V`. -/
structure IInv (C V : ℕ) (r : RSys) : Prop where
  qok : QueueOk r.q
  cap : capOf r.q = C
  gok : GateOk r.g
  op : r.g.operator.val = OP
  speed : r.g.max_speed.val = V

theorem push_keeps {q : cmdlink.Queue} {rm : cmdlink.Msg} {b : Bool} {q' : cmdlink.Queue}
    (hq : QueueOk q) (h : cmdlink.push q rm = ok (b, q')) : QueueOk q' ∧ capOf q' = capOf q := by
  have := of_spec_eq_ok (push_spec q rm hq) h
  exact ⟨this.1, this.2.1⟩

theorem iinv_inductive (C V K : ℕ) (hC : 1 ≤ C) : (implSystem C V K).Inductive (IInv C V) := by
  constructor
  · rintro r hi
    obtain ⟨⟨cu, hcu, hnew⟩, hop, hsp, _, _, _, _, _, _⟩ := impl_init hi
    obtain ⟨hq, hcap, _⟩ := of_spec_eq_ok (queue_new_spec cu (by omega)) hnew
    exact ⟨hq, by rw [hcap, hcu], by unfold GateOk; rw [hsp]; omega, hop, hsp⟩
  · intro r a t h hst
    cases a with
    | send m =>
      obtain ⟨_, _, _, rm, b, q', _, hpush, rfl⟩ := impl_send hst
      obtain ⟨hq', hc'⟩ := push_keeps h.qok hpush
      exact ⟨hq', hc' ▸ h.cap, h.gok, h.op, h.speed⟩
    | inject m =>
      obtain ⟨_, rm, b, q', _, hpush, rfl⟩ := impl_inject hst
      obtain ⟨hq', hc'⟩ := push_keeps h.qok hpush
      exact ⟨hq', hc' ▸ h.cap, h.gok, h.op, h.speed⟩
    | replay m =>
      obtain ⟨_, rm, b, q', _, hpush, rfl⟩ := impl_replay hst
      obtain ⟨hq', hc'⟩ := push_keeps h.qok hpush
      exact ⟨hq', hc' ▸ h.cap, h.gok, h.op, h.speed⟩
    | estop =>
      rw [impl_estop hst]; exact ⟨h.qok, h.cap, h.gok, h.op, h.speed⟩
    | control =>
      obtain ⟨res, hstep, rfl⟩ := impl_control hst
      obtain ⟨hq', hc', hg', habs⟩ := of_spec_eq_ok (step_spec _ _ _ _ h.qok h.gok) hstep
      have hgate := congrArg Ctl.gate habs
      obtain ⟨ho, hs⟩ := ctlStep_gate (absCtl r.q r.g r.sp r.vel)
      rw [← hgate] at ho hs
      simp only [absCtl, absGate] at ho hs
      exact ⟨hq', hc' ▸ h.cap, hg', ho.trans h.op, hs.trans h.speed⟩

theorem impl_inv {C V K : ℕ} (hC : 1 ≤ C) {r : RSys} (hr : (implSystem C V K).Reachable r) :
    IInv C V r :=
  (implSystem C V K).reachable_of_inductive (iinv_inductive C V K hC) r hr

theorem _root_.Spec.Cmdlink.R25_proof : Spec.Cmdlink.R25 := by
  intro C V K hC _ _
  constructor
  · rintro r hi
    obtain ⟨⟨cu, hcu, hnew⟩, hop, hsp, hls, hst, hsp0, hvel, hsent, happ⟩ := impl_init hi
    obtain ⟨_, _, hcont⟩ := of_spec_eq_ok (queue_new_spec cu (by omega)) hnew
    show SysInit V (absSys r)
    simp only [SysInit, absSys, absGate, hcont, hop, hsp, hls, hst, hsp0, hvel, hsent, happ]
  · intro r a t hr hst
    have h := impl_inv hC hr
    cases a with
    | send m =>
      obtain ⟨hsnd, hseq, hK, rm, b, q', hrm, hpush, rfl⟩ := impl_send hst
      have hp := of_spec_eq_ok (push_spec r.q rm h.qok) hpush
      right; refine ⟨.send m, hsnd, hseq, hK, ?_⟩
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
      obtain ⟨hns, rm, b, q', hrm, hpush, rfl⟩ := impl_inject hst
      have hp := of_spec_eq_ok (push_spec r.q rm h.qok) hpush
      rw [h.cap] at hp
      split at hp
      · rename_i hroom
        right; refine ⟨.inject m, by simpa [absSys] using hroom, hns, ?_⟩
        simp [absSys, hp.2.2.2, hrm]
      · left; simp [absSys, hp.2.2.2]
    | replay m =>
      obtain ⟨hm, rm, b, q', hrm, hpush, rfl⟩ := impl_replay hst
      have hp := of_spec_eq_ok (push_spec r.q rm h.qok) hpush
      rw [h.cap] at hp
      split at hp
      · rename_i hroom
        right; refine ⟨.replay m, by simpa [absSys] using hroom, by simpa [absSys] using hm, ?_⟩
        simp [absSys, hp.2.2.2, hrm]
      · left; simp [absSys, hp.2.2.2]
    | estop =>
      rw [impl_estop hst]; right; exact ⟨.estop, rfl⟩
    | control =>
      obtain ⟨res, hstep, rfl⟩ := impl_control hst
      obtain ⟨_, _, _, habs⟩ := of_spec_eq_ok (step_spec _ _ _ _ h.qok h.gok) hstep
      right; refine ⟨.control, ?_⟩
      simp only [system, SysStep]
      have hc : toCtl (absSys r) = absCtl r.q r.g r.sp r.vel := rfl
      rw [hc, ← habs]
      rfl

theorem _root_.Spec.Cmdlink.R26_proof : Spec.Cmdlink.R26 := by
  intro C V K hC hCm hV
  have href := Spec.Cmdlink.R25_proof C V K hC hCm hV
  have hsys : (system C V K).Invariant fun s =>
      s.queue.length ≤ C ∧ (s.vel ≠ 0 → ∃ m ∈ s.sent, m.kind = 0 ∧ m.value = s.vel) ∧
      (∀ m ∈ s.applied, m ∈ s.sent) ∧ s.applied.Nodup ∧
      (-(V : ℤ) ≤ s.vel ∧ s.vel ≤ V) ∧ (s.gate.stopped = true → s.vel = 0) := by
    intro s hs
    exact ⟨Spec.Cmdlink.R17_proof C V K s hs, Spec.Cmdlink.R18_proof C V K s hs,
      Spec.Cmdlink.R19_proof C V K s hs, Spec.Cmdlink.R20_proof C V K s hs,
      Spec.Cmdlink.R21_proof C V K s hs, Spec.Cmdlink.R22_proof C V K s hs⟩
  exact href.invariant hsys

theorem _root_.Spec.Cmdlink.R27_proof : Spec.Cmdlink.R27 := by
  intro C V K hC _ _ r hr
  have h := impl_inv hC hr
  refine ⟨fun rm => ?_, ?_⟩
  · obtain ⟨v, hv, _⟩ := eq_ok_of_spec (push_spec r.q rm h.qok); exact ⟨v, hv⟩
  · obtain ⟨v, hv, _⟩ := eq_ok_of_spec (step_spec r.q r.g r.sp r.vel h.qok h.gok); exact ⟨v, hv⟩

end Proofs.Cmdlink

import Spec.FindashApp
/-! Proofs for `Spec.FindashApp.C1`–`C4`: carrying and parking edits (src/core/carry.ts). -/
namespace Proofs.FindashAppCarry
open PDD ts.findash_app Spec.FindashApp

/-- The plan's operations, written from `init`, give its simulated overrides and tags. -/
def Good (init : List OverrideRow × List TagRow) (s : CarryPlan) : Prop :=
  s.ops.foldl applyOp init = (s.overrides, s.tags)

theorem restoreOn_good {init} {s : CarryPlan} (h : Good init s) (t : String) (e : Edit) :
    Good init (restoreOn s t e) := by
  unfold restoreOn
  split
  · exact h
  · rename_i hn
    unfold Good at *
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, h]
    simp only [hasOverride, Bool.not_eq_true] at hn
    simp [applyOp, op, hn]

theorem tagOn_good {init} {s : CarryPlan} (h : Good init s) (t tag key source : String) :
    Good init (tagOn s t tag key source) := by
  unfold tagOn
  simp only
  split
  · exact h
  · rename_i hn
    unfold Good at *
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, h]
    simp only [hasTag, Bool.not_eq_true] at hn
    simp [applyOp, op, hn]

theorem moveOverride_good {init} {s : CarryPlan} (h : Good init s) (c : Carry) : Good init (moveOverride s c) := by
  unfold moveOverride
  simp only
  split
  · exact h
  · split
    · exact h
    · rename_i o _ _
      have hm := restoreOn_good h c.«to» o.edit
      unfold Good at *
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, hm]
      simp [applyOp, op]

theorem moveTag_good {init} {s : CarryPlan} (h : Good init s) (c : Carry) (g : TagRow) : Good init (moveTag s c g) := by
  unfold moveTag
  split
  · exact h
  · have ha := tagOn_good h c.«to» g.tag g.key g.source
    unfold Good at *
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, ha]
    simp [applyOp, op]

theorem fold_tagOn_good {init} (t : String) (gs : List ParkedTag) : ∀ s : CarryPlan, Good init s →
    Good init (gs.foldl (fun acc g => tagOn acc t g.tag (tagKey g.tag) g.source) s) := by
  induction gs with
  | nil => intro s h; exact h
  | cons g gs ih => intro s h; exact ih _ (tagOn_good h t g.tag (tagKey g.tag) g.source)

theorem fold_moveTag_good {init} (c : Carry) (gs : List TagRow) : ∀ s : CarryPlan, Good init s →
    Good init (gs.foldl (fun acc g => moveTag acc c g) s) := by
  induction gs with
  | nil => intro s h; exact h
  | cons g gs ih => intro s h; exact ih _ (moveTag_good h c g)

theorem restoreParked_good {init} {s : CarryPlan} (h : Good init s) (c : Carry) (p : Parked) :
    Good init (restoreParked s c p) := by
  unfold restoreParked
  simp only
  have he : Good init (if hasEdit p.edit = true then restoreOn s c.«to» p.edit else s) := by
    split
    · exact restoreOn_good h _ _
    · exact h
  have ht := fold_tagOn_good c.«to» p.tags _ he
  unfold Good at *
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, ht]
  simp [applyOp, op]

theorem carryOne_good {init} {s : CarryPlan} (h : Good init s) (c : Carry) (parked : List Parked) :
    Good init (carryOne s c parked) := by
  unfold carryOne
  simp only
  have hw := fold_moveTag_good c ((moveOverride s c).tags.filter (fun g => g.txnId == c.«from»)) _ (moveOverride_good h c)
  split
  · exact hw
  · split
    · exact hw
    · exact restoreParked_good hw c _

theorem parkOne_good {init} {s : CarryPlan} (h : Good init s) (id : String) (pendingIds : List String) :
    Good init (parkOne s id pendingIds) := by
  unfold parkOne
  simp only
  split
  · exact h
  · split
    · exact h
    · unfold Good at *
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, h]
      simp [applyOp]

theorem _root_.Spec.FindashApp.C4_proof : Spec.FindashApp.C4 := by
  intro overrides tags parked carries parks pendingIds
  simp only
  unfold planCarries
  simp only
  have h0 : Good (overrides, tags) ({ overrides := overrides, tags := tags, ops := [], unparked := [], carried := 0 } : CarryPlan) := rfl
  have h1 : ∀ cs : List Carry, ∀ s, Good (overrides, tags) s → Good (overrides, tags) (cs.foldl (fun acc c => carryOne acc c parked) s) := by
    intro cs; induction cs with
    | nil => intro s h; exact h
    | cons c cs ih => intro s h; exact ih _ (carryOne_good h c parked)
  have h2 : ∀ ps : List String, ∀ s, Good (overrides, tags) s → Good (overrides, tags) (ps.foldl (fun acc id => parkOne acc id pendingIds) s) := by
    intro ps; induction ps with
    | nil => intro s h; exact h
    | cons p ps ih => intro s h; exact ih _ (parkOne_good h p pendingIds)
  exact h2 _ _ (h1 _ _ h0)

/-! ## C1–C3: one carry -/

theorem tagOn_overrides (s : CarryPlan) (t tag key src : String) : (tagOn s t tag key src).overrides = s.overrides := by
  unfold tagOn; split <;> rfl

theorem moveTag_overrides (s : CarryPlan) (c : Carry) (g : TagRow) : (moveTag s c g).overrides = s.overrides := by
  unfold moveTag; split
  · rfl
  · simp only; exact tagOn_overrides _ _ _ _ _

theorem fold_moveTag_overrides (c : Carry) (gs : List TagRow) : ∀ s : CarryPlan,
    (gs.foldl (fun acc g => moveTag acc c g) s).overrides = s.overrides := by
  induction gs with
  | nil => intro s; rfl
  | cons g gs ih => intro s; simp only [List.foldl_cons]; rw [ih, moveTag_overrides]

theorem fold_tagOn_overrides (t : String) (gs : List ParkedTag) : ∀ s : CarryPlan,
    (gs.foldl (fun acc g => tagOn acc t g.tag (tagKey g.tag) g.source) s).overrides = s.overrides := by
  induction gs with
  | nil => intro s; rfl
  | cons g gs ih => intro s; simp only [List.foldl_cons]; rw [ih, tagOn_overrides]

theorem restoreOn_of_has (s : CarryPlan) (t : String) (e : Edit) (h : hasOverride s t = true) : restoreOn s t e = s := by
  unfold restoreOn; simp [h]

theorem restoreParked_overrides (s : CarryPlan) (c : Carry) (p : Parked) (h : hasOverride s c.«to» = true) :
    (restoreParked s c p).overrides = s.overrides := by
  unfold restoreParked; simp only
  rw [fold_tagOn_overrides]
  split
  · rw [restoreOn_of_has _ _ _ h]
  · rfl

theorem hasOverride_congr {s s' : CarryPlan} (h : s'.overrides = s.overrides) (t : String) :
    hasOverride s' t = hasOverride s t := by
  unfold hasOverride; rw [h]

/-- The overrides after the override step: the rest of a carry leaves them alone when  has one. -/
theorem carryOne_overrides (s : CarryPlan) (c : Carry) (parked : List Parked)
    (h : hasOverride (moveOverride s c) c.«to» = true) :
    (carryOne s c parked).overrides = (moveOverride s c).overrides := by
  unfold carryOne; simp only
  have hw := fold_moveTag_overrides c ((moveOverride s c).tags.filter (fun g => g.txnId == c.«from»)) (moveOverride s c)
  split
  · exact hw
  · split
    · exact hw
    · rw [restoreParked_overrides _ _ _ (by rw [hasOverride_congr hw]; exact h), hw]

theorem _root_.Spec.FindashApp.C1_proof : Spec.FindashApp.C1 := by
  intro s c parked h
  have hm : moveOverride s c = s := by
    unfold moveOverride; simp only
    split
    · rfl
    · simp [h]
  rw [carryOne_overrides s c parked (by rw [hm]; exact h), hm]

theorem _root_.Spec.FindashApp.C2_proof : Spec.FindashApp.C2 := by
  intro s c parked o hf hn hne
  have hm : (moveOverride s c).overrides = (s.overrides ++ [({ txnId := c.«to», edit := o.edit } : OverrideRow)]).filter (·.txnId != c.«from») := by
    unfold moveOverride; simp only [hf, hn]
    unfold restoreOn; simp [hn, op]
  have hh : hasOverride (moveOverride s c) c.«to» = true := by
    unfold hasOverride; rw [hm]
    simp [List.any_filter]
    exact Or.inr (Ne.symm hne)
  rw [carryOne_overrides s c parked hh, hm]

/-! ## C3: tags -/

theorem hasTag_iff (s : CarryPlan) (t k : String) : hasTag s t k = true ↔ ∃ g ∈ s.tags, g.txnId = t ∧ g.key = k := by
  unfold hasTag; simp [List.any_eq_true]

theorem tagOn_keeps (s : CarryPlan) (t tag key src : String) {g : TagRow} (hg : g ∈ s.tags) :
    g ∈ (tagOn s t tag key src).tags := by
  unfold tagOn; split
  · exact hg
  · simp [hg]

theorem restoreOn_tags (s : CarryPlan) (t : String) (e : Edit) : (restoreOn s t e).tags = s.tags := by
  unfold restoreOn; split <;> rfl

theorem moveOverride_tags (s : CarryPlan) (c : Carry) : (moveOverride s c).tags = s.tags := by
  unfold moveOverride; simp only
  split
  · rfl
  · split
    · rfl
    · simp only; exact restoreOn_tags _ _ _

theorem moveTag_keeps (s : CarryPlan) (c : Carry) (g' : TagRow) {g : TagRow} (hg : g ∈ s.tags) (hf : g.txnId ≠ c.«from») :
    g ∈ (moveTag s c g').tags := by
  unfold moveTag; split
  · exact hg
  · simp only
    exact List.mem_filter.mpr ⟨tagOn_keeps _ _ _ _ _ hg, by simp [hf]⟩

theorem fold_moveTag_keeps (c : Carry) (gs : List TagRow) : ∀ s : CarryPlan, ∀ g ∈ s.tags, g.txnId ≠ c.«from» →
    g ∈ (gs.foldl (fun acc g => moveTag acc c g) s).tags := by
  induction gs with
  | nil => intro s g hg _; exact hg
  | cons g' gs ih => intro s g hg hf; exact ih _ g (moveTag_keeps s c g' hg hf) hf

theorem fold_tagOn_keeps (t : String) (gs : List ParkedTag) : ∀ s : CarryPlan, ∀ g ∈ s.tags,
    g ∈ (gs.foldl (fun acc g => tagOn acc t g.tag (tagKey g.tag) g.source) s).tags := by
  induction gs with
  | nil => intro s g hg; exact hg
  | cons g' gs ih => intro s g hg; exact ih _ g (tagOn_keeps _ _ _ _ _ hg)

theorem restoreParked_keeps (s : CarryPlan) (c : Carry) (p : Parked) {g : TagRow} (hg : g ∈ s.tags) :
    g ∈ (restoreParked s c p).tags := by
  unfold restoreParked; simp only
  apply fold_tagOn_keeps
  split
  · rw [restoreOn_tags]; exact hg
  · exact hg

/-- Every tag not on the pending charge survives a whole carry. -/
theorem carryOne_keeps (s : CarryPlan) (c : Carry) (parked : List Parked) {g : TagRow} (hg : g ∈ s.tags)
    (hf : g.txnId ≠ c.«from») : g ∈ (carryOne s c parked).tags := by
  unfold carryOne; simp only
  have hw := fold_moveTag_keeps c ((moveOverride s c).tags.filter (fun g => g.txnId == c.«from»)) (moveOverride s c) g
    (by rw [moveOverride_tags]; exact hg) hf
  split
  · exact hw
  · split
    · exact hw
    · exact restoreParked_keeps _ _ _ hw

theorem moveTag_lands (s : CarryPlan) (c : Carry) (g : TagRow) (hne : c.«from» ≠ c.«to») :
    hasTag (moveTag s c g) c.«to» g.key = true := by
  unfold moveTag; split
  · assumption
  · rename_i hn
    simp only
    rw [hasTag_iff]
    refine ⟨{ txnId := c.«to», tag := g.tag, key := g.key, source := g.source }, ?_, rfl, rfl⟩
    apply List.mem_filter.mpr
    refine ⟨?_, by simp [Ne.symm hne]⟩
    unfold tagOn; simp [hn]

theorem fold_moveTag_lands (c : Carry) (hne : c.«from» ≠ c.«to») (gs : List TagRow) : ∀ s : CarryPlan,
    ∀ g ∈ gs, hasTag (gs.foldl (fun acc g => moveTag acc c g) s) c.«to» g.key = true := by
  induction gs with
  | nil => intro s g hg; simp at hg
  | cons g' gs ih =>
    intro s g hg
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hg with rfl | hg
    · obtain ⟨w, hw, h1, h2⟩ := (hasTag_iff _ _ _).mp (moveTag_lands s c g hne)
      exact (hasTag_iff _ _ _).mpr ⟨w, fold_moveTag_keeps c gs _ w hw (by rw [h1]; exact Ne.symm hne), h1, h2⟩
    · exact ih _ g hg

theorem _root_.Spec.FindashApp.C3_proof : Spec.FindashApp.C3 := by
  intro s c parked hne
  refine ⟨fun g hg ht => carryOne_keeps s c parked hg (by rw [ht]; exact Ne.symm hne), ?_⟩
  intro k hk
  obtain ⟨g, hg, h1, h2⟩ := (hasTag_iff _ _ _).mp hk
  have hin : g ∈ (moveOverride s c).tags.filter (fun g => g.txnId == c.«from») := by
    rw [moveOverride_tags]; exact List.mem_filter.mpr ⟨hg, by simp [h1]⟩
  have hl := fold_moveTag_lands c hne _ (moveOverride s c) g hin
  rw [h2] at hl
  obtain ⟨w, hw, w1, w2⟩ := (hasTag_iff _ _ _).mp hl
  rw [hasTag_iff]
  refine ⟨w, ?_, w1, w2⟩
  unfold carryOne; simp only
  split
  · exact hw
  · split
    · exact hw
    · exact restoreParked_keeps _ _ _ hw

end Proofs.FindashAppCarry

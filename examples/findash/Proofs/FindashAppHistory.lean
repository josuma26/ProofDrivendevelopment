import Proofs.FindashApp
import Mathlib.Data.String.Basic
import Mathlib.Data.List.Dedup

/-! Proofs for `Spec.FindashApp.H2`: each net worth history point is the day's closing net worth. -/
namespace Proofs.FindashAppHistory
open PDD ts.findash_app Spec.FindashApp Proofs.FindashApp

/-! ## JsMap facts used by H2 (String keys) -/

theorem get?_set (m : JsMap String Int) (k a : String) (v : Int) :
    (m.set k v).get? a = if k = a then some v else m.get? a := by
  obtain ⟨xs⟩ := m
  unfold JsMap.set JsMap.get?
  by_cases hk : JsMap.has ⟨xs⟩ k = true
  · have hm := (JsMap.has_iff _ _).mp hk
    simp only [hk, ite_true, List.find?_map]
    have hp : ((fun x : String × Int => x.1 == a) ∘ fun e => if (e.1 == k) = true then (e.1, v) else e)
        = fun x => x.1 == a := by
      funext x; simp only [Function.comp_def]; split_ifs <;> rfl
    rw [hp]
    cases hf : xs.find? (fun x => x.1 == a) with
    | none =>
      by_cases h : k = a
      · subst h
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        have := List.find?_eq_none.mp hf e he
        simp at this
      · simp only [h, ite_false, Option.map_none]
    | some y =>
      have hy1 : y.1 = a := by simpa using List.find?_some hf
      by_cases h : k = a
      · simp [hy1, h]
      · have h' : ¬ a = k := fun e => h e.symm
        simp [hy1, h, h']
  · have hk' : JsMap.has ⟨xs⟩ k = false := by simpa using hk
    simp only [hk', Bool.false_eq_true, ite_false, List.find?_append]
    by_cases h : k = a
    · subst h
      have : xs.find? (fun x => x.1 == k) = none := by
        rw [List.find?_eq_none]; intro x hx hxk
        exact hk ((JsMap.has_iff _ _).mpr (List.mem_map.mpr ⟨x, hx, by simpa using hxk⟩))
      simp [this]
    · cases hf : xs.find? (fun x => x.1 == a) <;> simp [hf, h]

theorem get?_delete (m : JsMap String Int) (k a : String) :
    (m.delete k).get? a = if k = a then none else m.get? a := by
  obtain ⟨xs⟩ := m
  unfold JsMap.delete JsMap.get?
  simp only [List.find?_filter]
  by_cases h : k = a
  · subst h
    have : List.find? (fun x => (!(x.1 == k)) && (x.1 == k)) xs = none := by
      rw [List.find?_eq_none]; intro x _; cases (x.1 == k) <;> simp
    simp [this]
  · simp only [h, ite_false]
    congr 2; funext x
    by_cases hx : x.1 = a
    · have : ¬ x.1 = k := fun e => h (e ▸ hx)
      simp [hx, this]
      exact fun e => h (e.symm)
    · simp [hx]

theorem mem_set_entries (m : JsMap String Int) (k : String) (v : Int) (x : String × Int)
    (hx : x ∈ (m.set k v).entries) : x = (k, v) ∨ (x ∈ m.entries ∧ x.1 ≠ k) := by
  obtain ⟨xs⟩ := m
  unfold JsMap.set at hx
  split_ifs at hx with hk
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    by_cases h : e.1 = k
    · left; simp [h]
    · right; simp [h]; exact he
  · simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · right; refine ⟨hx, fun e => hk ?_⟩
      exact (JsMap.has_iff _ _).mpr (List.mem_map.mpr ⟨x, hx, e⟩)
    · left; exact hx

theorem keys_set_sub (m : JsMap String Int) (k : String) (v : Int) :
    ∀ x ∈ (m.set k v).entries.map (·.1), x = k ∨ x ∈ m.entries.map (·.1) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  rcases mem_set_entries m k v y hy with h | ⟨h, _⟩
  · left; simp [h]
  · right; exact List.mem_map.mpr ⟨y, h, rfl⟩

theorem keys_delete_sub (m : JsMap String Int) (k : String) :
    ∀ x ∈ (m.delete k).entries.map (·.1), x ∈ m.entries.map (·.1) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, rfl⟩

theorem get?_none_of_has (m : JsMap String Int) (k : String) (h : m.has k = false) : m.get? k = none := by
  obtain ⟨xs⟩ := m
  unfold JsMap.get?
  have : xs.find? (fun x => x.1 == k) = none := by
    rw [List.find?_eq_none]; intro x hx hxk
    have := (JsMap.has_iff ⟨xs⟩ k).mpr (List.mem_map.mpr ⟨x, hx, by simpa using hxk⟩)
    simp_all
  simp [this]

/-! ## Sums -/

theorem sum_ite_single (D : List String) (hD : D.Nodup) (k : String) (v : Int) :
    (D.map fun a => if k = a then v else 0).sum = if k ∈ D then v else 0 := by
  induction D with
  | nil => simp
  | cons d D ih =>
    have hd := (List.nodup_cons.mp hD)
    rw [List.map_cons, List.sum_cons, ih hd.2]
    by_cases h : k = d
    · subst h; simp [hd.1]
    · simp [h]

theorem sum_entries_eq (L : List (String × Int)) (hL : (L.map (·.1)).Nodup) (D : List String)
    (hD : D.Nodup) (hsub : ∀ k ∈ L.map (·.1), k ∈ D) :
    (L.map (·.2)).sum = (D.map fun a => ((L.find? (·.1 == a)).map (·.2)).getD 0).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨k, v⟩ := x
    have hn := List.nodup_cons.mp hL
    have hkL : ∀ y ∈ L, ¬ y.1 = k := fun y hy e => hn.1 (List.mem_map.mpr ⟨y, hy, e⟩)
    have hpt : ∀ a, (((((k, v) :: L).find? (·.1 == a)).map (·.2)).getD 0 : Int)
        = (if k = a then v else 0) + ((L.find? (·.1 == a)).map (·.2)).getD 0 := by
      intro a
      by_cases h : k = a
      · subst h
        have : L.find? (·.1 == k) = none := by
          rw [List.find?_eq_none]; intro y hy; simpa using hkL y hy
        simp [this]
      · simp [h]
    simp only [hpt, List.sum_map_add, sum_ite_single D hD]
    rw [← ih hn.2 (fun k' hk' => hsub k' (by simp [hk']))]
    have : k ∈ D := hsub k (by simp)
    simp [this]


/-! ## H2: each history point is the day's closing net worth -/

def stepLatest (st : HistState) (e : HistEvent) : JsMap String Int :=
  if e.isClosure then st.latest.delete e.accountId else st.latest.set e.accountId e.cents

theorem step_cases (st : HistState) (e : HistEvent) (h : HInv st) :
    (e.isClosure = true ∧ st.latest.has e.accountId = false ∧ historyStep st e = st) ∨
    (¬ (e.isClosure = true ∧ st.latest.has e.accountId = false) ∧
      historyStep st e = { latest := stepLatest st e, byDay := st.byDay.set e.day (netWorthOf (stepLatest st e)) }) := by
  obtain ⟨hl, hb⟩ := h
  unfold historyStep
  simp only [JsMap.ofList_entries _ hl, JsMap.ofList_entries _ hb]
  split_ifs with h1 h2
  · left; simp_all
  · right; simp_all [stepLatest]
  · right; simp_all [stepLatest]

theorem latestAfter_snoc (L : List HistEvent) (e : HistEvent) (a : String) :
    latestAfter (L ++ [e]) a = if e.accountId = a then (if e.isClosure then none else some e.cents) else latestAfter L a := by
  simp [latestAfter, List.foldl_append]

theorem nw_eq (L : List HistEvent) (m : JsMap String Int) (hl : m.KeysNodup)
    (hget : ∀ a, m.get? a = latestAfter L a) (hsub : ∀ k ∈ m.entries.map (·.1), k ∈ L.map (·.accountId)) :
    netWorthOf m = nwAfter L := by
  unfold netWorthOf JsMap.values nwAfter
  rw [foldl_sum (fun s v => s + v) id (fun _ _ => rfl) 0, zero_add, List.map_id]
  rw [sum_entries_eq m.entries hl _ (List.nodup_dedup _) (fun k hk => List.mem_dedup.mpr (hsub k hk))]
  congr 1; apply List.map_congr_left; intro a _
  rw [← hget a]; rfl

/-- A point `x` of the byDay map is good for the events `L`. -/
def Good (L : List HistEvent) (x : String × Int) : Prop :=
  ∃ pre e post, L = pre ++ e :: post ∧ e.day = x.1 ∧ x.2 = nwAfter (pre ++ [e]) ∧
    ∀ mid e' post', post = mid ++ e' :: post' → e'.day = x.1 →
      nwAfter (pre ++ e :: mid ++ [e']) = nwAfter (pre ++ e :: mid)

theorem good_snoc (L : List HistEvent) (x : String × Int) (e : HistEvent) (hg : Good L x)
    (h : x.1 ≠ e.day ∨ nwAfter (L ++ [e]) = nwAfter L) : Good (L ++ [e]) x := by
  obtain ⟨pre, e0, post, rfl, hd, hc, hl⟩ := hg
  refine ⟨pre, e0, post ++ [e], by simp, hd, hc, ?_⟩
  intro mid e' post' heq hd'
  rcases List.append_eq_append_iff.mp heq with ⟨a', rfl, ha⟩ | ⟨c', rfl, hc'⟩
  · -- e' is the new event
    cases a' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at ha
      obtain ⟨rfl, -⟩ := ha
      rcases h with h | h
      · exact absurd hd'.symm (by simpa [eq_comm] using h)
      · simpa using h
    | cons y ys => simp at ha
  · cases c' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hc'
      obtain ⟨rfl, -⟩ := hc'
      simp only [List.append_nil] at *
      rcases h with h | h
      · exact absurd hd'.symm (by simpa [eq_comm] using h)
      · simpa using h
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at hc'
      obtain ⟨rfl, -⟩ := hc'
      exact hl mid e' ys rfl hd'

def Inv (L : List HistEvent) (st : HistState) : Prop :=
  HInv st ∧ (∀ a, st.latest.get? a = latestAfter L a) ∧
    (∀ k ∈ st.latest.entries.map (·.1), k ∈ L.map (·.accountId)) ∧ (∀ x ∈ st.byDay.entries, Good L x)

theorem inv_step (L : List HistEvent) (st : HistState) (e : HistEvent) (h : Inv L st) :
    Inv (L ++ [e]) (historyStep st e) := by
  obtain ⟨hi, hget, hsub, hgood⟩ := h
  have hi' := step_inv st e hi
  rcases step_cases st e hi with ⟨hc, hh, hs⟩ | ⟨hn, hs⟩
  · rw [hs] at hi' ⊢
    have hget' : ∀ a, st.latest.get? a = latestAfter (L ++ [e]) a := by
      intro a; rw [latestAfter_snoc]
      by_cases ha : e.accountId = a
      · subst ha; simp [hc, get?_none_of_has _ _ hh]
      · simp [ha, hget]
    refine ⟨hi', hget', fun k hk => by simpa using Or.inl (hsub k hk), fun x hx => good_snoc L x e (hgood x hx) (Or.inr ?_)⟩
    rw [← nw_eq L st.latest hi.1 hget hsub,
      ← nw_eq (L ++ [e]) st.latest hi.1 hget' (fun k hk => by simpa using Or.inl (hsub k hk))]
  · rw [hs] at hi' ⊢
    have hget' : ∀ a, (stepLatest st e).get? a = latestAfter (L ++ [e]) a := by
      intro a; rw [latestAfter_snoc]; unfold stepLatest
      cases hc : e.isClosure
      · simp only [Bool.false_eq_true, ite_false, get?_set, hget]
      · simp only [ite_true, get?_delete, hget]
    have hsub' : ∀ k ∈ (stepLatest st e).entries.map (·.1), k ∈ (L ++ [e]).map (·.accountId) := by
      intro k hk; unfold stepLatest at hk
      split_ifs at hk
      · simpa using Or.inl (hsub k (keys_delete_sub _ _ k hk))
      · rcases keys_set_sub _ _ _ k hk with rfl | h'
        · simp
        · simpa using Or.inl (hsub k h')
    refine ⟨hi', hget', hsub', fun x hx => ?_⟩
    rcases mem_set_entries _ _ _ x hx with rfl | ⟨hx', hne⟩
    · exact ⟨L, e, [], by simp, rfl, nw_eq _ _ hi'.1 hget' hsub', fun mid e' post' h _ => by simp at h⟩
    · exact good_snoc L x e (hgood x hx') (Or.inl hne)

theorem inv_fold (L : List HistEvent) :
    Inv L (L.foldl (fun st e => historyStep st e) { latest := JsMap.empty, byDay := JsMap.empty }) := by
  induction L using List.reverseRecOn with
  | nil => exact ⟨⟨JsMap.keysNodup_empty, JsMap.keysNodup_empty⟩, fun a => rfl, by simp [JsMap.empty],
      by simp [JsMap.empty]⟩
  | append_singleton L e ih => rw [List.foldl_append]; exact inv_step L _ e ih

theorem _root_.Spec.FindashApp.H2_proof : Spec.FindashApp.H2 := by
  intro rows cls p hp
  unfold netWorthHistory at hp
  simp only [Id.run, bind, pure] at hp
  rw [forIn_append_points _ [], List.nil_append, List.mem_mergeSort] at hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  obtain ⟨pre, e, post, h1, h2, h3, h4⟩ := (inv_fold (historyEvents rows cls)).2.2.2 x hx
  exact ⟨pre, e, post, h1, h2, h3, h4⟩

end Proofs.FindashAppHistory

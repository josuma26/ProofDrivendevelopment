import Spec.FindashApp
/-! Proofs for `Spec.FindashApp.B1` (each account's latest balance, src/core/balances.ts) and
`Spec.FindashApp.T1` (tag totals, src/core/tags.ts). -/
namespace Proofs.FindashAppBalances
open PDD ts.findash_app Spec.FindashApp

def lbStep (m : JsMap String BalanceRow) (r : BalanceRow) : JsMap String BalanceRow :=
  if (match m.get? r.accountId with | none => true | some cur => laterThan r cur) then m.set r.accountId r else m

theorem lb_forIn (rows : List BalanceRow) : ∀ acc : JsMap String BalanceRow,
    (forIn (m := Id) rows acc fun r __s =>
      if (match __s.get? r.accountId with | none => true | some cur => laterThan r cur) = true then
        pure (ForInStep.yield (__s.set r.accountId r))
      else pure (ForInStep.yield __s)) = rows.foldl lbStep acc := by
  induction rows with
  | nil => intro acc; rfl
  | cons r rs ih =>
    intro acc
    rw [List.forIn_cons, List.foldl_cons, ← ih]
    unfold lbStep
    split <;> split <;> simp_all

theorem lb_eq (rows : List BalanceRow) : latestBalances rows = (rows.foldl lbStep JsMap.empty).values := by
  unfold latestBalances
  have := lb_forIn rows JsMap.empty
  simp only [Id.run, bind, pure] at this ⊢
  rw [← this]; rfl

theorem laterThan_irrefl (a : BalanceRow) : laterThan a a = false := by
  simp [laterThan]

theorem laterThan_trans {a b c : BalanceRow} (h1 : laterThan a b = true) (h2 : laterThan b c = true) :
    laterThan a c = true := by
  unfold laterThan at *
  by_cases p1 : b.takenAt < a.takenAt <;> by_cases q1 : a.takenAt < b.takenAt <;>
    by_cases p2 : c.takenAt < b.takenAt <;> by_cases q2 : b.takenAt < c.takenAt <;>
    simp_all [gt_iff_lt]
  all_goals first
    | (have := lt_trans p2 p1; simp_all; done)
    | (have hab : a.takenAt = b.takenAt := le_antisymm (not_lt.mp p1) (not_lt.mp q1)
       have hbc : b.takenAt = c.takenAt := le_antisymm (not_lt.mp p2) (not_lt.mp q2)
       subst_vars; simp_all; omega)
    | (have hab : a.takenAt = b.takenAt := le_antisymm (not_lt.mp p1) (not_lt.mp q1); simp_all; done)
    | (have hbc : b.takenAt = c.takenAt := le_antisymm (not_lt.mp p2) (not_lt.mp q2); simp_all; done)

/-- After the rows `seen`: the map holds, under each account seen, one of its rows that no seen
row of that account is later than; and nothing else. -/
def LbInv (seen : List BalanceRow) (m : JsMap String BalanceRow) : Prop :=
  m.KeysNodup ∧
  (∀ k v, m.get? k = some v → v.accountId = k ∧ v ∈ seen ∧ ∀ r ∈ seen, r.accountId = k → laterThan r v = false) ∧
  (∀ r ∈ seen, (m.get? r.accountId).isSome)

theorem lbInv_step (seen : List BalanceRow) (m : JsMap String BalanceRow) (r : BalanceRow)
    (h : LbInv seen m) : LbInv (seen ++ [r]) (lbStep m r) := by
  obtain ⟨hn, hv, hs⟩ := h
  unfold lbStep
  cases hc : m.get? r.accountId with
  | none =>
    simp only [ite_true]
    refine ⟨JsMap.keysNodup_set _ _ _ hn, ?_, ?_⟩
    · intro k v hk
      rw [JsMap.get?_set] at hk
      by_cases hkk : r.accountId = k
      · subst hkk; simp at hk; subst hk
        refine ⟨rfl, by simp, ?_⟩
        intro r' hr' hra
        rcases List.mem_append.mp hr' with hr' | hr'
        · have := hs r' hr'; rw [hra, hc] at this; simp at this
        · simp at hr'; subst hr'; exact laterThan_irrefl _
      · have hb : (r.accountId == k) = false := by simpa using hkk
        simp only [hb, Bool.false_eq_true, ite_false] at hk
        obtain ⟨h1, h2, h3⟩ := hv k v hk
        refine ⟨h1, by simp [h2], ?_⟩
        intro r' hr' hra
        rcases List.mem_append.mp hr' with hr' | hr'
        · exact h3 r' hr' hra
        · simp at hr'; subst hr'; exact absurd hra hkk
    · intro r' hr'
      rw [JsMap.get?_set]
      by_cases hkk : r.accountId = r'.accountId
      · simp [hkk]
      · have hb : (r.accountId == r'.accountId) = false := by simpa using hkk
        simp only [hb, Bool.false_eq_true, ite_false]
        rcases List.mem_append.mp hr' with hr' | hr'
        · exact hs r' hr'
        · simp at hr'; subst hr'; exact absurd rfl hkk
  | some c =>
    obtain ⟨c1, c2, c3⟩ := hv _ c hc
    by_cases hl : laterThan r c = true
    · simp only [hl, ite_true]
      refine ⟨JsMap.keysNodup_set _ _ _ hn, ?_, ?_⟩
      · intro k v hk
        rw [JsMap.get?_set] at hk
        by_cases hkk : r.accountId = k
        · subst hkk; simp at hk; subst hk
          refine ⟨rfl, by simp, ?_⟩
          intro r' hr' hra
          rcases List.mem_append.mp hr' with hr' | hr'
          · cases hx : laterThan r' r
            · rfl
            · have := c3 r' hr' hra
              rw [laterThan_trans hx hl] at this; exact absurd this (by simp)
          · simp at hr'; subst hr'; exact laterThan_irrefl _
        · have hb : (r.accountId == k) = false := by simpa using hkk
          simp only [hb, Bool.false_eq_true, ite_false] at hk
          obtain ⟨h1, h2, h3⟩ := hv k v hk
          refine ⟨h1, by simp [h2], ?_⟩
          intro r' hr' hra
          rcases List.mem_append.mp hr' with hr' | hr'
          · exact h3 r' hr' hra
          · simp at hr'; subst hr'; exact absurd hra hkk
      · intro r' hr'
        rw [JsMap.get?_set]
        by_cases hkk : r.accountId = r'.accountId
        · simp [hkk]
        · have hb : (r.accountId == r'.accountId) = false := by simpa using hkk
          simp only [hb, Bool.false_eq_true, ite_false]
          rcases List.mem_append.mp hr' with hr' | hr'
          · exact hs r' hr'
          · simp at hr'; subst hr'; exact absurd rfl hkk
    · have hl' : laterThan r c = false := by simpa using hl
      simp only [hl', Bool.false_eq_true, ite_false]
      refine ⟨hn, ?_, ?_⟩
      · intro k v hk
        obtain ⟨h1, h2, h3⟩ := hv k v hk
        refine ⟨h1, by simp [h2], ?_⟩
        intro r' hr' hra
        rcases List.mem_append.mp hr' with hr' | hr'
        · exact h3 r' hr' hra
        · simp at hr'; subst hr'
          rw [hra] at hc; rw [hc] at hk; cases hk; exact hl'
      · intro r' hr'
        rcases List.mem_append.mp hr' with hr' | hr'
        · exact hs r' hr'
        · simp at hr'; subst hr'; simp [hc]

theorem lbInv_fold (rows : List BalanceRow) : LbInv rows (rows.foldl lbStep JsMap.empty) := by
  induction rows using List.reverseRecOn with
  | nil => exact ⟨JsMap.keysNodup_empty, by simp, by simp⟩
  | append_singleton xs r ih => rw [List.foldl_append]; exact lbInv_step xs _ r ih

theorem _root_.Spec.FindashApp.B1_proof : Spec.FindashApp.B1 := by
  intro rows
  rw [lb_eq]
  obtain ⟨hn, hv, hs⟩ := lbInv_fold rows
  set m := rows.foldl lbStep JsMap.empty
  have hvals : ∀ b, b ∈ m.values ↔ ∃ k, m.get? k = some b := JsMap.mem_values m hn
  refine ⟨?_, ?_, ?_⟩
  · have : m.values.map (·.accountId) = m.entries.map (·.1) := by
      unfold JsMap.values; rw [List.map_map]
      apply List.map_congr_left; intro e he
      exact (hv e.1 e.2 (JsMap.get?_of_mem m hn he)).1
    rw [this]; exact hn
  · intro a; constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hs r hr)
      exact ⟨b, (hvals b).mpr ⟨_, hb⟩, (hv _ b hb).1⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨k, hk⟩ := (hvals b).mp hb
      exact ⟨b, (hv k b hk).2.1, rfl⟩
  · intro b hb
    obtain ⟨k, hk⟩ := (hvals b).mp hb
    obtain ⟨h1, h2, h3⟩ := hv k b hk
    subst h1
    exact ⟨h2, h3⟩

/-! ## T1: tag totals -/

def nextTotal (cur : Option TagTotal) (g : TxnTag) (t : PeriodTxn) : TagTotal :=
  let spent := if isSpending t then (0 : Int) - t.amountCents else 0
  let received := if (!t.excluded) && decide (t.amountCents > 0) then t.amountCents else 0
  match cur with
  | none => { tag := g.tag, key := g.key, spentCents := spent, receivedCents := received, count := 1 }
  | some cur => { tag := if decide (g.tag < cur.tag) then g.tag else cur.tag, key := g.key,
                  spentCents := cur.spentCents + spent, receivedCents := cur.receivedCents + received,
                  count := cur.count + 1 }

theorem addTagTotal_eq (acc : JsMap String TagTotal) (ts : List PeriodTxn) (g : TxnTag) :
    addTagTotal acc ts g = match taggedTxn ts g with
      | none => JsMap.ofList acc.entries
      | some t => (JsMap.ofList acc.entries).set g.key (nextTotal ((JsMap.ofList acc.entries).get? g.key) g t) := by
  unfold addTagTotal taggedTxn
  cases h : List.find? (fun x => x.id == g.txnId) ts with
  | none => simp [h, Id.run]; rfl
  | some t =>
    simp only [h, Id.run]
    unfold nextTotal
    cases (JsMap.ofList acc.entries).get? g.key <;> rfl

def cnt (ts : List PeriodTxn) (seen : List TxnTag) (k : String) : Int :=
  ((seen.filter fun g => g.key == k && (taggedTxn ts g).isSome).length : Int)
def spd (ts : List PeriodTxn) (seen : List TxnTag) (k : String) : Int :=
  ((seen.filter fun g => g.key == k).map (tagSpend ts)).sum

def TInv (ts : List PeriodTxn) (seen : List TxnTag) (m : JsMap String TagTotal) : Prop :=
  m.KeysNodup ∧ ∀ k, match m.get? k with
    | none => ∀ g ∈ seen, g.key = k → (taggedTxn ts g).isSome = false
    | some x => x.key = k ∧ x.count = cnt ts seen k ∧ x.spentCents = spd ts seen k ∧
        ∃ g ∈ seen, g.key = k ∧ (taggedTxn ts g).isSome

theorem cnt_append (ts : List PeriodTxn) (seen : List TxnTag) (g : TxnTag) (k : String) :
    cnt ts (seen ++ [g]) k = cnt ts seen k + (if g.key = k ∧ (taggedTxn ts g).isSome then 1 else 0) := by
  unfold cnt; rw [List.filter_append]; simp only [List.length_append]
  by_cases h : g.key = k ∧ (taggedTxn ts g).isSome = true
  · simp [h]
  · rw [if_neg h]
    have : List.filter (fun g => g.key == k && (taggedTxn ts g).isSome) [g] = [] := by
      simp only [List.filter_cons, List.filter_nil]
      split
      · rename_i hh; simp at hh; exact absurd hh h
      · rfl
    simp [this]

theorem spd_append (ts : List PeriodTxn) (seen : List TxnTag) (g : TxnTag) (k : String) :
    spd ts (seen ++ [g]) k = spd ts seen k + (if g.key = k then tagSpend ts g else 0) := by
  unfold spd; rw [List.filter_append]; simp only [List.map_append, List.sum_append]
  by_cases h : g.key = k <;> simp [h]

theorem tagSpend_none (ts : List PeriodTxn) (g : TxnTag) (h : (taggedTxn ts g).isSome = false) : tagSpend ts g = 0 := by
  unfold tagSpend; cases hh : taggedTxn ts g <;> simp_all

theorem zero_of_none (ts : List PeriodTxn) (seen : List TxnTag) (k : String)
    (h : ∀ g ∈ seen, g.key = k → (taggedTxn ts g).isSome = false) : cnt ts seen k = 0 ∧ spd ts seen k = 0 := by
  constructor
  · unfold cnt
    have : (seen.filter fun g => g.key == k && (taggedTxn ts g).isSome) = [] := by
      rw [List.filter_eq_nil_iff]; intro g hg hh; simp at hh; have := h g hg hh.1; simp_all
    simp [this]
  · unfold spd
    have : ∀ x ∈ (seen.filter fun g => g.key == k).map (tagSpend ts), x = 0 := by
      intro x hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      have ⟨hg1, hg2⟩ := List.mem_filter.mp hg
      exact tagSpend_none ts g (h g hg1 (by simpa using hg2))
    exact List.sum_eq_zero this

theorem tInv_step (ts : List PeriodTxn) (seen : List TxnTag) (m : JsMap String TagTotal) (g : TxnTag)
    (h : TInv ts seen m) : TInv ts (seen ++ [g]) (addTagTotal m ts g) := by
  obtain ⟨hn, hk⟩ := h
  rw [addTagTotal_eq, JsMap.ofList_entries m hn]
  cases ht : taggedTxn ts g with
  | none =>
    have hs : (taggedTxn ts g).isSome = false := by simp [ht]
    refine ⟨hn, fun k => ?_⟩
    have := hk k
    rw [cnt_append, spd_append, tagSpend_none ts g hs]
    cases hm : m.get? k with
    | none =>
      rw [hm] at this; simp only
      intro g' hg' hgk
      rcases List.mem_append.mp hg' with hg' | hg'
      · exact this g' hg' hgk
      · simp at hg'; subst hg'; exact hs
    | some x =>
      rw [hm] at this; simp only at this ⊢
      obtain ⟨h0, h1, h2, g', hg', h3⟩ := this
      refine ⟨h0, by simp [hs, h1], by simp [h2], g', List.mem_append_left _ hg', h3⟩
  | some t =>
    refine ⟨JsMap.keysNodup_set _ _ _ hn, fun k => ?_⟩
    have := hk k
    rw [JsMap.get?_set, cnt_append, spd_append]
    have hsome : (taggedTxn ts g).isSome = true := by simp [ht]
    have hsp : tagSpend ts g = if isSpending t then (0 : Int) - t.amountCents else 0 := by
      unfold tagSpend; rw [ht]; simp only; split_ifs <;> omega
    by_cases hkk : g.key = k
    · subst hkk
      simp only [beq_self_eq_true, ite_true, hsome, and_self]
      cases hm : m.get? g.key with
      | none =>
        rw [hm] at this
        obtain ⟨h0, h1⟩ := zero_of_none ts seen g.key this
        simp only [nextTotal, h0, h1, hsp]
        exact ⟨by simp, by simp, by simp, g, by simp, by simp, hsome⟩
      | some x =>
        rw [hm] at this
        obtain ⟨h0, h1, h2, g', hg', h3⟩ := this
        simp only [nextTotal, h1, h2, hsp]
        exact ⟨by simp, by simp, by simp, g', List.mem_append_left _ hg', h3⟩
    · have hb : (g.key == k) = false := by simpa using hkk
      simp only [hb, Bool.false_eq_true, ite_false, hkk, false_and, add_zero]
      cases hm : m.get? k with
      | none =>
        rw [hm] at this; simp only
        intro g' hg' hgk
        rcases List.mem_append.mp hg' with hg' | hg'
        · exact this g' hg' hgk
        · simp at hg'; subst hg'; exact absurd hgk hkk
      | some x =>
        rw [hm] at this
        obtain ⟨h0, h1, h2, g', hg', h3⟩ := this
        exact ⟨h0, h1, h2, g', List.mem_append_left _ hg', h3⟩

theorem tInv_fold (ts : List PeriodTxn) (tags : List TxnTag) :
    TInv ts tags (tags.foldl (fun acc g => addTagTotal acc ts g) JsMap.empty) := by
  induction tags using List.reverseRecOn with
  | nil => exact ⟨JsMap.keysNodup_empty, fun k => by simp⟩
  | append_singleton xs g ih => rw [List.foldl_append]; exact tInv_step ts xs _ g ih

theorem _root_.Spec.FindashApp.T1_proof : Spec.FindashApp.T1 := by
  intro ts tags
  unfold tagTotals
  simp only
  obtain ⟨hn, hk⟩ := tInv_fold ts tags
  set m := tags.foldl (fun acc g => addTagTotal acc ts g) JsMap.empty
  have hvals : ∀ x, x ∈ m.values ↔ ∃ k, m.get? k = some x := JsMap.mem_values m hn
  have hsome : ∀ k x, m.get? k = some x → x.key = k ∧ x.count = cnt ts tags k ∧ x.spentCents = spd ts tags k ∧
      ∃ g ∈ tags, g.key = k ∧ (taggedTxn ts g).isSome := by
    intro k x hx; have := hk k; rw [hx] at this; exact this
  refine ⟨?_, ?_, ?_⟩
  · rw [((List.mergeSort_perm _ _).map (fun x : TagTotal => x.key)).nodup_iff]
    have : m.values.map (·.key) = m.entries.map (·.1) := by
      unfold JsMap.values; rw [List.map_map]
      apply List.map_congr_left; intro e he
      exact (hsome e.1 e.2 (JsMap.get?_of_mem m hn he)).1
    rw [this]; exact hn
  · intro k; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [List.mem_mergeSort] at hx
      obtain ⟨k', hk'⟩ := (hvals x).mp hx
      obtain ⟨h1, -, -, hg⟩ := hsome k' x hk'
      rw [h1]; exact hg
    · rintro ⟨g, hg, rfl, hs⟩
      cases hm : m.get? g.key with
      | none => have := hk g.key; rw [hm] at this; have := this g hg rfl; simp_all
      | some x =>
        exact ⟨x, List.mem_mergeSort.mpr ((hvals x).mpr ⟨_, hm⟩), (hsome _ x hm).1⟩
  · intro x hx
    rw [List.mem_mergeSort] at hx
    obtain ⟨k, hk'⟩ := (hvals x).mp hx
    obtain ⟨h1, h2, h3, -⟩ := hsome k x hk'
    subst h1
    exact ⟨h2, h3⟩

end Proofs.FindashAppBalances

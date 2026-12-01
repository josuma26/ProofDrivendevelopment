import Spec.DijkstraPrecise
open Aeneas Aeneas.Std Result

/-! Proofs for `Spec.DijkstraPrecise`. -/

namespace Spec.DijkstraPrecise

/-! ## O5, R4, R9 -/

theorem O5_proof : O5 := by
  intro w w' n
  simp only [SameExceptSelfLoops, sameExceptSelfLoopsB, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h i hi j hj
    by_cases hij : i = j
    · exact Or.inl hij
    · exact Or.inr (h i hi j hj hij)
  · intro h i hi j hj hij
    exact (h i hi j hj).resolve_left hij

theorem R4_proof : R4 := by
  simp [R4, dijkstra.INF, U64.rMax]

theorem R9_proof : R9 := by
  intro w n v L
  constructor
  · rintro ⟨ds, hlen, hsum, -⟩
    simp at hlen; subst hlen; simpa using hsum.symm
  · rintro rfl
    exact ⟨[], by simp, by simp, by simp⟩


/-! ## Path library: `Edge`/`PathLength`/`IsPath` ↔ executable `edgeW`/`pathLen?` ↔ `Walk` -/

section Paths
variable (w : Slice U64) (n : ℕ)

theorem edge_iff {i j c : ℕ} : Edge w n i j c ↔ edgeW w n i j = some c := by
  unfold Edge Node edgeW
  by_cases h : i < n ∧ j < n
  · simp only [h, and_self, ↓reduceIte]
    rcases hx : w.val[i * n + j]? with _ | x
    · simp
    · by_cases hv : x.val = 2 ^ 64 - 1
      · simp only [hv, ↓reduceIte]; simp; intro h1; omega
      · simp only [hv, ↓reduceIte]; simp; omega
  · simp only [h, ↓reduceIte, reduceCtorEq, iff_false]
    rintro ⟨hi, hj, -⟩; exact h ⟨hi, hj⟩

theorem PL_nil {L : ℕ} : ¬ PathLength w n [] L := by
  rintro ⟨ds, h, -⟩; simp at h

theorem PL_single {v L : ℕ} : PathLength w n [v] L ↔ L = 0 := R9_proof w n v L

theorem PL_cons2 {a b : ℕ} {rest : List ℕ} {L : ℕ} : PathLength w n (a :: b :: rest) L ↔
    ∃ c L', Edge w n a b c ∧ PathLength w n (b :: rest) L' ∧ L = c + L' := by
  constructor
  · rintro ⟨ds, hlen, hsum, hE⟩
    obtain _ | ⟨c, ds'⟩ := ds
    · simp at hlen
    refine ⟨c, ds'.sum, ?_, ⟨ds', by simpa using hlen, rfl, ?_⟩, by simp [← hsum]⟩
    · have := hE 0 (by simp)
      simpa only [List.getD_cons_succ, List.getD_cons_zero] using this
    · intro k hk
      have := hE (k + 1) (by simp; omega)
      simpa only [List.getD_cons_succ, List.getD_cons_zero] using this
  · rintro ⟨c, L', hE, ⟨ds, hlen, hsum, hE'⟩, rfl⟩
    refine ⟨c :: ds, by simp [hlen], by simp [hsum], ?_⟩
    intro k hk
    cases k with
    | zero => simpa only [List.getD_cons_succ, List.getD_cons_zero] using hE
    | succ k =>
      simp only [List.getD_cons_succ]
      exact hE' k (by simpa using hk)

theorem PL_iff : ∀ (p : List ℕ) (L : ℕ), PathLength w n p L ↔ pathLen? w n p = some L
  | [], L => by simp [PL_nil, pathLen?]
  | [a], L => by simp [PL_single, pathLen?, eq_comm]
  | a :: b :: rest, L => by
    rw [PL_cons2, pathLen?]
    simp only [edge_iff, PL_iff (b :: rest)]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    constructor
    · rintro ⟨c, L', h1, h2, rfl⟩; exact ⟨c, h1, L', h2, rfl⟩
    · rintro ⟨c, h1, L', h2, rfl⟩; exact ⟨c, L', h1, h2, rfl⟩

theorem pathLen_snoc : ∀ (p : List ℕ) (hp : p ≠ []) (v L : ℕ),
    pathLen? w n (p ++ [v]) = some L ↔
      ∃ L' c, pathLen? w n p = some L' ∧ edgeW w n (p.getLast hp) v = some c ∧ L = L' + c
  | [], hp, _, _ => (hp rfl).elim
  | [a], _, v, L => by
    simp [pathLen?, Option.bind_eq_some_iff, eq_comm]
  | a :: b :: rest, _, v, L => by
    have ih := pathLen_snoc (b :: rest) (by simp) v
    simp only [List.cons_append, pathLen?] at ih ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, ih, List.getLast_cons (List.cons_ne_nil _ _)] 
    constructor
    · rintro ⟨c, h1, r, ⟨L', c', h2, h3, rfl⟩, rfl⟩
      exact ⟨c + L', c', ⟨c, h1, L', h2, rfl⟩, by simpa using h3, by omega⟩
    · rintro ⟨L', c', ⟨c, h1, L'', h2, rfl⟩, h3, rfl⟩
      exact ⟨c, h1, L'' + c', ⟨L'', c', h2, by simpa using h3, rfl⟩, by omega⟩

theorem pathLen_edges : ∀ (p : List ℕ) (L : ℕ), pathLen? w n p = some L →
    ∀ (i : ℕ) (h : i + 1 < p.length), ∃ c, edgeW w n p[i] p[i + 1] = some c
  | [], _, _, _, h => by simp at h
  | [_], _, _, _, h => by simp at h
  | a :: b :: rest, L, hL, i, h => by
    simp only [pathLen?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hL
    obtain ⟨c, h1, r, h2, -⟩ := hL
    cases i with
    | zero => exact ⟨c, h1⟩
    | succ i =>
      have := pathLen_edges (b :: rest) r h2 i (by simp at h ⊢; omega)
      simpa only [List.getElem_cons_succ] using this

theorem pathLen_of_edges : ∀ (p : List ℕ), p ≠ [] →
    (∀ (i : ℕ) (h : i + 1 < p.length), ∃ c, edgeW w n p[i] p[i + 1] = some c) →
    ∃ L, pathLen? w n p = some L
  | [], hp, _ => (hp rfl).elim
  | [_], _, _ => ⟨0, rfl⟩
  | a :: b :: rest, _, he => by
    obtain ⟨c, hc⟩ := he 0 (by simp)
    obtain ⟨r, hr⟩ := pathLen_of_edges (b :: rest) (by simp)
      (fun i h => by
        have := he (i + 1) (by simp at h ⊢; omega)
        simpa only [List.getElem_cons_succ] using this)
    simp at hc
    exact ⟨c + r, by simp [pathLen?, hc, hr]⟩

/-- Walks built by appending one edge at a time (the shape Dijkstra extends paths in). -/
inductive Walk (s : ℕ) : ℕ → List ℕ → ℕ → Prop
  | single : s < n → Walk s s [s] 0
  | snoc {u v : ℕ} {p : List ℕ} {L c : ℕ} :
      Walk s u p L → edgeW w n u v = some c → Walk s v (p ++ [v]) (L + c)

variable {w n}

theorem edgeW_lt {i j c : ℕ} (h : edgeW w n i j = some c) : i < n ∧ j < n := by
  unfold edgeW at h; split at h
  · assumption
  · simp at h

theorem edgeW_lt_inf {i j c : ℕ} (h : edgeW w n i j = some c) : c < 2 ^ 64 - 1 := by
  unfold edgeW at h; split at h
  · split at h
    · rename_i x _
      split at h
      · simp at h
      · simp at h; subst h; have := x.hBounds; simp [UScalarTy.numBits] at this; omega
    · simp at h
  · simp at h

theorem Walk.props {s t : ℕ} {p : List ℕ} {L : ℕ} (h : Walk w n s t p L) :
    p.head? = some s ∧ p.getLast? = some t ∧ (∀ v ∈ p, v < n) ∧ pathLen? w n p = some L := by
  induction h with
  | single hs => simp [hs, pathLen?]
  | @snoc u v p L c hw he ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hp : p ≠ [] := by rintro rfl; simp at h1
    refine ⟨by simp [List.head?_append, h1], by simp, ?_, ?_⟩
    · intro x hx; simp at hx
      rcases hx with hx | rfl
      · exact h3 x hx
      · exact (edgeW_lt he).2
    · rw [pathLen_snoc w n p hp]
      refine ⟨L, c, h4, ?_, rfl⟩
      rw [List.getLast?_eq_some_getLast hp] at h2; simp at h2; rw [h2]; exact he

theorem Walk.lt {s t : ℕ} {p : List ℕ} {L : ℕ} (h : Walk w n s t p L) : s < n ∧ t < n := by
  obtain ⟨h1, h2, h3, -⟩ := h.props
  exact ⟨h3 s (List.mem_of_head? h1), h3 t (List.mem_of_getLast? h2)⟩

theorem Walk.of_props (s : ℕ) : ∀ (p : List ℕ) (t L : ℕ),
    p.head? = some s → p.getLast? = some t → (∀ v ∈ p, v < n) → pathLen? w n p = some L →
    Walk w n s t p L := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro t L h; simp at h
  | append_singleton q v ih =>
    intro t L h1 h2 h3 h4
    simp at h2; subst h2
    by_cases hq : q = []
    · subst hq; simp at h1; subst h1
      simp [pathLen?] at h4; subst h4
      exact Walk.single (h3 _ (by simp))
    · rw [pathLen_snoc w n q hq] at h4
      obtain ⟨L', c, h5, h6, rfl⟩ := h4
      refine Walk.snoc (ih (q.getLast hq) L' ?_ ?_ ?_ h5) h6
      · rw [List.head?_append] at h1
        rcases hq' : q.head? with _ | a
        · simp at hq'; exact (hq hq').elim
        · rw [hq'] at h1; simpa using h1
      · exact List.getLast?_eq_some_getLast hq
      · intro x hx; exact h3 x (by simp [hx])

theorem walk_iff {s t : ℕ} {p : List ℕ} {L : ℕ} :
    (IsPath w n s t p ∧ PathLength w n p L) ↔ Walk w n s t p L := by
  rw [PL_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3, -⟩, h4⟩; exact Walk.of_props s p t L h1 h2 h3 h4
  · intro h
    obtain ⟨h1, h2, h3, h4⟩ := h.props
    refine ⟨⟨h1, h2, h3, fun i hi => ?_⟩, h4⟩
    obtain ⟨c, hc⟩ := pathLen_edges w n p L h4 i hi
    exact ⟨c, (edge_iff w n).2 hc⟩

theorem isPath_walk {s t : ℕ} {p : List ℕ} (h : IsPath w n s t p) :
    ∃ L, Walk w n s t p L := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨L, hL⟩ := pathLen_of_edges w n p (by rintro rfl; simp at h1)
    (fun i hi => by obtain ⟨c, hc⟩ := h4 i hi; exact ⟨c, (edge_iff w n).1 hc⟩)
  exact ⟨L, Walk.of_props s p t L h1 h2 h3 hL⟩

theorem reachable_iff {s t : ℕ} : Reachable w n s t ↔ ∃ p L, Walk w n s t p L := by
  constructor
  · rintro ⟨p, hp⟩; obtain ⟨L, hL⟩ := isPath_walk hp; exact ⟨p, L, hL⟩
  · rintro ⟨p, L, h⟩; exact ⟨p, (walk_iff.2 h).1⟩

theorem minPath_iff {s t L : ℕ} : MinPathLength w n s t L ↔
    (∃ p, Walk w n s t p L) ∧ ∀ p L', Walk w n s t p L' → L ≤ L' := by
  unfold MinPathLength
  constructor
  · rintro ⟨⟨p, h1, h2⟩, h3⟩
    exact ⟨⟨p, walk_iff.1 ⟨h1, h2⟩⟩, fun p L' h => h3 p L' (walk_iff.2 h).1 (walk_iff.2 h).2⟩
  · rintro ⟨⟨p, h⟩, h3⟩
    exact ⟨⟨p, walk_iff.2 h⟩, fun p L' h1 h2 => h3 p L' (walk_iff.1 ⟨h1, h2⟩)⟩

theorem spb_iff : SimplePathsBounded w n ↔
    ∀ s t p L, Walk w n s t p L → p.Nodup → L < 2 ^ 64 - 1 := by
  unfold SimplePathsBounded
  constructor
  · intro h s t p L hw hnd; exact h s t p L (walk_iff.2 hw).1 hnd (walk_iff.2 hw).2
  · intro h s t p L h1 hnd h2; exact h s t p L (walk_iff.1 ⟨h1, h2⟩) hnd

theorem Walk.prefix {s t : ℕ} {p : List ℕ} {L : ℕ} (h : Walk w n s t p L) {x : ℕ} (hx : x ∈ p) :
    ∃ q L', Walk w n s x q L' ∧ L' ≤ L ∧ q <+: p := by
  induction h with
  | single hs => simp at hx; subst hx; exact ⟨_, _, Walk.single hs, le_rfl, List.prefix_refl _⟩
  | @snoc u v p L c hw he ih =>
    simp at hx
    rcases hx with hx | rfl
    · obtain ⟨q, L', h1, h2, h3⟩ := ih hx
      exact ⟨q, L', h1, by omega, h3.trans (List.prefix_append _ _)⟩
    · exact ⟨_, _, Walk.snoc hw he, le_rfl, List.prefix_refl _⟩

theorem Walk.simple {s t : ℕ} {p : List ℕ} {L : ℕ} (h : Walk w n s t p L) :
    ∃ q L', Walk w n s t q L' ∧ q.Nodup ∧ L' ≤ L := by
  induction h with
  | single hs => exact ⟨_, _, Walk.single hs, by simp, le_rfl⟩
  | @snoc u v p L c hw he ih =>
    obtain ⟨q, L', h1, h2, h3⟩ := ih
    by_cases hv : v ∈ q
    · obtain ⟨q', L'', h4, h5, h6⟩ := h1.prefix hv
      exact ⟨q', L'', h4, h2.sublist h6.sublist, by omega⟩
    · refine ⟨q ++ [v], L' + c, Walk.snoc h1 he, ?_, by omega⟩
      rw [List.nodup_append]; refine ⟨h2, by simp, ?_⟩
      intro a ha b hb; simp at hb; subst hb; rintro rfl; exact hv ha

theorem Walk.length_le {s t : ℕ} {p : List ℕ} {L : ℕ} (h : Walk w n s t p L) (hnd : p.Nodup) :
    p.length ≤ n := by
  have hsub : p ⊆ List.range n := fun x hx => by
    simpa using h.props.2.2.1 x hx
  simpa using (List.subperm_of_subset hnd hsub).length_le

theorem Walk.ne_nil {s t : ℕ} {p : List ℕ} {L : ℕ} (h : Walk w n s t p L) : p ≠ [] := by
  rintro rfl; simpa using h.props.1

theorem Walk.length_pos {s t : ℕ} {p : List ℕ} {L : ℕ} (h : Walk w n s t p L) : 1 ≤ p.length := by
  have := h.ne_nil; cases p <;> simp_all

end Paths

theorem O1_proof : O1 := by
  intro w n p L
  simp [pathLengthB, PL_iff]

/-! ## Oracles O2, O3 -/

section Oracles
variable {w : Slice U64} {n : ℕ}

theorem walk_cases_le {s t : ℕ} {p : List ℕ} {L k : ℕ} (h : Walk w n s t p L)
    (hk : p.length ≤ k + 2) :
    (p.length ≤ k + 1) ∨ ∃ u q L' c, Walk w n s u q L' ∧ q.length ≤ k + 1 ∧
      edgeW w n u t = some c ∧ L = L' + c := by
  cases h with
  | single hs => left; simp
  | snoc hw he =>
    right; simp only [List.length_append, List.length_singleton] at hk
    exact ⟨_, _, _, _, hw, by omega, he, rfl⟩

theorem walk_len1 {s t : ℕ} {p : List ℕ} {L : ℕ} (h : Walk w n s t p L) (hk : p.length ≤ 1) :
    t = s ∧ s < n ∧ L = 0 := by
  cases h with
  | single hs => exact ⟨rfl, hs, rfl⟩
  | snoc hw he =>
    have := hw.length_pos; simp only [List.length_append, List.length_singleton] at hk; omega

theorem reachRound_getD (r : List Bool) (t : ℕ) :
    (reachRound w n r).getD t false = true ↔
      t < n ∧ (r.getD t false = true ∨ ∃ i < n, r.getD i false = true ∧ (edgeW w n i t).isSome) := by
  unfold reachRound
  by_cases ht : t < n
  · simp [List.getD_eq_getElem?_getD, ht, List.any_eq_true]
  · simp [List.getD_eq_getElem?_getD, ht]

theorem reach_iter (s : ℕ) : ∀ (k t : ℕ),
    ((reachRound w n)^[k] ((List.range n).map (· == s))).getD t false = true ↔
      ∃ p L, Walk w n s t p L ∧ p.length ≤ k + 1
  | 0, t => by
    simp only [Function.iterate_zero, id]
    have : ((List.range n).map (· == s)).getD t false = true ↔ t < n ∧ t = s := by
      by_cases ht : t < n <;> simp [List.getD_eq_getElem?_getD, ht]
    rw [this]
    constructor
    · rintro ⟨ht, rfl⟩; exact ⟨[t], 0, Walk.single ht, by simp⟩
    · rintro ⟨p, L, h, hl⟩; obtain ⟨rfl, hs, -⟩ := walk_len1 h hl; exact ⟨hs, rfl⟩
  | k + 1, t => by
    rw [Function.iterate_succ_apply', reachRound_getD]
    simp only [reach_iter s k]
    constructor
    · rintro ⟨ht, ⟨p, L, h, hl⟩ | ⟨i, hi, ⟨p, L, h, hl⟩, he⟩⟩
      · exact ⟨p, L, h, by omega⟩
      · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 he
        exact ⟨_, _, Walk.snoc h hc, by simp; omega⟩
    · rintro ⟨p, L, h, hl⟩
      refine ⟨h.lt.2, ?_⟩
      rcases walk_cases_le h hl with h' | ⟨u, q, L', c, hw, hq, he, -⟩
      · exact Or.inl ⟨p, L, h, h'⟩
      · exact Or.inr ⟨u, hw.lt.2, ⟨q, L', hw, hq⟩, by simp [he]⟩

/-- `o` is the minimum of the set `S` (`none` iff `S` is empty). -/
def IsMin (S : ℕ → Prop) : Option ℕ → Prop
  | none => ∀ x, ¬ S x
  | some L => S L ∧ ∀ x, S x → L ≤ x

theorem IsMin.congr {S T : ℕ → Prop} {o : Option ℕ} (h : ∀ x, S x ↔ T x) (hS : IsMin S o) :
    IsMin T o := by
  cases o with
  | none => intro x hx; exact hS x ((h x).2 hx)
  | some L => exact ⟨(h L).1 hS.1, fun x hx => hS.2 x ((h x).2 hx)⟩

theorem minOpt_isMin {S T : ℕ → Prop} {a b : Option ℕ} (ha : IsMin S a) (hb : IsMin T b) :
    IsMin (fun x => S x ∨ T x) (minOpt a b) := by
  cases a with
  | none =>
    cases b with
    | none => intro x hx; rcases hx with hx | hx; exact ha x hx; exact hb x hx
    | some y => exact ⟨Or.inr hb.1, fun x hx => hx.elim (fun h => (ha x h).elim) (hb.2 x)⟩
  | some y =>
    cases b with
    | none => exact ⟨Or.inl ha.1, fun x hx => hx.elim (ha.2 x) (fun h => (hb x h).elim)⟩
    | some z =>
      simp only [minOpt, IsMin]
      refine ⟨?_, fun x hx => ?_⟩
      · rcases le_total y z with h | h
        · rw [min_eq_left h]; exact Or.inl ha.1
        · rw [min_eq_right h]; exact Or.inr hb.1
      · rcases hx with hx | hx
        · exact le_trans (min_le_left _ _) (ha.2 x hx)
        · exact le_trans (min_le_right _ _) (hb.2 x hx)

theorem foldl_minOpt_isMin (f : ℕ → Option ℕ) (T : ℕ → ℕ → Prop) :
    ∀ (l : List ℕ) (S : ℕ → Prop) (a : Option ℕ),
    IsMin S a → (∀ i ∈ l, IsMin (T i) (f i)) →
    IsMin (fun x => S x ∨ ∃ i ∈ l, T i x) (l.foldl (fun acc i => minOpt acc (f i)) a)
  | [], S, a, ha, _ => ha.congr (by simp)
  | i :: l, S, a, ha, hf => by
    simp only [List.foldl_cons]
    have := foldl_minOpt_isMin f T l _ _ (minOpt_isMin ha (hf i (by simp)))
      (fun j hj => hf j (by simp [hj]))
    refine this.congr (fun x => ?_)
    simp only [List.mem_cons]; constructor
    · rintro ((h | h) | ⟨j, hj, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, Or.inl rfl, h⟩
      · exact Or.inr ⟨j, Or.inr hj, h⟩
    · rintro (h | ⟨j, rfl | hj, h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨j, hj, h⟩

/-- walks from `s` to `t` of length `x` with at most `k + 1` nodes -/
def WK (w : Slice U64) (n s k t x : ℕ) : Prop := ∃ p, Walk w n s t p x ∧ p.length ≤ k + 1

theorem bf_iter (s : ℕ) : ∀ (k t : ℕ),
    IsMin (WK w n s k t) (((bfRound w n)^[k]
      ((List.range n).map fun v => if v = s then some 0 else none)).getD t none)
  | 0, t => by
    simp only [Function.iterate_zero, id]
    by_cases ht : t < n
    · by_cases hts : t = s
      · subst hts
        have : ((List.range n).map fun v => if v = t then some 0 else none).getD t none
            = some 0 := by simp [List.getD_eq_getElem?_getD, ht]
        rw [this]
        exact ⟨⟨[t], Walk.single ht, by simp⟩, fun x _ => Nat.zero_le _⟩
      · have : ((List.range n).map fun v => if v = s then some 0 else none).getD t none
            = none := by simp [List.getD_eq_getElem?_getD, ht, hts]
        rw [this]
        rintro x ⟨p, h, hl⟩; exact hts (walk_len1 h hl).1
    · have : ((List.range n).map fun v => if v = s then some 0 else none).getD t none
          = none := by simp [List.getD_eq_getElem?_getD, ht]
      rw [this]
      rintro x ⟨p, h, -⟩; exact ht h.lt.2
  | k + 1, t => by
    have IH := fun t => bf_iter s k t
    rw [Function.iterate_succ_apply']
    generalize (bfRound w n)^[k] _ = d at IH ⊢
    by_cases ht : t < n
    · have hget : (bfRound w n d).getD t none = (List.range n).foldl (fun acc i => minOpt acc
          (do let a ← d.getD i none; let c ← edgeW w n i t; pure (a + c))) (d.getD t none) := by
        simp [bfRound, List.getD_eq_getElem?_getD, ht]
      rw [hget]
      refine (foldl_minOpt_isMin _
        (fun i x => ∃ a c, WK w n s k i a ∧ edgeW w n i t = some c ∧ x = a + c)
        _ _ _ (IH t) ?_).congr ?_
      · intro i _
        have hdi := IH i
        rcases hdi' : d.getD i none with _ | a
        · rw [hdi'] at hdi
          simp only [hdi', Option.bind_eq_bind, Option.bind_none]
          rintro x ⟨a, c, ha, -⟩; exact hdi a ha
        · rw [hdi'] at hdi
          rcases hc : edgeW w n i t with _ | c
          · simp only [hdi', hc, Option.bind_eq_bind, Option.bind_some, Option.bind_none]
            rintro x ⟨a, c, -, hc', -⟩; simp [hc] at hc'
          · simp only [hdi', hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
            refine ⟨⟨a, c, hdi.1, rfl, rfl⟩, ?_⟩
            rintro x ⟨a', c', ha', hc', rfl⟩
            simp [hc] at hc'; subst hc'
            have := hdi.2 a' ha'; omega
      · intro x; constructor
        · rintro (⟨p, h, hl⟩ | ⟨i, -, a, c, ⟨p, h, hl⟩, he, rfl⟩)
          · exact ⟨p, h, by omega⟩
          · exact ⟨_, Walk.snoc h he, by simp; omega⟩
        · rintro ⟨p, h, hl⟩
          rcases walk_cases_le h hl with h' | ⟨u, q, L', c, hw, hq, he, rfl⟩
          · exact Or.inl ⟨p, h, h'⟩
          · exact Or.inr ⟨u, by simpa using hw.lt.2, L', c, ⟨q, hw, hq⟩, he, rfl⟩
    · have : (bfRound w n d).getD t none = none := by
        simp [bfRound, List.getD_eq_getElem?_getD, ht]
      rw [this]
      rintro x ⟨p, h, -⟩; exact ht h.lt.2

end Oracles

theorem O2_proof : O2 := by
  intro w n s t
  rw [reachable_iff, reachableB, reach_iter]
  constructor
  · rintro ⟨p, L, h⟩
    obtain ⟨q, L', h', hnd, -⟩ := h.simple
    exact ⟨q, L', h', by have := h'.length_le hnd; omega⟩
  · rintro ⟨p, L, h, -⟩; exact ⟨p, L, h⟩

theorem O3_proof : O3 := by
  intro w n s t L
  rw [minPath_iff]
  unfold minPathLengthB
  have H := bf_iter (w := w) (n := n) s n t
  generalize ((bfRound w n)^[n] _).getD t none = o at H
  constructor
  · rintro ⟨⟨p, hp⟩, hmin⟩
    obtain ⟨q, L', hq, hnd, hle⟩ := hp.simple
    have hL' : L' = L := le_antisymm hle (hmin q L' hq)
    subst hL'
    have hw : WK w n s n t L' := ⟨q, hq, by have := hq.length_le hnd; omega⟩
    cases o with
    | none => exact (H _ hw).elim
    | some L0 =>
      obtain ⟨⟨p0, hp0, -⟩, h2⟩ := H
      have := hmin p0 L0 hp0; have := h2 _ hw
      simp; omega
  · intro h
    cases o with
    | none => simp at h
    | some L0 =>
      simp at h; subst h
      obtain ⟨⟨p0, hp0, -⟩, h2⟩ := H
      refine ⟨⟨p0, hp0⟩, fun p L' hp => ?_⟩
      obtain ⟨q, L'', hq, hnd, hle⟩ := hp.simple
      have := h2 L'' ⟨q, hq, by have := hq.length_le hnd; omega⟩
      omega

/-! ## Oracle O4 -/

section O4
variable {w : Slice U64} {n : ℕ}

/-- `q` is the reverse of a simple walk with `m` nodes and length `L` -/
def SW (w : Slice U64) (n m : ℕ) (q : List ℕ) (L : ℕ) : Prop :=
  ∃ s t p, Walk w n s t p L ∧ p.Nodup ∧ p.length = m ∧ q = p.reverse

theorem walk_single_eq {s t : ℕ} {p : List ℕ} {L : ℕ} (h : Walk w n s t p L)
    (hk : p.length ≤ 1) : p = [s] ∧ t = s ∧ s < n ∧ L = 0 := by
  cases h with
  | single hs => exact ⟨rfl, rfl, hs, rfl⟩
  | snoc hw he =>
    have := hw.length_pos; simp only [List.length_append, List.length_singleton] at hk; omega

theorem start_mem (q : List ℕ) (L : ℕ) :
    (q, L) ∈ (List.range n).map (fun s => ([s], 0)) ↔ SW w n 1 q L := by
  simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨s, hs, rfl, rfl⟩; exact ⟨s, s, [s], Walk.single hs, by simp, rfl, rfl⟩
  · rintro ⟨s, t, p, h, -, hl, rfl⟩
    obtain ⟨rfl, -, hs, rfl⟩ := walk_single_eq h (by omega)
    exact ⟨s, hs, rfl, rfl⟩

theorem extend_mem (cur : List (List ℕ × ℕ)) (k : ℕ)
    (hcur : ∀ q L, (q, L) ∈ cur ↔ SW w n (k + 1) q L) (q' : List ℕ) (L' : ℕ) :
    (q', L') ∈ extendSimple w n cur ↔ SW w n (k + 2) q' L' := by
  unfold extendSimple
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range, Prod.exists]
  constructor
  · rintro ⟨q, L, hmem, j, hj, hx⟩
    obtain ⟨s, t, p, h, hnd, hl, rfl⟩ := (hcur q L).1 hmem
    split at hx
    · simp at hx
    · rename_i hjq
      rcases hc : edgeW w n (p.reverse.headD 0) j with _ | c
      · rw [hc] at hx; simp at hx
      · rw [hc] at hx; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        have hlast : p.reverse.headD 0 = t := by
          rw [List.headD_eq_head?_getD, List.head?_reverse, h.props.2.1]; rfl
        rw [hlast] at hc
        refine ⟨s, j, p ++ [j], Walk.snoc h hc, ?_, by simp; omega, by simp⟩
        rw [List.nodup_append]; refine ⟨hnd, by simp, ?_⟩
        intro a ha b hb; simp at hb; subst hb; rintro rfl; exact hjq (by simpa using ha)
  · rintro ⟨s, t, p', h, hnd, hl, rfl⟩
    cases h with
    | single hs => simp at hl
    | @snoc u _ p L c hw he =>
      simp only [List.length_append, List.length_singleton] at hl
      rw [List.nodup_append] at hnd
      refine ⟨p.reverse, L, (hcur _ _).2 ⟨s, u, p, hw, hnd.1, by omega, rfl⟩, t,
        (edgeW_lt he).2, ?_⟩
      have htp : t ∉ p.reverse := by
        intro ht; exact hnd.2.2 t (by simpa using ht) t (by simp) rfl
      simp [htp, hw.props.2.1, he]

theorem fold_mem (g : List (List ℕ × ℕ) × List (List ℕ × ℕ) → ℕ →
      List (List ℕ × ℕ) × List (List ℕ × ℕ))
    (hg : ∀ acc cur i, g (acc, cur) i = (acc ++ extendSimple w n cur, extendSimple w n cur)) :
    ∀ (l : List ℕ) (k : ℕ) (acc cur : List (List ℕ × ℕ)),
    (∀ q L, (q, L) ∈ cur ↔ SW w n (k + 1) q L) →
    (∀ q L, (q, L) ∈ acc ↔ ∃ m ≤ k, SW w n (m + 1) q L) →
    ∀ q L, (q, L) ∈ (l.foldl g (acc, cur)).1 ↔ ∃ m ≤ k + l.length, SW w n (m + 1) q L
  | [], k, acc, cur, _, hacc => by simpa using hacc
  | i :: l, k, acc, cur, hcur, hacc => by
    rw [List.foldl_cons, hg]
    have := fold_mem g hg l (k + 1) (acc ++ extendSimple w n cur) (extendSimple w n cur)
      (extend_mem cur k hcur) (fun q L => by
      rw [List.mem_append, hacc, extend_mem cur k hcur]
      constructor
      · rintro (⟨m, hm, h⟩ | h)
        · exact ⟨m, by omega, h⟩
        · exact ⟨k + 1, le_rfl, h⟩
      · rintro ⟨m, hm, h⟩
        rcases Nat.lt_or_eq_of_le hm with hm | rfl
        · exact Or.inl ⟨m, by omega, h⟩
        · exact Or.inr h)
    intro q L; rw [this]; simp only [List.length_cons]
    constructor <;> rintro ⟨m, hm, h⟩ <;> exact ⟨m, by omega, h⟩

end O4

theorem O4_proof : O4 := by
  intro w n
  rw [spb_iff]
  unfold simplePathsBoundedB
  simp only [List.all_eq_true, decide_eq_true_eq, Prod.forall]
  have hstart := start_mem (w := w) (n := n)
  have H := fold_mem (w := w) (n := n)
    (fun (acc, cur) _ => let nx := extendSimple w n cur; (acc ++ nx, nx)) (fun _ _ _ => rfl)
    (List.range n) 0 _ _ hstart
    (fun q L => by
      rw [hstart]; constructor
      · intro h; exact ⟨0, le_rfl, h⟩
      · rintro ⟨m, hm, h⟩; obtain rfl : m = 0 := by omega
        exact h)
  constructor
  · intro hb q L hmem
    obtain ⟨m, -, s, t, p, h, hnd, -, -⟩ := (H q L).1 hmem
    exact hb s t p L h hnd
  · intro hb s t p L h hnd
    have h1 := h.length_pos; have h2 := h.length_le hnd
    exact hb p.reverse L ((H _ _).2 ⟨p.length - 1, by simp; omega,
      s, t, p, h, hnd, by omega, rfl⟩)

/-! ## The algorithm -/

section Algo
open dijkstra

local notation "INFN" => (2 ^ 64 - 1 : ℕ)

/-- `dist[x]` as a natural number -/
def dv (d : List U64) (x : ℕ) : ℕ := (d.getD x 0#u64).val
/-- `done[x]` -/
def dn (b : List Bool) (x : ℕ) : Bool := b.getD x false

theorem inf_val : dijkstra.INF.val = INFN := R4_proof

theorem u64_le (x : U64) : x.val ≤ INFN := by
  have := x.hBounds; simp [UScalarTy.numBits] at this; omega

theorem dv_le (d : List U64) (x : ℕ) : dv d x ≤ INFN := u64_le _

theorem dv_eq {d : List U64} {i : ℕ} (h : i < d.length) : dv d i = d[i].val := by
  simp [dv, List.getD_eq_getElem?_getD, h]

theorem dn_eq {b : List Bool} {i : ℕ} (h : i < b.length) : dn b i = b[i] := by
  simp [dn, List.getD_eq_getElem?_getD, h]

theorem dv_set {d : List U64} {i : ℕ} (x : U64) (h : i < d.length) (j : ℕ) :
    dv (d.set i x) j = if i = j then x.val else dv d j := by
  simp only [dv, List.getD_eq_getElem?_getD, List.getElem?_set]
  split <;> simp_all

theorem dn_set {b : List Bool} {i : ℕ} (x : Bool) (h : i < b.length) (j : ℕ) :
    dn (b.set i x) j = if i = j then x else dn b j := by
  simp only [dn, List.getD_eq_getElem?_getD, List.getElem?_set]
  split <;> simp_all

/-- initialisation loop -/
theorem init_spec (n : Usize) (dist : alloc.vec.Vec U64) (done : alloc.vec.Vec Bool) (k : Usize)
    (hk : k.val ≤ n.val) (hd : dist.val = List.replicate k.val INF)
    (hb : done.val = List.replicate k.val false) :
    dijkstra_loop0 n dist done k ⦃ d b =>
      d.val = List.replicate n.val INF ∧ b.val = List.replicate n.val false ⦄ := by
  unfold dijkstra_loop0
  apply loop.spec_decr_nat
    (measure := fun (s : alloc.vec.Vec U64 × alloc.vec.Vec Bool × Usize) => n.val - s.2.2.val)
    (inv := fun s => s.2.2.val ≤ n.val ∧ s.1.val = List.replicate s.2.2.val INF ∧
      s.2.1.val = List.replicate s.2.2.val false)
  · rintro ⟨d, b, k⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    simp only [dijkstra_loop0.body]
    split
    · have : d.val.length < Usize.max := by simp [h2]; scalar_tac
      step as ⟨ d1, hd1 ⟩
      have : b.val.length < Usize.max := by simp [h3]; scalar_tac
      step as ⟨ b1, hb1 ⟩
      step as ⟨ k1, hk1 ⟩
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · simp [hd1, h2, hk1, List.replicate_succ']
      · simp [hb1, h3, hk1, List.replicate_succ']
    · have : k.val = n.val := by scalar_tac
      simp [h2, h3, this]
  · exact ⟨hk, hd, hb⟩

/-- selection loop: find a not-done node of minimal (finite) distance -/
theorem select_spec (n : Usize) (dist : alloc.vec.Vec U64) (done : alloc.vec.Vec Bool)
    (u : Usize) (best : U64) (i : Usize)
    (hd : dist.val.length = n.val) (hb : done.val.length = n.val) (hi : i.val ≤ n.val)
    (hub : (u = n ∧ best.val = INFN) ∨ (u.val < n.val ∧ dn done.val u.val = false ∧
      best.val = dv dist.val u.val ∧ best.val < INFN))
    (hmin : ∀ x < i.val, dn done.val x = false → best.val ≤ dv dist.val x) :
    dijkstra_loop1_loop0 n dist done u best i ⦃ u' best' =>
      ((u' = n ∧ best'.val = INFN) ∨ (u'.val < n.val ∧ dn done.val u'.val = false ∧
        best'.val = dv dist.val u'.val ∧ best'.val < INFN)) ∧
      ∀ x < n.val, dn done.val x = false → best'.val ≤ dv dist.val x ⦄ := by
  unfold dijkstra_loop1_loop0
  apply loop.spec_decr_nat
    (measure := fun (s : Usize × U64 × Usize) => n.val - s.2.2.val)
    (inv := fun s => s.2.2.val ≤ n.val ∧
      ((s.1 = n ∧ s.2.1.val = INFN) ∨ (s.1.val < n.val ∧ dn done.val s.1.val = false ∧
        s.2.1.val = dv dist.val s.1.val ∧ s.2.1.val < INFN)) ∧
      ∀ x < s.2.2.val, dn done.val x = false → s.2.1.val ≤ dv dist.val x)
  · rintro ⟨u, best, i⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    simp only [dijkstra_loop1_loop0.body]
    split
    · rename_i hin
      step as ⟨ b, hbv ⟩
      have hbi : dn done.val i.val = b := by rw [dn_eq (by scalar_tac), hbv]
      split
      · rename_i hbt
        step as ⟨ i1, hi1 ⟩
        refine ⟨by scalar_tac, h2, ?_, by scalar_tac⟩
        intro x hx hdx
        rcases Nat.lt_or_eq_of_le (show x ≤ i.val by scalar_tac) with hx | rfl
        · exact h3 x hx hdx
        · rw [hbi, hbt] at hdx; simp at hdx
      · rename_i hbf
        step as ⟨ di, hdi ⟩
        have hdi' : dv dist.val i.val = di.val := by rw [dv_eq (by scalar_tac), hdi]
        split
        · rename_i hlt
          step as ⟨ i1, hi1 ⟩
          refine ⟨by scalar_tac, Or.inr ⟨by scalar_tac, by rw [hbi]; simpa using hbf,
            hdi'.symm, ?_⟩, ?_, by scalar_tac⟩
          · have := u64_le best; scalar_tac
          · intro x hx hdx
            rcases Nat.lt_or_eq_of_le (show x ≤ i.val by scalar_tac) with hx | rfl
            · have := h3 x hx hdx; scalar_tac
            · rw [hdi']
        · rename_i hge
          step as ⟨ i1, hi1 ⟩
          refine ⟨by scalar_tac, h2, ?_, by scalar_tac⟩
          intro x hx hdx
          rcases Nat.lt_or_eq_of_le (show x ≤ i.val by scalar_tac) with hx | rfl
          · exact h3 x hx hdx
          · rw [hdi']; scalar_tac
    · rename_i hge
      simp only [WP.spec_ok]
      refine ⟨h2, fun x hx hdx => h3 x (by scalar_tac) hdx⟩
  · exact ⟨hi, hub, hmin⟩

/-- what one relaxation pass does to node `x` -/
def RelaxPost (w : Slice U64) (n u best : ℕ) (b : List Bool) (d d' : List U64) (x : ℕ) : Prop :=
  (dn b x = true → dv d' x = dv d x) ∧
  (dn b x = false →
    (dv d' x = dv d x ∧ ∀ c, edgeW w n u x = some c → dv d x ≤ best + c) ∨
    (∃ c, edgeW w n u x = some c ∧ dv d' x = best + c ∧ best + c < dv d x))

theorem edgeW_eq {w : Slice U64} {n u v : ℕ} {x : U64} (hu : u < n) (hv : v < n)
    (hx : w.val[u * n + v]? = some x) :
    edgeW w n u v = if x.val = 2 ^ 64 - 1 then none else some x.val := by
  simp [edgeW, hu, hv, hx]

theorem relax_step_inv {w : Slice U64} {n u best : ℕ} {b : List Bool} {d0 d d1 : List U64} {v : ℕ}
    (hpost : RelaxPost w n u best b d0 d1 v) (hsame : ∀ x, x ≠ v → dv d1 x = dv d x)
    (hpre : ∀ x < v, RelaxPost w n u best b d0 d x)
    (hrest : ∀ x, v ≤ x → dv d x = dv d0 x) :
    (∀ x < v + 1, RelaxPost w n u best b d0 d1 x) ∧ (∀ x, v + 1 ≤ x → dv d1 x = dv d0 x) := by
  refine ⟨fun x hx => ?_, fun x hx => by rw [hsame x (by omega), hrest x (by omega)]⟩
  rcases Nat.lt_or_eq_of_le (show x ≤ v by omega) with hx | rfl
  · have h := hpre x hx
    unfold RelaxPost at h ⊢
    rw [hsame x (by omega)]; exact h
  · exact hpost

/-- relaxation loop over all `v` -/
theorem relax_spec (w : Slice U64) (n : Usize) (done : alloc.vec.Vec Bool) (u : Usize) (best : U64)
    (dist0 dist : alloc.vec.Vec U64) (v : Usize)
    (hw : w.val.length = n.val * n.val) (hu : u.val < n.val)
    (hd : dist.val.length = n.val) (hb : done.val.length = n.val) (hv : v.val ≤ n.val)
    (hof : ∀ x c, dn done.val x = false → edgeW w n.val u.val x = some c → best.val + c < INFN)
    (hpre : ∀ x < v.val, RelaxPost w n.val u.val best.val done.val dist0.val dist.val x)
    (hrest : ∀ x, v.val ≤ x → dv dist.val x = dv dist0.val x) :
    dijkstra_loop1_loop1 w n dist done u best v ⦃ d' =>
      d'.val.length = n.val ∧
      ∀ x < n.val, RelaxPost w n.val u.val best.val done.val dist0.val d'.val x ⦄ := by
  have hwmax : w.val.length ≤ Usize.max := w.property
  unfold dijkstra_loop1_loop1
  apply loop.spec_decr_nat
    (measure := fun (s : alloc.vec.Vec U64 × Usize) => n.val - s.2.val)
    (inv := fun s => s.2.val ≤ n.val ∧ s.1.val.length = n.val ∧
      (∀ x < s.2.val, RelaxPost w n.val u.val best.val done.val dist0.val s.1.val x) ∧
      (∀ x, s.2.val ≤ x → dv s.1.val x = dv dist0.val x))
  · rintro ⟨dist, v⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    simp only [dijkstra_loop1_loop1.body]
    split
    · rename_i hvn
      have hidx : u.val * n.val + v.val < n.val * n.val := by
        have : (u.val + 1) * n.val ≤ n.val * n.val := Nat.mul_le_mul_right _ (by scalar_tac)
        rw [Nat.add_mul] at this; scalar_tac
      have hun : u.val * n.val ≤ n.val * n.val := by omega
      step as ⟨ i, hi ⟩
      step as ⟨ i1, hi1 ⟩
      step as ⟨ wuv, hwuv ⟩
      have hx : w.val[u.val * n.val + v.val]? = some wuv := by
        rw [List.getElem?_eq_getElem (by scalar_tac)]; simp [hwuv, hi1, hi]
      have hE := edgeW_eq (by scalar_tac) (by scalar_tac) hx
      have hrv := h4 v.val le_rfl
      split
      · rename_i hne
        have hne' : wuv.val ≠ 2 ^ 64 - 1 := by
          intro h; simp only [bne_iff_ne, ne_eq] at hne; apply hne
          exact UScalar.eq_of_val_eq (by rw [inf_val]; exact h)
        rw [if_neg hne'] at hE
        step as ⟨ b, hbv ⟩
        have hbi : dn done.val v.val = b := by rw [dn_eq (by scalar_tac), hbv]
        split
        · rename_i hbt
          step as ⟨ v1, hv1 ⟩
          obtain ⟨hA, hB⟩ := relax_step_inv (d1 := dist.val) (v := v.val)
            ⟨fun _ => hrv, fun h => by rw [hbi, hbt] at h; simp at h⟩ (fun _ _ => rfl) h3 h4
          refine ⟨by scalar_tac, h2, by rw [hv1]; exact hA, by rw [hv1]; exact hB, by scalar_tac⟩
        · rename_i hbf
          have hdnf : dn done.val v.val = false := by rw [hbi]; simpa using hbf
          have hlt := hof v.val wuv.val hdnf hE
          step as ⟨ nd, hnd ⟩
          step as ⟨ dvv, hdvv ⟩
          have hdvv' : dv dist.val v.val = dvv.val := by rw [dv_eq (by scalar_tac), hdvv]
          split
          · rename_i hlt2
            step as ⟨ res, hres, hback ⟩
            obtain ⟨o, back⟩ := res
            simp only at hback
            subst hback
            step as ⟨ v1, hv1 ⟩
            have hset : ∀ x, dv (dist.set v nd).val x =
                if v.val = x then nd.val else dv dist.val x := by
              intro x; rw [alloc.vec.Vec.set_val_eq]; exact dv_set nd (by scalar_tac) x
            obtain ⟨hA, hB⟩ := relax_step_inv (d1 := (dist.set v nd).val) (v := v.val)
              ⟨fun h => by rw [hdnf] at h; simp at h,
               fun _ => Or.inr ⟨wuv.val, hE, by rw [hset]; simp [hnd],
                 by rw [← hrv, hdvv']; scalar_tac⟩⟩
              (fun x hx => by rw [hset]; simp [Ne.symm hx]) h3 h4
            refine ⟨by scalar_tac, by simp [h2], by rw [hv1]; exact hA, by rw [hv1]; exact hB,
              by scalar_tac⟩
          · rename_i hge
            step as ⟨ v1, hv1 ⟩
            obtain ⟨hA, hB⟩ := relax_step_inv (d1 := dist.val) (v := v.val)
              ⟨fun _ => hrv, fun _ => Or.inl ⟨hrv, fun c hc => by
                rw [hE] at hc; simp at hc; subst hc; rw [← hrv, hdvv']; scalar_tac⟩⟩
              (fun _ _ => rfl) h3 h4
            refine ⟨by scalar_tac, h2, by rw [hv1]; exact hA, by rw [hv1]; exact hB, by scalar_tac⟩
      · rename_i heq
        have : wuv.val = 2 ^ 64 - 1 := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq; rw [heq, inf_val]
        simp only [this, ↓reduceIte] at hE
        step as ⟨ v1, hv1 ⟩
        obtain ⟨hA, hB⟩ := relax_step_inv (d1 := dist.val) (v := v.val)
          ⟨fun _ => hrv, fun _ => Or.inl ⟨hrv, fun c hc => by rw [hE] at hc; simp at hc⟩⟩
          (fun _ _ => rfl) h3 h4
        refine ⟨by scalar_tac, h2, by rw [hv1]; exact hA, by rw [hv1]; exact hB, by scalar_tac⟩
    · simp only [WP.spec_ok]
      refine ⟨h2, fun x hx => h3 x (by scalar_tac)⟩
  · exact ⟨hv, hd, hpre, hrest⟩

/-! ### Outer loop: invariant and its (pure) maintenance -/

section Outer
variable {w : Slice U64} {n src : ℕ}

/-- outer-loop invariant (`n`, `src` as naturals) -/
structure OInv (w : Slice U64) (n src : ℕ) (d : List U64) (b : List Bool) (round : ℕ) : Prop where
  len_d : d.length = n
  len_b : b.length = n
  round_le : round ≤ n
  src0 : dv d src = 0
  wit : ∀ x < n, dv d x ≠ INFN →
    ∃ p, Walk w n src x p (dv d x) ∧ p.Nodup ∧ ∀ y ∈ p, y ≠ x → dn b y = true
  minimal : ∀ x < n, dn b x = true → dv d x ≠ INFN ∧ ∀ p L, Walk w n src x p L → dv d x ≤ L
  relaxed : ∀ z < n, dn b z = true → ∀ x c, dn b x = false → edgeW w n z x = some c →
    dv d x ≤ dv d z + c
  count : b.count true = round ∨ (round = n ∧ ∀ x < n, dn b x = false → dv d x = INFN)

/-- first not-done node on a walk ending in a not-done node -/
theorem walk_cut {b : List Bool} {s t : ℕ} {p : List ℕ} {L : ℕ} (h : Walk w n s t p L)
    (ht : dn b t = false) :
    ∃ y, dn b y = false ∧ y < n ∧ (y = s ∨ ∃ z c Lz pz, dn b z = true ∧
      Walk w n s z pz Lz ∧ edgeW w n z y = some c ∧ Lz + c ≤ L) := by
  induction h with
  | single hs => exact ⟨s, ht, hs, Or.inl rfl⟩
  | @snoc u v p L c hw he ih =>
    cases hu : dn b u with
    | false =>
      obtain ⟨y, h1, h2, h3⟩ := ih hu
      refine ⟨y, h1, h2, h3.imp_right ?_⟩
      rintro ⟨z, c', Lz, pz, h4, h5, h6, h7⟩
      exact ⟨z, c', Lz, pz, h4, h5, h6, by omega⟩
    | true =>
      exact ⟨v, ht, (edgeW_lt he).2, Or.inr ⟨u, c, L, p, hu, hw, he, le_rfl⟩⟩

/-- extending a witness walk (all inner nodes done) by an edge to a not-done node keeps it simple -/
theorem wit_extend {b : List Bool} {s z x c : ℕ} {p : List ℕ} {L : ℕ} (hw : Walk w n s z p L)
    (hnd : p.Nodup) (hdone : ∀ y ∈ p, y ≠ z → dn b y = true) (hz : dn b z = true)
    (hx : dn b x = false) (he : edgeW w n z x = some c) :
    Walk w n s x (p ++ [x]) (L + c) ∧ (p ++ [x]).Nodup := by
  refine ⟨Walk.snoc hw he, ?_⟩
  rw [List.nodup_append]; refine ⟨hnd, by simp, ?_⟩
  intro a ha b' hb; simp at hb; subst hb; rintro rfl
  by_cases haz : a = z
  · subst haz; rw [hz] at hx; simp at hx
  · rw [hdone a ha haz] at hx; simp at hx

theorem OInv.allinf {d : List U64} {b : List Bool} {r : ℕ} (I : OInv w n src d b r) (hr : n ≤ r) :
    ∀ x < n, dn b x = false → dv d x = INFN := by
  rcases I.count with hc | ⟨-, h⟩
  · intro x hx hdx
    have hall : b.count true = b.length := by rw [hc, I.len_b]; have := I.round_le; omega
    rw [List.count_eq_length] at hall
    have : b[x]'(by rw [I.len_b]; exact hx) ∈ b := List.getElem_mem _
    have := hall _ this
    rw [dn_eq (by rw [I.len_b]; exact hx)] at hdx
    simp_all
  · exact h

theorem OInv.final {d : List U64} {b : List Bool} {r : ℕ} (I : OInv w n src d b r) (hr : n ≤ r)
    (hspb : SimplePathsBounded w n) (t : ℕ) (ht : t < n) :
    (Reachable w n src t → MinPathLength w n src t (dv d t)) ∧
    (¬ Reachable w n src t → dv d t = INFN) := by
  rw [spb_iff] at hspb
  have allinf := I.allinf hr
  constructor
  · intro hreach
    obtain ⟨p, L, hp⟩ := reachable_iff.1 hreach
    have hdt : dn b t = true := by
      by_contra hdt
      simp only [Bool.not_eq_true] at hdt
      obtain ⟨y, hy1, hy2, hy3⟩ := walk_cut hp hdt
      have hyinf := allinf y hy2 hy1
      rcases hy3 with rfl | ⟨z, c, Lz, pz, hz, hwz, he, -⟩
      · rw [I.src0] at hyinf; simp at hyinf
      · have hzn := (edgeW_lt he).1
        obtain ⟨q, hq, hqnd, hqd⟩ := I.wit z hzn (I.minimal z hzn hz).1
        obtain ⟨hq', hqnd'⟩ := wit_extend hq hqnd hqd hz hy1 he
        have h1 := hspb _ _ _ _ hq' hqnd'
        have h2 := I.relaxed z hzn hz y c hy1 he
        omega
    obtain ⟨hne, hmin⟩ := I.minimal t ht hdt
    obtain ⟨q, hq, -, -⟩ := I.wit t ht hne
    exact minPath_iff.2 ⟨⟨q, hq⟩, hmin⟩
  · intro hnr
    by_contra hne
    obtain ⟨q, hq, -, -⟩ := I.wit t ht hne
    exact hnr (reachable_iff.2 ⟨q, _, hq⟩)

theorem OInv.init (hsrc : src < n) :
    OInv w n src ((List.replicate n INF).set src 0#u64) (List.replicate n false) 0 := by
  have hset := fun j => dv_set (d := List.replicate n INF) 0#u64 (by simpa using hsrc) j
  have hrep : ∀ j, j < n → dv (List.replicate n INF) j = INFN := by
    intro j hj; rw [dv_eq (by simpa using hj)]; simp [inf_val]
  have hdn : ∀ j, dn (List.replicate n false) j = false := by
    intro j; simp [dn, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  refine ⟨by simp, by simp, by omega, by rw [hset]; simp, ?_, ?_, ?_, ?_⟩
  · intro x hx hne
    rw [hset] at hne ⊢
    by_cases hxs : src = x
    · subst hxs; simp only [↓reduceIte]
      refine ⟨[src], ?_, by simp, by simp⟩
      simpa using Walk.single (w := w) (n := n) hsrc
    · simp only [hxs, ↓reduceIte] at hne; exact (hne (hrep x hx)).elim
  · intro x _ h; simp [hdn] at h
  · intro z _ h; simp [hdn] at h
  · left; rw [List.count_replicate]; simp

theorem OInv.no_cand {d : List U64} {b : List Bool} {r : ℕ} (I : OInv w n src d b r)
    (h : ∀ x < n, dn b x = false → INFN ≤ dv d x) : OInv w n src d b n :=
  { I with
    round_le := le_rfl
    count := Or.inr ⟨rfl, fun x hx hdx => le_antisymm (dv_le _ _) (h x hx hdx)⟩ }

/-- the candidate `u` together with the marked `done` -/
theorem OInv.no_overflow {d : List U64} {b : List Bool} {r u : ℕ} (I : OInv w n src d b r)
    (hspb : SimplePathsBounded w n) (hu : u < n) (hbest : dv d u < INFN) :
    ∀ x c, dn (b.set u true) x = false → edgeW w n u x = some c → dv d u + c < INFN := by
  intro x c hx he
  rw [spb_iff] at hspb
  have hub : u < b.length := by rw [I.len_b]; exact hu
  obtain ⟨q, hq, hqnd, hqd⟩ := I.wit u hu (by omega)
  have hqd' : ∀ y ∈ q, y ≠ u → dn (b.set u true) y = true := by
    intro y hy hyu; rw [dn_set _ hub, if_neg (Ne.symm hyu)]; exact hqd y hy hyu
  have hz : dn (b.set u true) u = true := by rw [dn_set _ hub]; simp
  obtain ⟨hq', hqnd'⟩ := wit_extend hq hqnd hqd' hz hx he
  exact hspb _ _ _ _ hq' hqnd'

theorem OInv.step {d d' : List U64} {b : List Bool} {r u : ℕ} (I : OInv w n src d b r)
    (hsrc : src < n) (hr : r < n) (hu : u < n) (hud : dn b u = false) (hbest : dv d u < INFN)
    (hmin : ∀ x < n, dn b x = false → dv d u ≤ dv d x)
    (hlen : d'.length = n)
    (hrel : ∀ x < n, RelaxPost w n u (dv d u) (b.set u true) d d' x) :
    OInv w n src d' (b.set u true) (r + 1) := by
  have hub : u < b.length := by rw [I.len_b]; exact hu
  have hdn := fun j => dn_set (b := b) true hub j
  have hmono : ∀ y, dn b y = true → dn (b.set u true) y = true := by
    intro y hy; rw [hdn]; split <;> simp_all
  have hle : ∀ x < n, dv d' x ≤ dv d x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hrel x hx
    cases hbx : dn (b.set u true) x with
    | true => rw [h1 hbx]
    | false =>
      rcases h2 hbx with ⟨h, -⟩ | ⟨c, -, h, h'⟩
      · rw [h]
      · omega
  have hsame : ∀ x < n, dn (b.set u true) x = true → dv d' x = dv d x :=
    fun x hx h => (hrel x hx).1 h
  refine ⟨hlen, by simp [I.len_b], by omega, ?_, ?_, ?_, ?_, ?_⟩
  · have := hle src hsrc; rw [I.src0] at this; omega
  · -- witnesses
    intro x hx hne
    cases hbx : dn (b.set u true) x with
    | true =>
      rw [hsame x hx hbx] at hne ⊢
      obtain ⟨q, hq, hqnd, hqd⟩ := I.wit x hx hne
      exact ⟨q, hq, hqnd, fun y hy hyx => hmono y (hqd y hy hyx)⟩
    | false =>
      rcases (hrel x hx).2 hbx with ⟨h, -⟩ | ⟨c, he, h, -⟩
      · rw [h] at hne ⊢
        obtain ⟨q, hq, hqnd, hqd⟩ := I.wit x hx hne
        exact ⟨q, hq, hqnd, fun y hy hyx => hmono y (hqd y hy hyx)⟩
      · rw [h]
        obtain ⟨q, hq, hqnd, hqd⟩ := I.wit u hu (by omega)
        have hqd' : ∀ y ∈ q, y ≠ u → dn (b.set u true) y = true :=
          fun y hy hyu => hmono y (hqd y hy hyu)
        have hz : dn (b.set u true) u = true := by rw [hdn]; simp
        obtain ⟨hq', hqnd'⟩ := wit_extend hq hqnd hqd' hz hbx he
        refine ⟨_, hq', hqnd', fun y hy hyx => ?_⟩
        simp at hy
        rcases hy with hy | rfl
        · by_cases hyu : y = u
          · subst hyu; exact hz
          · exact hqd' y hy hyu
        · exact (hyx rfl).elim
  · -- minimality of done nodes
    intro x hx hbx
    rw [hsame x hx hbx]
    by_cases hxu : x = u
    · subst hxu
      refine ⟨by omega, fun p L hp => ?_⟩
      obtain ⟨y, hy1, hy2, hy3⟩ := walk_cut hp hud
      have := hmin y hy2 hy1
      rcases hy3 with rfl | ⟨z, c, Lz, pz, hz, hwz, he, hL⟩
      · rw [I.src0] at this; omega
      · have hzn := (edgeW_lt he).1
        have h1 := I.relaxed z hzn hz y c hy1 he
        have h2 := (I.minimal z hzn hz).2 pz Lz hwz
        omega
    · have hbx' : dn b x = true := by rw [hdn, if_neg (Ne.symm hxu)] at hbx; exact hbx
      exact I.minimal x hx hbx'
  · -- relaxed edges
    intro z hz hbz x c hbx he
    rw [hsame z hz hbz]
    have hxu : x ≠ u := by rintro rfl; rw [hdn] at hbx; simp at hbx
    have hbx' : dn b x = false := by rw [hdn, if_neg (Ne.symm hxu)] at hbx; exact hbx
    have hxn := (edgeW_lt he).2
    by_cases hzu : z = u
    · subst hzu
      rcases (hrel x hxn).2 hbx with ⟨h, h'⟩ | ⟨c', he', h, -⟩
      · rw [h]; exact h' c he
      · rw [he] at he'; simp at he'; subst he'; omega
    · have hbz' : dn b z = true := by rw [hdn, if_neg (Ne.symm hzu)] at hbz; exact hbz
      have := I.relaxed z hz hbz' x c hbx' he
      have := hle x hxn
      omega
  · -- count
    left
    rcases I.count with hc | ⟨hc, -⟩
    · rw [List.count_set hub]
      have : b[u] = false := by rw [← dn_eq hub]; exact hud
      simp [this, hc]
    · omega

end Outer

/-- the full post-condition of `dijkstra` -/
def DPost (w : Slice U64) (n src : ℕ) (d : List U64) : Prop :=
  d.length = n ∧ ∀ t < n,
    (Reachable w n src t → MinPathLength w n src t (dv d t)) ∧
    (¬ Reachable w n src t → dv d t = 2 ^ 64 - 1)

theorem outer_spec (w : Slice U64) (n src : Usize) (dist : alloc.vec.Vec U64)
    (done : alloc.vec.Vec Bool) (round : Usize)
    (hw : w.val.length = n.val * n.val) (hsrc : src.val < n.val)
    (hspb : SimplePathsBounded w n.val)
    (I : OInv w n.val src.val dist.val done.val round.val) :
    dijkstra_loop1 w n dist done round ⦃ d => DPost w n.val src.val d.val ⦄ := by
  unfold dijkstra_loop1
  apply loop.spec_decr_nat
    (measure := fun (s : alloc.vec.Vec U64 × alloc.vec.Vec Bool × Usize) => n.val - s.2.2.val)
    (inv := fun s => OInv w n.val src.val s.1.val s.2.1.val s.2.2.val)
  · rintro ⟨dist, done, round⟩ I
    simp only at I
    simp only [dijkstra_loop1.body]
    split
    · rename_i hr
      step with select_spec n dist done n INF 0#usize I.len_d I.len_b (by simp)
        (Or.inl ⟨rfl, inf_val⟩) (by simp) as ⟨ u, best, hsel, hmin ⟩
      split
      · rename_i hun
        simp only [WP.spec_ok]
        refine ⟨I.no_cand (fun x hx hdx => ?_), by scalar_tac⟩
        rcases hsel with ⟨_, hb⟩ | ⟨hu, -⟩
        · have := hmin x hx hdx; omega
        · rw [hun] at hu; omega
      · rename_i hun
        obtain ⟨hu, hud, hbest, hblt⟩ := hsel.resolve_left (fun h => hun h.1)
        have : u.val < done.val.length := by rw [I.len_b]; exact hu
        step as ⟨ o, back, hold, hback ⟩
        subst hback
        have hbl : (done.set u true).val = done.val.set u.val true := alloc.vec.Vec.set_val_eq _ _ _
        refine WP.spec_bind (relax_spec w n (done.set u true) u best dist dist 0#usize hw hu
          I.len_d (by simp [I.len_b]) (by simp) ?_ (by simp) (fun _ _ => rfl)) ?_
        · intro x c hx he
          rw [hbest]
          exact I.no_overflow hspb hu (by omega) x c (by rw [← hbl]; exact hx) he
        · rintro d' ⟨hlen, hrel⟩
          step as ⟨ round1, hr1 ⟩
          refine ⟨?_, by scalar_tac⟩
          rw [hr1, hbl]
          refine I.step hsrc (by scalar_tac) hu hud (by omega)
            (fun x hx hdx => by rw [← hbest]; exact hmin x hx hdx) hlen ?_
          rw [← hbest, ← hbl]; exact hrel
    · simp only [WP.spec_ok]
      exact ⟨I.len_d, fun t ht => I.final (by scalar_tac) hspb t ht⟩
  · exact I

theorem dijkstra_spec (w : Slice U64) (n src : Usize) (hlen : LenOk w n) (hsrc : SrcOk n src)
    (hspb : SimplePathsBounded w n.val) :
    dijkstra.dijkstra w n src ⦃ d => DPost w n.val src.val d.val ⦄ := by
  unfold dijkstra.dijkstra
  apply WP.spec_bind (init_spec n (alloc.vec.Vec.new U64) (alloc.vec.Vec.new Bool) 0#usize
    (by simp) (by simp) (by simp))
  rintro ⟨dist, done⟩ ⟨hd, hb⟩
  have hs : src.val < dist.val.length := by rw [hd]; simpa [SrcOk] using hsrc
  step as ⟨ o, back, hold, hback ⟩
  subst hback
  apply outer_spec w n src _ _ _ hlen hsrc hspb
  have := OInv.init (w := w) (n := n.val) hsrc
  rw [alloc.vec.Vec.set_val_eq, hd, hb]
  simpa using this

end Algo

/-! ## Main obligations -/

theorem dv_of_getElem? {d : List U64} {t : ℕ} {x : U64} (h : d[t]? = some x) : dv d t = x.val := by
  simp [dv, List.getD_eq_getElem?_getD, h]

theorem R14_proof : R14 := fun w n src hl hs hb =>
  WP.spec_mono (dijkstra_spec w n src hl hs hb) (fun _ h => h.1)

theorem R18_proof : R18 := fun w n src hl hs hb =>
  WP.spec_mono (dijkstra_spec w n src hl hs hb) (fun _ _ => trivial)

theorem R16_proof : R16 := fun w n src hl hs hb =>
  WP.spec_mono (dijkstra_spec w n src hl hs hb) (fun _ h t x ht hx hr => by
    have := (h.2 t ht).1 hr; rwa [dv_of_getElem? hx] at this)

theorem R17_proof : R17 := fun w n src hl hs hb =>
  WP.spec_mono (dijkstra_spec w n src hl hs hb) (fun _ h t x ht hx hr => by
    have := (h.2 t ht).2 hr; rwa [dv_of_getElem? hx] at this)

/-! ### R6: self-loops do not matter -/

section SelfLoops
variable {w w' : Slice U64} {n : ℕ}

theorem edgeW_same (h : SameExceptSelfLoops w w' n) {i j : ℕ} (hij : i ≠ j) :
    edgeW w n i j = edgeW w' n i j := by
  unfold edgeW
  by_cases hin : i < n ∧ j < n
  · simp only [hin, and_self, ↓reduceIte, h i hin.1 j hin.2 hij]
  · simp only [hin, ↓reduceIte]

theorem Walk.transfer (h : SameExceptSelfLoops w w' n) {s t : ℕ} {p : List ℕ} {L : ℕ}
    (hw : Walk w n s t p L) (hnd : p.Nodup) : Walk w' n s t p L := by
  induction hw with
  | single hs => exact Walk.single hs
  | @snoc u v p L c hw he ih =>
    rw [List.nodup_append] at hnd
    have hu : u ∈ p := List.mem_of_getLast? hw.props.2.1
    have huv : u ≠ v := hnd.2.2 u hu v (by simp)
    exact Walk.snoc (ih hnd.1) (by rw [← edgeW_same h huv]; exact he)

theorem same_symm (h : SameExceptSelfLoops w w' n) : SameExceptSelfLoops w' w n :=
  fun i hi j hj hij => (h i hi j hj hij).symm

theorem reachable_transfer (h : SameExceptSelfLoops w w' n) {s t : ℕ}
    (hr : Reachable w n s t) : Reachable w' n s t := by
  obtain ⟨p, L, hp⟩ := reachable_iff.1 hr
  obtain ⟨q, L', hq, hnd, -⟩ := hp.simple
  exact reachable_iff.2 ⟨q, L', hq.transfer h hnd⟩

theorem minPath_transfer (h : SameExceptSelfLoops w w' n) {s t L : ℕ}
    (hm : MinPathLength w n s t L) : MinPathLength w' n s t L := by
  rw [minPath_iff] at hm ⊢
  obtain ⟨⟨p, hp⟩, hmin⟩ := hm
  obtain ⟨q, L', hq, hnd, hle⟩ := hp.simple
  have : L' = L := le_antisymm hle (hmin q L' hq)
  subst this
  refine ⟨⟨q, hq.transfer h hnd⟩, fun p' L'' hp' => ?_⟩
  obtain ⟨q', L3, hq', hnd', hle'⟩ := hp'.simple
  have := hmin q' L3 (hq'.transfer (same_symm h) hnd')
  omega

theorem minPath_unique {s t L1 L2 : ℕ} (h1 : MinPathLength w n s t L1)
    (h2 : MinPathLength w n s t L2) : L1 = L2 := by
  rw [minPath_iff] at h1 h2
  obtain ⟨⟨p1, hp1⟩, hm1⟩ := h1
  obtain ⟨⟨p2, hp2⟩, hm2⟩ := h2
  exact le_antisymm (hm1 p2 L2 hp2) (hm2 p1 L1 hp1)

end SelfLoops

theorem R6_proof : R6 := by
  intro w w' n src hl hl' hs hb hb' hsame
  refine WP.spec_mono (dijkstra_spec w n src hl hs hb) (fun d hd => ?_)
  refine WP.spec_mono (dijkstra_spec w' n src hl' hs hb') (fun d' hd' => ?_)
  have hdv : ∀ t < n.val, dv d.val t = dv d'.val t := by
    intro t ht
    by_cases hr : Reachable w n.val src.val t
    · have h1 := minPath_transfer hsame ((hd.2 t ht).1 hr)
      have h2 := (hd'.2 t ht).1 (reachable_transfer hsame hr)
      exact minPath_unique h1 h2
    · have hr' : ¬ Reachable w' n.val src.val t :=
        fun h => hr (reachable_transfer (same_symm hsame) h)
      rw [(hd.2 t ht).2 hr, (hd'.2 t ht).2 hr']
  apply List.ext_getElem (by rw [hd.1, hd'.1])
  intro i h1 h2
  apply UScalar.eq_of_val_eq
  rw [← dv_eq h1, ← dv_eq h2]
  exact hdv i (by rw [← hd.1]; exact h1)

end Spec.DijkstraPrecise

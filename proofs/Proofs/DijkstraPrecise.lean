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

end Spec.DijkstraPrecise

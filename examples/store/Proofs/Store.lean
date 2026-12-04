import Spec.Store
/-! Proofs for `Spec.Store` (code: `ts/store`, extracted by pdd-ts to `Gen.TS.Store`). -/

namespace Proofs.Store
open PDD PDD.DB ts.store Spec.Store

/-! ## Bridges: the code filters with `==`, PDD.DB with `decide (=)` -/

theorem beq_dec (a b : String) : (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]

theorem ownedBy_eq {α : Type} (owner : α → String) (u : String) (t : List α) :
    ownedBy owner u t = t.filter (fun r => owner r == u) := by
  simp only [ownedBy, beq_dec]

theorem ownedBy_nil_of {α : Type} (owner : α → String) {u v : String} (hv : v ≠ u) (t : List α)
    (h : ∀ r ∈ t, owner r = u) : ownedBy owner v t = [] := by
  rw [ownedBy, List.filter_eq_nil_iff]
  intro r hr; simp [h r hr, Ne.symm hv]

theorem db_eq {a b : Db} (h1 : a.items = b.items) (h2 : a.accounts = b.accounts) (h3 : a.txns = b.txns) :
    a = b := by
  cases a; cases b; simp_all

/-! ## Read isolation (R5) and secrets (R7) -/

theorem listItems_restrict (db : Db) (u : String) : listItems (restrict u db) u = listItems db u := by
  simp only [listItems, restrict, ownedBy_eq, List.filter_filter, Bool.and_self]

theorem listAccounts_restrict (db : Db) (u : String) : listAccounts (restrict u db) u = listAccounts db u := by
  simp only [listAccounts, restrict, ownedBy_eq, List.filter_filter, Bool.and_self]

theorem listTxns_restrict (db : Db) (u : String) : listTxns (restrict u db) u = listTxns db u := by
  simp only [listTxns, restrict, ownedBy_eq, List.filter_filter, Bool.and_self]

theorem _root_.Spec.Store.R5_proof : Spec.Store.R5 :=
  ⟨fun u db => listItems_restrict db u, fun u db => listAccounts_restrict db u,
   fun u db => listTxns_restrict db u,
   fun u db => by simp only [netWorth, listAccounts_restrict]⟩

theorem _root_.Spec.Store.R7_proof : Spec.Store.R7 := by
  intro db u
  refine ⟨?_, rfl, rfl, rfl⟩
  simp only [listItems, scrub, List.filter_map, List.map_map]
  rfl

/-! ## Simple guards (R4, R8, R9) -/

theorem _root_.Spec.Store.R4_proof : Spec.Store.R4 := by
  intro db u i tok ⟨x, hx, hid⟩
  have : db.items.any (fun j => j.id == i) = true := List.any_eq_true.mpr ⟨x, hx, by simp [hid]⟩
  simp [linkItem, this]

theorem _root_.Spec.Store.R8_proof : Spec.Store.R8 := by
  intro db u i
  simp only [unlinkItem, List.mem_filter, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨?_, ?_, ?_⟩ <;> rintro x ⟨-, h⟩ ⟨h1, h2⟩ <;> rcases h with h | h <;> contradiction

theorem ownsItem_iff (db : Db) (u i : String) :
    ownsItem db u i = true ↔ ∃ x ∈ db.items, x.id = i ∧ x.userId = u := by
  simp [ownsItem, List.any_eq_true]

theorem active_iff (db : Db) (u i : String) :
    db.items.any (fun x => x.id == i && x.userId == u && x.status == ItemStatus.active) = true ↔
      ∃ x ∈ db.items, x.id = i ∧ x.userId = u ∧ x.status = .active := by
  simp [List.any_eq_true, and_assoc]

theorem _root_.Spec.Store.R9_proof : Spec.Store.R9 := by
  intro db u i cur fresh txs removed
  constructor
  · intro h
    have : ownsItem db u i = false := by
      rw [← Bool.not_eq_true, ownsItem_iff]; exact h
    simp [putAccounts, this]
  · intro h
    have : db.items.any (fun x => x.id == i && x.userId == u && x.status == ItemStatus.active) = false := by
      rw [← Bool.not_eq_true, active_iff]; exact h
    simp only [syncTxns, this, Bool.not_false, if_true]

/-! ## Write isolation (R6a–R6e) -/

theorem _root_.Spec.Store.R6a_proof : Spec.Store.R6a := by
  intro i tok u v db hv
  dsimp only
  unfold linkItem
  split
  · rfl
  · simp only [restrict]
    rw [ownedBy_append_other Item.userId hv _ _ (by simp)]

theorem _root_.Spec.Store.R6b_proof : Spec.Store.R6b := by
  intro i u v db hv
  simp only [unlinkItem, restrict]
  rw [ownedBy_filter_other Item.userId hv _ _ (fun r _ h => by simp [h]),
    ownedBy_filter_other AccountRow.userId hv _ _ (fun r _ h => by simp [h]),
    ownedBy_filter_other TxnRow.userId hv _ _ (fun r _ h => by simp [h])]

theorem _root_.Spec.Store.R6c_proof : Spec.Store.R6c := by
  intro i st u v db hv
  simp only [setItemStatus, restrict]
  rw [ownedBy_map_other Item.userId hv _ _ (fun r _ h => by simp [h])
    (fun r _ => by split <;> rfl)]

theorem _root_.Spec.Store.R6d_proof : Spec.Store.R6d := by
  intro i fresh u v db hv
  dsimp only
  unfold putAccounts
  split
  · rfl
  · simp only [restrict]
    rw [ownedBy_append, ownedBy_filter_other AccountRow.userId hv _ _ (fun r _ h => by simp [h]),
      ownedBy_nil_of AccountRow.userId hv (List.map _ fresh) (by simp), List.append_nil]

theorem _root_.Spec.Store.R6e_proof : Spec.Store.R6e := by
  intro i cur txs removed u v db hv
  dsimp only
  unfold syncTxns
  split
  · rfl
  · simp only [restrict]
    rw [ownedBy_map_other Item.userId hv _ _ (fun r _ h => by simp [h]) (fun r _ => by split <;> rfl),
      ownedBy_append, ownedBy_filter_other TxnRow.userId hv _ _ (fun r _ h => by simp [h]),
      ownedBy_nil_of TxnRow.userId hv (List.filter _ (List.map _ txs)) (fun r hr => by
        simp only [List.mem_filter, List.mem_map] at hr
        obtain ⟨⟨t, _, rfl⟩, _⟩ := hr; rfl), List.append_nil]

/-! ## Integrity (R3a–R3e) -/

theorem rowOk_mono {items items' : List Item} {u i : String} (h : RowOk items u i)
    (hsub : ∀ x ∈ items, x ∈ items') : RowOk items' u i := by
  obtain ⟨x, hx, h1, h2⟩ := h; exact ⟨x, hsub x hx, h1, h2⟩

/-- Mapping items with a function that keeps ids and owners keeps every row's witness. -/
theorem rowOk_map {items : List Item} {f : Item → Item} (hf : ∀ x, (f x).id = x.id ∧ (f x).userId = x.userId)
    {u i : String} (h : RowOk items u i) : RowOk (items.map f) u i := by
  obtain ⟨x, hx, h1, h2⟩ := h
  exact ⟨f x, List.mem_map_of_mem hx, (hf x).1.trans h1, (hf x).2.trans h2⟩

theorem ids_map {items : List Item} {f : Item → Item} (hf : ∀ x, (f x).id = x.id) :
    (items.map f).map Item.id = items.map Item.id := by
  simp [List.map_map, Function.comp_def, hf]

theorem _root_.Spec.Store.R3a_proof : Spec.Store.R3a := by
  intro u i tok db ⟨hk, ha, ht⟩
  dsimp only
  unfold linkItem
  split
  · exact ⟨hk, ha, ht⟩
  · next hnew =>
    have hsub : ∀ x ∈ db.items, ∀ y : Item, x ∈ db.items ++ [y] := fun x hx _ => List.mem_append_left _ hx
    replace hsub := fun x hx => hsub x hx ({ id := i, userId := u, accessToken := tok, status := ItemStatus.active, cursor := "" } : Item)
    refine ⟨?_, fun a h => rowOk_mono (ha a h) hsub, fun t h => rowOk_mono (ht t h) hsub⟩
    simp only [KeysUnique, List.map_append, List.map_cons, List.map_nil]
    apply List.Nodup.append hk (List.nodup_singleton _)
    intro x hx hy
    simp only [List.mem_singleton] at hy
    subst hy
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hnew (List.any_eq_true.mpr ⟨y, hy, by simp⟩)

theorem _root_.Spec.Store.R3b_proof : Spec.Store.R3b := by
  intro u i db ⟨hk, ha, ht⟩
  -- a surviving row's item survives too: deleting it would have deleted the row
  have keep : ∀ (ru ri : String), RowOk db.items ru ri → ¬ (ri = i ∧ ru = u) →
      RowOk (db.items.filter fun x => !((x.id == i) && (x.userId == u))) ru ri := by
    rintro ru ri ⟨x, hx, h1, h2⟩ hn
    refine ⟨x, List.mem_filter.mpr ⟨hx, ?_⟩, h1, h2⟩
    subst h1; subst h2
    rw [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
    by_cases hi : x.id = i
    · exact Or.inr fun hu => hn ⟨hi, hu⟩
    · exact Or.inl hi
  refine ⟨?_, ?_, ?_⟩
  · exact hk.sublist ((List.filter_sublist).map _)
  · intro a h
    simp only [unlinkItem, List.mem_filter, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h
    exact keep _ _ (ha a h.1) (by rintro ⟨h1, h2⟩; rcases h.2 with h | h <;> contradiction)
  · intro t h
    simp only [unlinkItem, List.mem_filter, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h
    exact keep _ _ (ht t h.1) (by rintro ⟨h1, h2⟩; rcases h.2 with h | h <;> contradiction)

theorem _root_.Spec.Store.R3c_proof : Spec.Store.R3c := by
  intro u i st db ⟨hk, ha, ht⟩
  have hf : ∀ x : Item, ((fun j => if (j.id == i && j.userId == u) = true then { j with status := st } else j) x).id = x.id ∧
      ((fun j => if (j.id == i && j.userId == u) = true then { j with status := st } else j) x).userId = x.userId := by
    intro x; dsimp only; split <;> exact ⟨rfl, rfl⟩
  refine ⟨?_, fun a h => rowOk_map hf (ha a h), fun t h => rowOk_map hf (ht t h)⟩
  simp only [setItemStatus, KeysUnique]
  rw [ids_map (fun x => (hf x).1)]; exact hk

theorem _root_.Spec.Store.R3d_proof : Spec.Store.R3d := by
  intro u i fresh db ⟨hk, ha, ht⟩
  dsimp only
  unfold putAccounts
  split
  · exact ⟨hk, ha, ht⟩
  · next hown =>
    have hown' : ownsItem db u i = true := by simpa using hown
    obtain ⟨x, hx, h1, h2⟩ := (ownsItem_iff db u i).mp hown'
    refine ⟨hk, ?_, ht⟩
    intro a h
    rcases List.mem_append.mp h with h | h
    · exact ha a (List.mem_filter.mp h).1
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
      exact ⟨x, hx, h1, h2⟩

theorem _root_.Spec.Store.R3e_proof : Spec.Store.R3e := by
  intro u i cur txs removed db ⟨hk, ha, ht⟩
  dsimp only
  unfold syncTxns
  split
  · exact ⟨hk, ha, ht⟩
  · next hact =>
    have hact' : db.items.any (fun x => x.id == i && x.userId == u && x.status == ItemStatus.active) = true := by
      simpa using hact
    obtain ⟨x, hx, h1, h2, _⟩ := (active_iff db u i).mp hact'
    have hf : ∀ y : Item, ((fun j => if (j.id == i && j.userId == u) = true then { j with cursor := cur } else j) y).id = y.id ∧
        ((fun j => if (j.id == i && j.userId == u) = true then { j with cursor := cur } else j) y).userId = y.userId := by
      intro y; dsimp only; split <;> exact ⟨rfl, rfl⟩
    refine ⟨?_, fun a h => rowOk_map hf (ha a h), ?_⟩
    · simp only [KeysUnique]; rw [ids_map (fun y => (hf y).1)]; exact hk
    · intro t h
      rcases List.mem_append.mp h with h | h
      · exact rowOk_map hf (ht t (List.mem_filter.mp h).1)
      · obtain ⟨⟨b, _, rfl⟩, _⟩ := (by simpa only [List.mem_filter, List.mem_map] using h :
          (∃ b, b ∈ txs ∧ { b with userId := u, itemId := i } = t) ∧ _)
        exact rowOk_map hf ⟨x, hx, h1, h2⟩

end Proofs.Store

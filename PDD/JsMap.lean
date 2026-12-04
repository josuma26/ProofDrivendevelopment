import Mathlib.Data.List.Sort
import Mathlib.Data.List.Induction
/-!
# PDD.JsMap, PDD.JsSet — JavaScript `Map` / `Set` (primitive keys) as insertion-ordered lists

The meaning pdd-ts gives `Map<K, V>` and `Set<T>`: entries in insertion order; `set` on an existing
key replaces its value in place (the key keeps its position), on a new key appends; `delete`
removes; iteration, `keys()`, `values()`, `entries()` follow insertion order. Keys are compared with
`==` (pdd-ts only allows primitive and enum keys, where JS SameValueZero is value equality).
-/
namespace PDD

structure JsMap (κ ν : Type) where
  entries : List (κ × ν)
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace JsMap
variable {κ ν : Type} [BEq κ]

def empty : JsMap κ ν := ⟨[]⟩
def get? (m : JsMap κ ν) (k : κ) : Option ν := (m.entries.find? (·.1 == k)).map (·.2)
def has (m : JsMap κ ν) (k : κ) : Bool := m.entries.any (·.1 == k)
def set (m : JsMap κ ν) (k : κ) (v : ν) : JsMap κ ν :=
  if m.has k then ⟨m.entries.map fun e => if e.1 == k then (e.1, v) else e⟩ else ⟨m.entries ++ [(k, v)]⟩
def delete (m : JsMap κ ν) (k : κ) : JsMap κ ν := ⟨m.entries.filter fun e => !(e.1 == k)⟩
def keys (m : JsMap κ ν) : List κ := m.entries.map (·.1)
def values (m : JsMap κ ν) : List ν := m.entries.map (·.2)
def size (m : JsMap κ ν) : Int := m.entries.length
/-- `new Map(entries)`: later entries for the same key replace earlier ones, in place. -/
def ofList (xs : List (κ × ν)) : JsMap κ ν := xs.foldl (fun m e => m.set e.1 e.2) empty

@[simp] theorem get?_empty (k : κ) : (empty : JsMap κ ν).get? k = none := rfl
end JsMap

/-! ## Reasoning: keys stay distinct; copying a map gives it back -/
namespace JsMap
variable {κ ν : Type} [BEq κ] [LawfulBEq κ]

/-- Every key appears once (true of any map built by the operations above). -/
def KeysNodup (m : JsMap κ ν) : Prop := (m.entries.map (·.1)).Nodup

theorem has_iff (m : JsMap κ ν) (k : κ) : m.has k = true ↔ k ∈ m.entries.map (·.1) := by
  simp [has, List.any_eq_true]

theorem keys_set_of_has (m : JsMap κ ν) (k : κ) (v : ν) (h : m.has k = true) :
    (m.set k v).entries.map (·.1) = m.entries.map (·.1) := by
  simp only [set, h, ite_true, List.map_map]
  apply List.map_congr_left; intro e _
  by_cases he : e.1 == k <;> simp [he]

theorem keysNodup_set (m : JsMap κ ν) (k : κ) (v : ν) (h : m.KeysNodup) : (m.set k v).KeysNodup := by
  unfold KeysNodup
  by_cases hk : m.has k = true
  · rw [keys_set_of_has m k v hk]; exact h
  · have hk' : k ∉ m.entries.map (·.1) := fun hm => hk ((has_iff m k).mpr hm)
    simp only [set, hk, Bool.false_eq_true, ite_false, List.map_append, List.map_cons, List.map_nil]
    have hd : ∀ (a : κ) (x : ν), (a, x) ∈ m.entries → ¬a = k :=
      fun a x hx hak => hk' (hak ▸ List.mem_map.mpr ⟨(a, x), hx, rfl⟩)
    exact List.nodup_append.mpr ⟨h, List.nodup_singleton _, by simpa using hd⟩

theorem keysNodup_delete (m : JsMap κ ν) (k : κ) (h : m.KeysNodup) : (m.delete k).KeysNodup := by
  unfold KeysNodup delete
  exact (List.Sublist.map _ List.filter_sublist).nodup h

theorem keysNodup_empty : (empty : JsMap κ ν).KeysNodup := List.nodup_nil

/-- `new Map(m)` (copying a map's entries) gives the same map. -/
theorem ofList_entries (m : JsMap κ ν) (h : m.KeysNodup) : ofList m.entries = m := by
  obtain ⟨xs⟩ := m
  unfold KeysNodup at h
  simp only at h ⊢
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs e ih =>
    simp only [List.map_append, List.map_cons, List.map_nil] at h
    have hxs := (List.nodup_append.mp h).1
    have he : e.1 ∉ xs.map (·.1) := by
      intro hm; have := (List.nodup_append.mp h).2.2 e.1 hm e.1 (by simp); exact this rfl
    simp only [ofList, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih hxs]
    have hn : (JsMap.has ⟨xs⟩ e.1) = false := by
      cases hh : JsMap.has ⟨xs⟩ e.1
      · rfl
      · exact absurd ((has_iff _ _).mp hh) he
    simp [set, hn]
/-! ## Reading after writing; values are what the keys find -/

theorem get?_set (m : JsMap κ ν) (k : κ) (v : ν) (k' : κ) :
    (m.set k v).get? k' = if k == k' then some v else m.get? k' := by
  unfold set get?
  by_cases hk : m.has k = true
  · simp only [hk, ite_true, List.find?_map]
    have hp : ((fun e : κ × ν => e.1 == k') ∘ fun e => if e.1 == k then (e.1, v) else e) = (fun e => e.1 == k') := by
      funext e; by_cases he : e.1 == k <;> simp [he]
    rw [hp]
    by_cases hkk : k = k'
    · subst hkk
      simp only [beq_self_eq_true, ite_true]
      obtain ⟨e, he, hek⟩ := List.any_eq_true.mp hk
      cases hf : m.entries.find? (fun e => e.1 == k) with
      | none => exact absurd hek (by simpa using List.find?_eq_none.mp hf e he)
      | some e' =>
        have := List.find?_some hf
        simp [this]
    · have hb : (k == k') = false := by simpa using hkk
      simp only [hb, Bool.false_eq_true, ite_false]
      cases hf : m.entries.find? (fun e => e.1 == k') with
      | none => rfl
      | some e' =>
        have h1 := List.find?_some hf
        have : ¬ (e'.1 == k) = true := by
          simp at h1 ⊢; rw [h1]; exact Ne.symm hkk
        simp [this]
  · have hk' : ∀ e ∈ m.entries, ¬ e.1 = k := by
      intro e he hek; apply hk; exact List.any_eq_true.mpr ⟨e, he, by simp [hek]⟩
    simp only [hk, Bool.false_eq_true, ite_false, List.find?_append]
    by_cases hkk : k = k'
    · subst hkk
      simp only [beq_self_eq_true, ite_true]
      have : m.entries.find? (fun e => e.1 == k) = none := by
        rw [List.find?_eq_none]; intro e he; simpa using hk' e he
      simp [this]
    · have hb : (k == k') = false := by simpa using hkk
      simp only [hb, Bool.false_eq_true, ite_false]
      cases hf : m.entries.find? (fun e => e.1 == k') with
      | none => simp [hkk]
      | some e' => simp

/-- With distinct keys, an entry is what its key finds. -/
theorem get?_of_mem (m : JsMap κ ν) (h : m.KeysNodup) {k : κ} {v : ν} (hm : (k, v) ∈ m.entries) :
    m.get? k = some v := by
  obtain ⟨xs⟩ := m
  unfold KeysNodup at h; unfold get?; simp only at h hm ⊢
  induction xs with
  | nil => simp at hm
  | cons e xs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hm with he | hm
    · subst he; simp
    · have hne : ¬ e.1 = k := fun hek => h.1 (hek ▸ List.mem_map.mpr ⟨(k, v), hm, rfl⟩)
      simp [hne, ih h.2 hm]

theorem mem_of_get? (m : JsMap κ ν) {k : κ} {v : ν} (h : m.get? k = some v) : (k, v) ∈ m.entries := by
  unfold get? at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.find?_some he
  have h2 := List.mem_of_find?_eq_some he
  simp at h1; subst h1; exact h2

theorem mem_values (m : JsMap κ ν) (h : m.KeysNodup) (v : ν) :
    v ∈ m.values ↔ ∃ k, m.get? k = some v := by
  unfold values
  constructor
  · intro hv; obtain ⟨⟨k, v'⟩, he, rfl⟩ := List.mem_map.mp hv; exact ⟨k, get?_of_mem m h he⟩
  · rintro ⟨k, hk⟩; exact List.mem_map.mpr ⟨(k, v), mem_of_get? m hk, rfl⟩

theorem get?_ofList_entries (m : JsMap κ ν) (h : m.KeysNodup) (k : κ) : (ofList m.entries).get? k = m.get? k := by
  rw [ofList_entries m h]
end JsMap

structure JsSet (α : Type) where
  elems : List α
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace JsSet
variable {α : Type} [BEq α]

def empty : JsSet α := ⟨[]⟩
def has (s : JsSet α) (x : α) : Bool := s.elems.contains x
def add (s : JsSet α) (x : α) : JsSet α := if s.has x then s else ⟨s.elems ++ [x]⟩
def delete (s : JsSet α) (x : α) : JsSet α := ⟨s.elems.filter fun y => !(y == x)⟩
def size (s : JsSet α) : Int := s.elems.length
/-- `new Set(xs)`: first occurrences, in order. -/
def ofList (xs : List α) : JsSet α := xs.foldl add empty
end JsSet

end PDD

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

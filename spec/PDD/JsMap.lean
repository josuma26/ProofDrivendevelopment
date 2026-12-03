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

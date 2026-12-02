import Mathlib.Data.List.Basic
import Mathlib.Tactic.Common
/-!
# PDD.DB — multi-tenant database state, isolation and integrity

A database is a value (tables are lists of rows) and every API operation is a pure function
`Db → Db` (mutation) or `Db → R` (query), parameterised by the authenticated tenant `u`. That is
exactly the shape of a pdd-ts store module, so the *code* is proven, not a model of it.

Security vocabulary (all single-state, so falsify can test them without special generators):
* `restrict u s` keeps only tenant `u`'s data ("what u is allowed to see");
* `ReadIsolated restrict q`: u's answer is the same if everybody else's data is deleted;
* `WriteIsolated restrict op`: an operation by u leaves every other tenant's data unchanged;
* `Preserves I op`: a mutation keeps an integrity invariant (keys unique, no orphans, …).
`noninterference_of_readIsolated` turns read isolation into the classic two-state statement
(two databases that agree on u's data give u the same answers).
-/
namespace PDD.DB

variable {α K U S R : Type}

/-- Rows whose key is unique within the table. -/
def KeysUnique (key : α → K) (t : List α) : Prop := (t.map key).Nodup

/-- The rows of a table owned by tenant `u`. -/
def ownedBy [DecidableEq U] (owner : α → U) (u : U) (t : List α) : List α :=
  t.filter fun r => decide (owner r = u)

/-- **Read isolation**: tenant `u`'s answer depends only on `u`'s data. -/
def ReadIsolated (restrict : U → S → S) (q : U → S → R) : Prop :=
  ∀ u s, q u (restrict u s) = q u s

/-- **Write isolation**: an operation by `u` never changes another tenant's data. -/
def WriteIsolated (restrict : U → S → S) (op : U → S → S) : Prop :=
  ∀ u v s, v ≠ u → restrict v (op u s) = restrict v s

/-- **Integrity**: the operation keeps invariant `I`. -/
def Preserves (I : S → Prop) (op : S → S) : Prop := ∀ s, I s → I (op s)

/-- Read isolation is noninterference: databases that agree on `u`'s data give `u` the same
answers. -/
theorem noninterference_of_readIsolated {restrict : U → S → S} {q : U → S → R}
    (h : ReadIsolated restrict q) {u : U} {s₁ s₂ : S} (he : restrict u s₁ = restrict u s₂) :
    q u s₁ = q u s₂ := by
  rw [← h u s₁, he, h u s₂]

/-- A query that only looks at `u`'s data (through `restrict`, which is idempotent) is read
isolated. -/
theorem readIsolated_of_factor {restrict : U → S → S} {q : U → S → R} (f : U → S → R)
    (hq : ∀ u s, q u s = f u (restrict u s)) (hidem : ∀ u s, restrict u (restrict u s) = restrict u s) :
    ReadIsolated restrict q := by
  intro u s; rw [hq, hq, hidem]

/-! ## Row-level lemmas -/

section rows
variable [DecidableEq U] (owner : α → U)

@[simp] theorem ownedBy_nil (u : U) : ownedBy owner u ([] : List α) = [] := rfl

theorem ownedBy_append (u : U) (t₁ t₂ : List α) :
    ownedBy owner u (t₁ ++ t₂) = ownedBy owner u t₁ ++ ownedBy owner u t₂ := by
  simp [ownedBy, List.filter_append]

theorem ownedBy_idem (u : U) (t : List α) : ownedBy owner u (ownedBy owner u t) = ownedBy owner u t := by
  simp [ownedBy, List.filter_filter]

theorem ownedBy_filter (u : U) (p : α → Bool) (t : List α) :
    ownedBy owner u (t.filter p) = (ownedBy owner u t).filter p := by
  simp only [ownedBy, List.filter_filter, Bool.and_comm]

theorem mem_ownedBy {u : U} {t : List α} {r : α} : r ∈ ownedBy owner u t ↔ r ∈ t ∧ owner r = u := by
  simp [ownedBy]

/-- Rows added by `u` are invisible to every other tenant. -/
theorem ownedBy_append_other {u v : U} (h : v ≠ u) (t new : List α) (hnew : ∀ r ∈ new, owner r = u) :
    ownedBy owner v (t ++ new) = ownedBy owner v t := by
  rw [ownedBy_append]
  have : ownedBy owner v new = [] := by
    rw [ownedBy, List.filter_eq_nil_iff]
    intro r hr; simp [hnew r hr, Ne.symm h]
  simp [this]

/-- Deleting rows only among `u`'s own is invisible to every other tenant. -/
theorem ownedBy_filter_other {u v : U} (h : v ≠ u) (t : List α) (p : α → Bool)
    (hp : ∀ r ∈ t, owner r ≠ u → p r = true) :
    ownedBy owner v (t.filter p) = ownedBy owner v t := by
  rw [ownedBy_filter, List.filter_eq_self]
  intro r hr
  rw [mem_ownedBy] at hr
  exact hp r hr.1 (by rw [hr.2]; exact h)

/-- Updating only `u`'s own rows is invisible to every other tenant. -/
theorem ownedBy_map_other {u v : U} (h : v ≠ u) (t : List α) (f : α → α)
    (hf : ∀ r ∈ t, owner r ≠ u → f r = r) (hown : ∀ r ∈ t, owner (f r) = owner r) :
    ownedBy owner v (t.map f) = ownedBy owner v t := by
  induction t with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.map_cons, ownedBy, List.filter_cons] at ih ⊢
    rw [hown r (by simp)]
    by_cases hr : owner r = v
    · have : f r = r := hf r (by simp) (by rw [hr]; exact h)
      simp [hr, this, ih (fun x hx => hf x (by simp [hx])) (fun x hx => hown x (by simp [hx]))]
    · simp [hr, ih (fun x hx => hf x (by simp [hx])) (fun x hx => hown x (by simp [hx]))]

end rows

end PDD.DB

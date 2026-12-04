import Mathlib.Tactic.Common
/-!
# PDD.Regex — regular expressions for pdd-ts, with a verified matcher

pdd-ts translates JavaScript regex literals in its subset (characters, classes, `.`, `\d\w\s`,
`| * + ? {m,n}`, groups, `^`/`$` at the ends, flag `i` with ASCII folding) into `Re`, and
`re.test(s)` into `PDD.Regex.test`. `Matches` is the meaning of a regex (the language it
denotes); `accepts` is a Brzozowski-derivative matcher, proven to decide exactly `Matches`
(`accepts_iff`), so specs about parsers can be stated with `Matches` and proven.
-/
namespace PDD.Regex

/-- A character class: ranges (inclusive), possibly negated, possibly ASCII-case-insensitive. -/
structure Cls where
  neg : Bool := false
  ranges : List (Char × Char)
  fold : Bool := false
  deriving DecidableEq, Repr

def inRanges (rs : List (Char × Char)) (c : Char) : Bool := rs.any fun r => r.1 ≤ c && c ≤ r.2

def asciiLower (c : Char) : Char := if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c
def asciiUpper (c : Char) : Char := if 'a' ≤ c ∧ c ≤ 'z' then Char.ofNat (c.toNat - 32) else c

def Cls.has (k : Cls) (c : Char) : Bool :=
  let hit := inRanges k.ranges c || (k.fold && (inRanges k.ranges (asciiLower c) || inRanges k.ranges (asciiUpper c)))
  if k.neg then !hit else hit

inductive Re where
  | none                 -- matches nothing
  | eps                  -- the empty string
  | cls (k : Cls)        -- one character of the class
  | seq (a b : Re)
  | alt (a b : Re)
  | star (a : Re)
  deriving DecidableEq, Repr

/-- The meaning of a regex: the strings (as character lists) it matches. -/
inductive Matches : Re → List Char → Prop
  | eps : Matches .eps []
  | cls {k c} : k.has c = true → Matches (.cls k) [c]
  | seq {a b u v} : Matches a u → Matches b v → Matches (.seq a b) (u ++ v)
  | altL {a b w} : Matches a w → Matches (.alt a b) w
  | altR {a b w} : Matches b w → Matches (.alt a b) w
  | starNil {a} : Matches (.star a) []
  | starCons {a u v} : Matches a u → Matches (.star a) v → Matches (.star a) (u ++ v)

/-- Matches the empty string? -/
def nullable : Re → Bool
  | .none => false
  | .eps => true
  | .cls _ => false
  | .seq a b => nullable a && nullable b
  | .alt a b => nullable a || nullable b
  | .star _ => true

/-- Brzozowski derivative: what remains to match after reading `c`. -/
def deriv (c : Char) : Re → Re
  | .none => .none
  | .eps => .none
  | .cls k => if k.has c then .eps else .none
  | .seq a b => if nullable a then .alt (.seq (deriv c a) b) (deriv c b) else .seq (deriv c a) b
  | .alt a b => .alt (deriv c a) (deriv c b)
  | .star a => .seq (deriv c a) (.star a)

def accepts (r : Re) (w : List Char) : Bool := nullable (w.foldl (fun r c => deriv c r) r)

/-! ## Correctness of the matcher -/

/-! Inversion lemmas (the word is a variable, so `cases` needs no equation solving). -/
theorem seq_inv {a b : Re} {w : List Char} (h : Matches (.seq a b) w) :
    ∃ u v, Matches a u ∧ Matches b v ∧ w = u ++ v := by
  cases h with | seq hu hv => exact ⟨_, _, hu, hv, rfl⟩
theorem alt_inv {a b : Re} {w : List Char} (h : Matches (.alt a b) w) : Matches a w ∨ Matches b w := by
  cases h with
  | altL h => exact Or.inl h
  | altR h => exact Or.inr h
theorem cls_inv {k : Cls} {w : List Char} (h : Matches (.cls k) w) : ∃ c, w = [c] ∧ k.has c = true := by
  cases h with | cls hc => exact ⟨_, rfl, hc⟩
theorem eps_inv {w : List Char} (h : Matches .eps w) : w = [] := by cases h; rfl
theorem none_inv {w : List Char} (h : Matches .none w) : False := by cases h

theorem nullable_iff (r : Re) : nullable r = true ↔ Matches r [] := by
  induction r with
  | none => simp only [nullable, Bool.false_eq_true, false_iff]; exact none_inv
  | eps => simp only [nullable, true_iff]; exact .eps
  | cls k =>
    simp only [nullable, Bool.false_eq_true, false_iff]
    intro h; obtain ⟨c, hc, _⟩ := cls_inv h; cases hc
  | seq a b iha ihb =>
    simp only [nullable, Bool.and_eq_true, iha, ihb]
    constructor
    · rintro ⟨ha, hb⟩; exact (by simpa using Matches.seq ha hb)
    · intro h
      obtain ⟨u, v, hu, hv, huv⟩ := seq_inv h
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp huv.symm
      exact ⟨hu, hv⟩
  | alt a b iha ihb =>
    simp only [nullable, Bool.or_eq_true, iha, ihb]
    constructor
    · rintro (h | h); exacts [.altL h, .altR h]
    · exact alt_inv
  | star a => simp only [nullable, true_iff]; exact .starNil

/-- Unfold a star match of a non-empty word to its first non-empty iteration. -/
theorem star_cons_inv {a : Re} {c : Char} {w : List Char} (h : Matches (.star a) (c :: w)) :
    ∃ u v, Matches a (c :: u) ∧ Matches (.star a) v ∧ w = u ++ v := by
  generalize hs : Re.star a = s at h
  generalize hw : c :: w = x at h
  induction h generalizing w with
  | starNil => cases hw
  | @starCons a' u v hu hv _ ihv =>
    cases hs
    cases u with
    | nil => exact ihv rfl (by simpa using hw)
    | cons d u =>
      simp only [List.cons_append, List.cons.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      exact ⟨u, v, hu, hv, rfl⟩
  | _ => cases hs

theorem deriv_iff (c : Char) (r : Re) (w : List Char) : Matches (deriv c r) w ↔ Matches r (c :: w) := by
  induction r generalizing w with
  | none => simp only [deriv]; exact ⟨fun h => (none_inv h).elim, fun h => (none_inv h).elim⟩
  | eps =>
    simp only [deriv]
    exact ⟨fun h => (none_inv h).elim, fun h => by cases eps_inv h⟩
  | cls k =>
    simp only [deriv]
    split
    · next hk =>
      constructor
      · intro h; rw [eps_inv h]; exact .cls hk
      · intro h; obtain ⟨d, hd, _⟩ := cls_inv h
        simp only [List.cons.injEq] at hd; obtain ⟨rfl, rfl⟩ := hd; exact .eps
    · next hk =>
      constructor
      · intro h; exact (none_inv h).elim
      · intro h; obtain ⟨d, hd, hdk⟩ := cls_inv h
        simp only [List.cons.injEq] at hd; obtain ⟨rfl, rfl⟩ := hd; exact absurd hdk hk
  | seq a b iha ihb =>
    have back : ∀ u v, Matches (deriv c a) u → Matches b v → Matches (.seq a b) (c :: (u ++ v)) :=
      fun u v hu hv => by simpa using Matches.seq ((iha u).mp hu) hv
    have fwd : ∀ u v, Matches a u → Matches b v → c :: w = u ++ v →
        (∃ u', u = c :: u' ∧ Matches (deriv c a) u' ∧ Matches b v ∧ w = u' ++ v) ∨ (u = [] ∧ Matches b (c :: w)) := by
      intro u v hu hv huv
      cases u with
      | nil => right; simp at huv; subst huv; exact ⟨rfl, hv⟩
      | cons d u =>
        left
        simp only [List.cons_append, List.cons.injEq] at huv
        obtain ⟨rfl, rfl⟩ := huv
        exact ⟨u, rfl, (iha u).mpr hu, hv, rfl⟩
    simp only [deriv]
    split
    · next hn =>
      constructor
      · intro h
        rcases alt_inv h with h | h
        · obtain ⟨u, v, hu, hv, rfl⟩ := seq_inv h; exact back _ _ hu hv
        · simpa using Matches.seq ((nullable_iff a).mp hn) ((ihb w).mp h)
      · intro h
        obtain ⟨u, v, hu, hv, huv⟩ := seq_inv h
        rcases fwd u v hu hv huv with ⟨u', _, hu', hv', rfl⟩ | ⟨_, hb⟩
        · exact .altL (.seq hu' hv')
        · exact .altR ((ihb w).mpr hb)
    · next hn =>
      constructor
      · intro h; obtain ⟨u, v, hu, hv, rfl⟩ := seq_inv h; exact back _ _ hu hv
      · intro h
        obtain ⟨u, v, hu, hv, huv⟩ := seq_inv h
        rcases fwd u v hu hv huv with ⟨u', _, hu', hv', rfl⟩ | ⟨rfl, _⟩
        · exact .seq hu' hv'
        · exact absurd ((nullable_iff a).mpr hu) hn
  | alt a b iha ihb =>
    simp only [deriv]
    constructor
    · intro h; rcases alt_inv h with h | h
      · exact .altL ((iha w).mp h)
      · exact .altR ((ihb w).mp h)
    · intro h; rcases alt_inv h with h | h
      · exact .altL ((iha w).mpr h)
      · exact .altR ((ihb w).mpr h)
  | star a iha =>
    simp only [deriv]
    constructor
    · intro h
      obtain ⟨u, v, hu, hv, rfl⟩ := seq_inv h
      simpa using Matches.starCons ((iha u).mp hu) hv
    · intro h
      obtain ⟨u, v, hu, hv, rfl⟩ := star_cons_inv h
      exact .seq ((iha u).mpr hu) hv

/-- The matcher decides exactly the meaning of the regex. -/
theorem accepts_iff (r : Re) (w : List Char) : accepts r w = true ↔ Matches r w := by
  induction w generalizing r with
  | nil => simp [accepts, nullable_iff]
  | cons c w ih =>
    simp only [accepts, List.foldl_cons] at ih ⊢
    rw [ih (deriv c r), deriv_iff]

/-! ## Reasoning about what a regex can match -/

/-- The character classes occurring in a regex. -/
def classes : Re → List Cls
  | .none | .eps => []
  | .cls k => [k]
  | .seq a b | .alt a b => classes a ++ classes b
  | .star a => classes a

/-- Every character of a matched word is in one of the regex's classes. -/
theorem chars_of_matches {r : Re} {w : List Char} (h : Matches r w) :
    ∀ c ∈ w, ∃ k ∈ classes r, k.has c = true := by
  induction h with
  | eps => simp
  | cls hk => intro c hc; simp at hc; subst hc; exact ⟨_, by simp [classes], hk⟩
  | seq _ _ iha ihb =>
    intro c hc; rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨k, hk, h⟩ := iha c hc; exact ⟨k, by simp [classes, hk], h⟩
    · obtain ⟨k, hk, h⟩ := ihb c hc; exact ⟨k, by simp [classes, hk], h⟩
  | altL _ ih => intro c hc; obtain ⟨k, hk, h⟩ := ih c hc; exact ⟨k, by simp [classes, hk], h⟩
  | altR _ ih => intro c hc; obtain ⟨k, hk, h⟩ := ih c hc; exact ⟨k, by simp [classes, hk], h⟩
  | starNil => simp
  | starCons _ _ iha ihv =>
    intro c hc; rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨k, hk, h⟩ := iha c hc; exact ⟨k, by simp [classes, hk], h⟩
    · exact ihv c hc

/-! ## JavaScript `RegExp.prototype.test` -/

/-- Any character (for unanchored search). -/
def any : Re := .star (.cls { neg := true, ranges := [] })

/-- `re.test(s)`: anchored at neither, the start, the end, or both. -/
def test (r : Re) (anchorStart anchorEnd : Bool) (s : String) : Bool :=
  let r1 := if anchorStart then r else .seq any r
  let r2 := if anchorEnd then r1 else .seq r1 any
  accepts r2 s.toList

/-- The length every match has, when it is fixed (no `*`, alternatives of equal length). -/
def fixedLen : Re → Option Nat
  | .none => some 0
  | .eps => some 0
  | .cls _ => some 1
  | .seq a b => match fixedLen a, fixedLen b with | some m, some n => some (m + n) | _, _ => .none
  | .alt a b => match fixedLen a, fixedLen b with | some m, some n => if m = n then some m else .none | _, _ => .none
  | .star _ => .none

theorem length_of_matches {r : Re} {w : List Char} {n : Nat} (h : Matches r w) (hn : fixedLen r = some n) :
    w.length = n := by
  induction h generalizing n with
  | eps => simp [fixedLen] at hn; simp [hn]
  | cls => simp [fixedLen] at hn; simp [hn]
  | @seq a b u v _ _ iha ihb =>
    simp only [fixedLen] at hn
    split at hn <;> simp_all
  | @altL a b w _ ih =>
    simp only [fixedLen] at hn
    split at hn <;> simp_all
  | @altR a b w _ ih =>
    simp only [fixedLen] at hn
    split at hn <;> simp_all
  | starNil => simp [fixedLen] at hn
  | starCons => simp [fixedLen] at hn

/-- A fully anchored `test` is exactly `Matches`. -/
theorem test_anchored (r : Re) (s : String) : test r true true s = true ↔ Matches r s.toList := by
  simp [test, accepts_iff]

end PDD.Regex

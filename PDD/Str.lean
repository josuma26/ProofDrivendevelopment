import PDD.UnicodeCase
/-!
# PDD.Str — JavaScript string operations, as pdd-ts translates them

Each function follows ECMAScript semantics on strings of Unicode code points. Where JavaScript
works on UTF-16 code units (`slice`, `padStart` counts, `length`), the two agree on the Basic
Multilingual Plane; pdd-ts's Node ≡ Lean differential check covers the cases it generates.
Case conversion is JavaScript's full Unicode default case conversion (language-insensitive):
per-code-point tables and the Final_Sigma rule, generated from Node (PDD.UnicodeCase).
-/
namespace PDD.Str

/-- ECMAScript WhiteSpace and LineTerminator code points (what `String.prototype.trim` strips). -/
def isJsSpace (c : Char) : Bool :=
  c.toNat ∈ [9, 10, 11, 12, 13, 32, 160, 5760, 8192, 8193, 8194, 8195, 8196, 8197, 8198, 8199,
    8200, 8201, 8202, 8232, 8233, 8239, 8287, 12288, 65279]

def trim (s : String) : String :=
  String.mk ((s.toList.dropWhile isJsSpace).reverse.dropWhile isJsSpace).reverse

def lowerAscii (c : Char) : Char := if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c
def upperAscii (c : Char) : Char := if 'a' ≤ c ∧ c ≤ 'z' then Char.ofNat (c.toNat - 32) else c

/-- What one code point alone converts to under a case table (itself when the table omits it). -/
def caseOf (t : Array (Nat × List Nat)) (c : Char) : List Char :=
  match t.find? (·.1 == c.toNat) with
  | some (_, l) => l.map Char.ofNat
  | none => [c]

def inRanges (rs : Array (Nat × Nat)) (c : Char) : Bool := rs.any fun r => r.1 ≤ c.toNat && c.toNat ≤ r.2
def isCased (c : Char) : Bool := inRanges UnicodeCase.casedRanges c
def isCaseIgnorable (c : Char) : Bool := inRanges UnicodeCase.ignorableRanges c

/-- Final_Sigma: a cased letter before Σ and none after it (skipping case-ignorable code points).
`before` is what precedes Σ, nearest first. -/
def finalSigma (before after : List Char) : Bool :=
  ((before.dropWhile isCaseIgnorable).head?.any isCased) && !((after.dropWhile isCaseIgnorable).head?.any isCased)

/-- Lower-cases `rest`; `before` is what precedes it, nearest first. -/
def lowerGo : List Char → List Char → List Char
  | _, [] => []
  | before, c :: rest =>
    (if c.toNat == 0x3A3 then [if finalSigma before rest then Char.ofNat 0x3C2 else Char.ofNat 0x3C3]
     else caseOf UnicodeCase.lowerTable c) ++ lowerGo (c :: before) rest

def toLowerCase (s : String) : String := String.mk (lowerGo [] s.toList)
def toUpperCase (s : String) : String := String.mk (s.toList.flatMap (caseOf UnicodeCase.upperTable))

def startsWith (s t : String) : Bool := t.toList.isPrefixOf s.toList
def endsWith (s t : String) : Bool := t.toList.isSuffixOf s.toList

/-- `t` occurs in `s` (`s.includes(t)`). -/
def includes (s t : String) : Bool :=
  let ts := t.toList
  let rec go : List Char → Bool
    | [] => ts.isEmpty
    | c :: cs => ts.isPrefixOf (c :: cs) || go cs
  go s.toList

/-- `s.slice(a, b)` for non-negative indices (clamped to the length). -/
def slice (s : String) (a : Nat) (b : Option Nat := none) : String :=
  let l := s.toList
  let e := (b.getD l.length).min l.length
  String.mk ((l.take e).drop a)

/-- `s.padStart(n, fill)`: prefix copies of `fill` (truncated) until the length is `n`. -/
def padStart (s : String) (n : Nat) (fill : String := " ") : String :=
  let k := n - s.length
  if k = 0 ∨ fill.isEmpty then s
  else String.mk ((List.replicate k fill.toList).flatten.take k) ++ s

/-- `s.split(sep)` for a non-empty literal separator. -/
def split (s sep : String) : List String := s.splitOn sep

/-- `String(n)` for a bigint. -/
def ofInt (n : Int) : String := toString n

end PDD.Str

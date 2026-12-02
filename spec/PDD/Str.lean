/-!
# PDD.Str — JavaScript string operations, as pdd-ts translates them

Each function follows ECMAScript semantics on strings of Unicode code points. Where JavaScript
works on UTF-16 code units (`slice`, `padStart` counts, `length`), the two agree on the Basic
Multilingual Plane; pdd-ts's Node ≡ Lean differential check covers the cases it generates.
Case conversion is ASCII-only here (JavaScript's is full Unicode): pdd-ts documents this, and
the differential check uses strings where they agree.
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
def toLowerCase (s : String) : String := String.mk (s.toList.map lowerAscii)
def toUpperCase (s : String) : String := String.mk (s.toList.map upperAscii)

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

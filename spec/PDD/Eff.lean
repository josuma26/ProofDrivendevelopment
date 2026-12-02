/-!
# PDD.Eff — effects for pdd-ts (ports + a state/error monad)

pdd-ts translates TypeScript code that talks to the outside world through **ports** (interfaces
of methods, possibly `async`) into Lean `do`-notation in `M σ`: a state monad over an abstract
world `σ` with string errors. A port interface becomes a structure of operations
`args → M σ result`; a function taking ports becomes `{σ : Type} → Ports σ → … → M σ R`.
`await` is `←`, `throw new Error(m)` is `throw m`, `try/catch` is `try … catch`, `let` is
`let mut`, `for…of` is `for … in … do` (with `break`/`continue`). Only bounded loops exist, so
every function terminates and can be reasoned about: specs quantify over port behaviours.
-/
namespace PDD.Eff

abbrev M (σ : Type) := StateT σ (Except String)

/-- Run a computation from a world state: the result and final state, or the error. -/
def run {σ α : Type} (m : M σ α) (s : σ) : Except String (α × σ) := m.run s

/-- `range(n)`: 0, 1, …, n−1 (empty for n ≤ 0). The bound of a loop that would otherwise be
unbounded (`while (more)` becomes `for (const _ of range(100n)) { … if (!more) break; }`). -/
def range (n : Int) : List Int := (List.range n.toNat).map Int.ofNat

end PDD.Eff

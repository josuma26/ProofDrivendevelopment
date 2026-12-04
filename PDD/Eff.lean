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

/-! ## Reasoning (language-agnostic: any extracted effectful code lands in `M σ`) -/

variable {σ α β γ : Type}

/-- Partial correctness: whenever `m` succeeds from `s`, its result and final state satisfy `Q`
(failures — thrown errors — are allowed). -/
def Ok (m : M σ α) (s : σ) (Q : α → σ → Prop) : Prop := ∀ a s', run m s = .ok (a, s') → Q a s'

@[simp] theorem run_pure (a : α) (s : σ) : run (pure a : M σ α) s = .ok (a, s) := rfl
@[simp] theorem run_get (s : σ) : run (get : M σ σ) s = .ok (s, s) := rfl
@[simp] theorem run_set (s s₀ : σ) : run (set s : M σ PUnit) s₀ = .ok (⟨⟩, s) := rfl
@[simp] theorem run_throw (e : String) (s : σ) : run (throw e : M σ α) s = .error e := rfl
theorem run_bind (m : M σ α) (f : α → M σ β) (s : σ) :
    run (m >>= f) s = (match run m s with | .ok (a, s') => run (f a) s' | .error e => .error e) := by
  simp only [run, StateT.run, bind, StateT.bind, Except.bind]
  cases m s <;> rfl

theorem ok_pure {a : α} {s : σ} {Q : α → σ → Prop} (h : Q a s) : Ok (pure a) s Q := by
  intro a' s' hr; simp at hr; obtain ⟨rfl, rfl⟩ := hr; exact h

/-- Consequence: a weaker postcondition. -/
theorem ok_mono {m : M σ α} {s : σ} {P Q : α → σ → Prop} (h : Ok m s P) (hPQ : ∀ a s', P a s' → Q a s') :
    Ok m s Q := fun a s' hr => hPQ a s' (h a s' hr)

/-- Read off a successful run. -/
theorem Ok.of_run {m : M σ α} {s s' : σ} {a : α} {Q : α → σ → Prop} (h : Ok m s Q) (hr : run m s = .ok (a, s')) :
    Q a s' := h a s' hr

theorem ok_bind {m : M σ α} {f : α → M σ β} {s : σ} {Q : β → σ → Prop}
    (h : Ok m s fun a s' => Ok (f a) s' Q) : Ok (m >>= f) s Q := by
  intro b s'' hr
  rw [run_bind] at hr
  split at hr
  · next a s' hm => exact h a s' hm b s'' hr
  · cases hr

/-- Loop invariant for `for x in xs do …` (Lean's `forIn` over a list), with or without early exit:
if every iteration from a state satisfying `I` ends in one satisfying `I`, so does the loop. -/
theorem ok_forIn (xs : List γ) (f : γ → β → M σ (ForInStep β)) (I : β → σ → Prop)
    (hstep : ∀ x ∈ xs, ∀ b s, I b s → Ok (f x b) s fun r s' => I r.value s') :
    ∀ init s, I init s → Ok (forIn xs init f) s I := by
  induction xs with
  | nil => intro init s h; rw [List.forIn_nil]; exact ok_pure h
  | cons x xs ih =>
    intro init s h
    rw [List.forIn_cons]
    apply ok_bind
    intro r s' hr
    have hI := hstep x (by simp) init s h r s' hr
    cases r with
    | done b => exact ok_pure hI
    | yield b => exact ih (fun y hy => hstep y (by simp [hy])) b s' hI

end PDD.Eff

import PDD
import Gen.ML.Babyc
import Gen.ML.BabycTesting
/-!
# Spec: babyc   (from design/babyc.md, requirements in design/babyc.reqs.md)

Code: `ocaml/babyc` (OCaml, extracted by pdd-ml), namespace `ml.babyc`. Statements only; proofs
live in `Proofs/Babyc.lean`. The predicates below are written independently of the compiler's own
helpers (`index_of`, `nth`, `size`), so a proof cannot pass because spec and code share a mistake.
-/
open PDD ml.babyc

namespace Spec.Babyc
open Syntax

/-- Whether a compiler result is a success. -/
def isOk {α ε : Type} : ML.result α ε → Bool
  | .Ok _ => true
  | .Error _ => false

/-- Every variable of the expression is in `scope` or bound by an enclosing `let`. -/
def inScope (scope : List String) : expr → Bool
  | .Num _ => true
  | .Var x => scope.contains x
  | .Add a b | .Sub a b | .Mul a b | .Less a b => inScope scope a && inScope scope b
  | .If c a b => inScope scope c && inScope scope a && inScope scope b
  | .Let x a b => inScope scope a && inScope (x :: scope) b

/-- The stack holds the values of the names at their positions: at the first position of each
name in `names` (the first name is the top), the stack has the value the environment gives that
name (its most recent binding). Positions named `none` hold intermediate values: any value. -/
def holds (names : List (Option String)) (env : Eval.env) (s : List ML.int) : Bool :=
  (List.range names.length).all fun i =>
    match names[i]? with
    | some (some x) =>
        (names.take i).contains (some x) ||
          (match env.lookup x with
           | some v => s[i]? == some v
           | none => false)
    | _ => true

/-- The number of constructs of an expression (a natural number: no wrap-around). -/
def constructs : expr → Nat
  | .Num _ | .Var _ => 1
  | .Add a b | .Sub a b | .Mul a b | .Less a b => 1 + constructs a + constructs b
  | .If c a b => 1 + constructs c + constructs a + constructs b
  | .Let _ a b => 1 + constructs a + constructs b

/-- A1 (positions fit in an int): fewer than 2^62 names in scope plus constructs still to compile,
so the positions the compiler computes (63-bit `int`s) never wrap around. -/
@[req "babyc#A1"]
def Fits (names : List (Option String)) (e : expr) : Prop := names.length + constructs e < 2 ^ 62

/-- C1 (scope): compilation succeeds exactly when every variable is in scope: in the given names,
or bound by an enclosing `let`. -/
@[req "babyc#C1"]
def C1 : Prop := ∀ (names : List (Option String)) (e : expr),
  isOk (Compile.compile names e) = inScope (names.filterMap id) e

/-- C2 (correctness): when compilation succeeds and the stack holds the names' values, the
expression has a value, and running the code (followed by any code `k`) is running `k` with that
value pushed on the same stack. -/
@[req "babyc#C2"]
def C2 : Prop := ∀ (names : List (Option String)) (e : expr) (code : List Machine.instr)
    (env : Eval.env) (s : List ML.int),
  Fits names e → Compile.compile names e = .Ok code → holds names env s = true →
    ∃ v, Eval.eval env e = some v ∧ ∀ k, Machine.exec (code ++ k) s = Machine.exec k (v :: s)

/-- C3 (running a program): a program that compiles runs to exactly the value it evaluates to in
the empty environment. -/
@[req "babyc#C3"]
def C3 : Prop := ∀ (e : expr) (code : List Machine.instr),
  Fits [] e → Compile.compile [] e = .Ok code → ∃ v, Eval.eval [] e = some v ∧ Compile.run e = .Ok v

/-- F1 (folding keeps the meaning): in every environment, the folded expression evaluates exactly
as the original (same value, or failure). -/
@[req "babyc#F1"]
def F1 : Prop := ∀ (env : Eval.env) (e : expr), Eval.eval env (Fold.fold e) = Eval.eval env e

/-- F2 (folding never grows a program). -/
@[req "babyc#F2"]
def F2 : Prop := ∀ e : expr, constructs (Fold.fold e) ≤ constructs e

/-- F3 (folding keeps scope): an expression that compiles still compiles after folding. -/
@[req "babyc#F3"]
def F3 : Prop := ∀ (names : List (Option String)) (e : expr),
  isOk (Compile.compile names e) = true → isOk (Compile.compile names (Fold.fold e)) = true

end Spec.Babyc

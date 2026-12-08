# Joscript - Compiler
A complete compiler that transforms *.jos text files into x86 machine-executables.
This compiler is formally verified against source semantics.

## Language Grammar

**Types**
Atomic types are booleans and natural numbers. Composite types functions, variants, tuples, functions. System F-like polymorphism

t ::= Bool | Nat | Unit | t -> t | [t*t*...] | {l1:t, l2:t, ... } | forall alpha, t | alpha | t[t]

type-aliasing supported with `type T := t`

**Expressions**
We provide primitievs for booleans, natural and the unit type. Support for all basic binary operations on these types liek addition, subtraction, and/or/xor, etc.
Let bindings and lambda functions for function definitions. Tuple creation and extraction. Variants are introduced with named labels and explicit type definitions,
deconstructed with pattern matching that should work on all composite types.

e ::= true | false | n | x | () | fun x:t => e | let x:t = e in e | f(x) | [e1, e2, ...] | e.i | l:e as t | match e with { [pattern] => e | [patter] => e } 
	| e[t] | e + e | e - e | e * e | e && e | ... other basic binops

**Sample programs**

```
type List[T] := forall T, {nil: Unit, cons: [T, List[T]}

let map: [ List[T], T -> R ] -> List[R] = fun [list, func] : _ => 
	match list with	{
		{nil:()} => list
		{cons:[first, rest]} => cons:[func(first), map([rest, func])] as List[R]
	}
in 
let list := {cons:[1, {cons:[2: {nil:()}]}]} in
map([list, fun x:Nat => x + 2])
```

## Behavior
Programs are parsed by a String -> AST function where AST is a type that models the above types, expressions in Ocaml (the compiler's language)
the function compile: AST -> Instr list creates a list of instructions that can then be rendered into an assembly x86 program by printing the list 
of instructions. We also typecheck and optionally apply compiler optimmizations. This is modeled by Ocaml |> Pipelines


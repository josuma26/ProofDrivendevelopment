# Joscript: a verified compiler to x86-64

Joscript is a small functional language with System F polymorphism, tuples, named recursive
variant types and pattern matching. `josc` compiles a `.jos` file to an x86-64 executable. The
compiler is written in OCaml (`ocaml/josc`), translated to Lean by pdd-ml, and its guarantees are
proven about that code: a program that compiles behaves, as machine code, the way the language
says it behaves.

(The owner's first draft is kept in `notes/starter.md`. Decisions taken with the owner on
2026-12-07: 63-bit tagged naturals whose overflow stops the program; explicit System F; `letrec`
and named data types for recursion; S-expression syntax; a C runtime that calls the compiled code,
with naive allocation now and room for a garbage collector later.)

## Overview

The compiler is a pipeline of OCaml functions, each a stage with its own guarantees:

1. **parse**: text to a syntax tree (S-expressions, then declarations and expressions);
2. **elaborate**: resolve type aliases and data type names, number variables;
3. **type check**: reject ill-typed programs, with a message;
4. **erase**: drop types, giving an untyped core program;
5. **optimize** (optional, each optimization on its own): simplify the core program;
6. **closure convert**: make every function closed, with an explicit environment;
7. **generate code**: a list of x86-64 instructions;
8. **print**: the instructions as an assembly file, assembled and linked with the runtime.

`josc file.jos` runs the stages in order (an OCaml `|>` pipeline) and stops at the first stage
that fails, reporting its message. The executable prints the program's result, or the runtime
error that stopped it.

## The language

### Syntax

Programs are S-expressions: an atom (a name, a number, `true`, `false`) or a parenthesised list.
`;` starts a comment that runs to the end of the line. A program is a list of declarations
followed by one expression, the main expression.

**Types**

| Type | Meaning |
|---|---|
| `Nat`, `Bool`, `Unit` | natural numbers, booleans, the unit type |
| `(-> a b)` | functions from `a` to `b` |
| `(* a b ...)` | tuples (two or more components) |
| `(forall (A B ...) t)` | polymorphic types: `t` for every choice of types `A`, `B`, … |
| `A` | a type variable, bound by an enclosing `forall` or data type parameter |
| `(List a ...)`, `List` | a data type or alias, applied to as many types as it has parameters |

**Declarations**

- `(data (List T) (nil Unit) (cons (* T (List T))))` declares a variant type `List` with
  parameters `T` and constructors `nil` and `cons`; each constructor carries one value of the
  given type (use `Unit` or a tuple for none or several). A data type may refer to itself and to
  data types declared before it. Constructor names are unique in a program.
- `(alias Pair (* Nat Nat))` names a type; `(alias (Fn A) (-> A A))` takes parameters. An alias
  may only refer to types declared before it (aliases are never recursive).

**Expressions**

| Expression | Meaning |
|---|---|
| `0`, `42`, `true`, `false`, `()` | constants |
| `x` | a variable |
| `(fun (x t) e)` | a function of one argument `x` of type `t` |
| `(f e)` | application (any list whose head is not a keyword) |
| `(let x t e1 e2)` | `e2` with `x : t` standing for the value of `e1` |
| `(letrec ((f t e) ...) body)` | mutually recursive definitions; each `e` is a `fun` or `tfun` |
| `(tfun (A ...) e)` | a polymorphic value; `e` must be a value (see below) |
| `(inst e t ...)` | instantiate a polymorphic `e` at types `t ...` |
| `(tuple e1 e2 ...)` | a tuple |
| `(get i e)` | the `i`-th component of a tuple, from 0 |
| `(con (List Nat) cons e)` | constructor `cons` of the data type `List Nat`, carrying `e` |
| `(match e (p1 e1) (p2 e2) ...)` | the first branch whose pattern matches the value of `e` |
| `(if c a b)` | `a` when `c` is true, `b` otherwise |
| `(op a b)` | a binary operation (below) |
| `(not e)` | boolean negation |

Patterns: `_` (anything), a variable (anything, bound to it), a constant (`0`, `true`, `()`),
`(tuple p1 p2 ...)`, and `(cons p)` (that constructor, with a payload matching `p`). Patterns
nest. A variable appears at most once in a pattern.

Operations: on naturals `+ - * / %` and the comparisons `< <= > >=`; `=` and `<>` on naturals,
booleans or units; on booleans `and`, `or` (both short-circuit: the right operand is evaluated
only when needed) and `xor`.

A **value**, for `tfun` bodies and `letrec`, is a constant, a variable, a `fun`, a `tfun`, or a
tuple or constructor whose parts are values.

Keywords (`fun let letrec tfun inst tuple get con match if not data alias forall` and the
operators) cannot be used as names.

**Sample program** (the sum of `map (fun x => x + 2) [1, 2]`, which is 7):

```
(data (List T) (nil Unit) (cons (* T (List T))))

(letrec ((map (forall (T R) (-> (* (List T) (-> T R)) (List R)))
           (tfun (T R)
             (fun (args (* (List T) (-> T R)))
               (match args
                 ((tuple (nil _) f) (con (List R) nil ()))
                 ((tuple (cons (tuple x rest)) f)
                  (con (List R) cons (tuple (f x) ((inst map T R) (tuple rest f)))))))))
         (sum (-> (List Nat) Nat)
           (fun (xs (List Nat))
             (match xs
               ((nil _) 0)
               ((cons (tuple x rest)) (+ x (sum rest)))))))
  (sum ((inst map Nat Nat)
        (tuple (con (List Nat) cons (tuple 1 (con (List Nat) cons (tuple 2 (con (List Nat) nil ())))))
               (fun (x Nat) (+ x 2))))))
```

(The first draft's `map` returned `list` in the `nil` branch: a `List T` where a `List R` is
expected, which the type checker rejects.)

### Meaning

A program's meaning is the result of evaluating its main expression, from left to right, calling
by value: arguments are evaluated before the call, a `let` evaluates its definition before its
body, and a tuple its components in order.

**Naturals** are the numbers 0 to 2^63 − 1 (a 64-bit word holds one, plus a bit that marks it as a
number; see the runtime). A constant in the program text is at most 2^62 − 1 (the compiler's own
integers are OCaml's 63-bit ints); larger naturals are computed, and a larger constant is
rejected. An operation whose mathematical result is outside that range, a subtraction `a - b`
with `b > a`, and a division or remainder by 0 stop the program with a runtime error:
`overflow`, or `division by zero`. Division rounds down.

**Pattern matching** tries the branches in order and takes the first whose pattern matches. The
type checker only accepts matches that cover every value (below), so some branch always matches.

**Polymorphism**: `(tfun (A) e)` is a value, and `(inst e Nat)` gives `e` with `Nat` for `A`.
Types do not influence evaluation, so the compiled program does not carry them; this is why the
body of a `tfun` must be a value (evaluating it early or late gives the same result).

**Result.** Evaluating the main expression ends in one of three ways: a value, a runtime error,
or never (the program runs forever). The main expression has type `Nat`, `Bool` or `Unit`, so
the value can be printed.

### Types

The type checker decides whether a program is well typed:

- data type and alias declarations are well formed: their names are distinct, every type they use
  is declared before them (or is the data type itself), applied to the right number of types,
  and only uses type variables they bind;
- each expression has the type the usual rules give it: a function from its argument's type to
  its body's type; an application needs a function whose argument type is the type of the
  argument; a `let` checks its definition against the declared type; `letrec` checks every
  definition against its declared type with all the definitions in scope; `inst` substitutes the
  types for the `forall`'s variables; a constructor's payload has the constructor's type with the
  data type's arguments substituted; `get i` needs a tuple with more than `i` components; every
  branch of a `match` has the same type, and every pattern fits the type of the matched value;
  both branches of an `if` have the same type; operations take and give the types listed above;
- every `match` is **exhaustive**: every value of the matched type matches at least one of its
  patterns (a value of a type variable is only matched by `_` or a variable). A match that misses
  some value is rejected with an example of a missed value, such as `(cons (tuple _ (nil _)))`.
  A branch that can never be taken, because earlier patterns cover everything it matches, is
  rejected too (it is almost always a mistake);
- two types are equal when they are the same after aliases are expanded, up to the names of
  `forall`-bound variables; data types are equal only to themselves (by name);
- the main expression has type `Nat`, `Bool` or `Unit`.

**Well-typed programs do not go wrong.** Evaluating a well-typed program never meets a situation
the language gives no meaning to (applying a number, projecting from a function, a variable with
no value, a `match` with no matching branch): it gives a value of its type, a runtime error
(`overflow` or `division by zero`), or runs forever.

**The type checker explains itself.** An ill-typed program is rejected with a message naming the
construct and the types involved; a program the type checker accepts is well typed.

## The compiled program

### The machine

Code is a list of x86-64 instructions, from a subset the compiler uses: moves between registers,
memory and constants; addition, subtraction, multiplication with overflow detection; division;
shifts; comparisons and conditional jumps; `call`, `ret`, `push`, `pop`; labels. The meaning of
these instructions is a model, in Lean, of what the processor does: registers and memory hold
64-bit words, and an instruction changes them and the instruction pointer.

The runtime (below) is outside the model: the compiled code calls it to allocate memory when the
heap is full and to report errors, and the model states what those calls do.

### Correctness

**The compiled program does what the program means.** For a well-typed program, running the
compiled code on the machine model:

- ends with the program's value when the program has one, printed by the runtime;
- stops with the same runtime error (`overflow`, `division by zero`) when the program stops with
  one;
- runs forever when the program runs forever;

except that it may stop early with `out of memory` when the heap or the stack is exhausted, and
only then. Nothing else can
happen: the compiled code never crashes, reads or writes outside the stack and the heap, or jumps
outside its own code.

**Compilation succeeds for every well-typed program**, unless the program is too large for the
machine: a program of 2^27 constructs or more is rejected as too large (constructs are counted
as in the syntax tree; below that limit every label, stack offset and constant of the compiled
code fits the machine).

**Optimizations preserve meaning.** Each optimization turns a program into one with the same
meaning: the same value, the same runtime error, or running forever when the original does.

### Optimizations

Each optimization is on its own and can be switched off:

- **constant folding**: operations on constants are computed at compile time (when they would not
  stop the program with an error);
- **dead code**: a `let` whose variable is unused and whose definition is a value is removed;
- **known calls**: applying a `fun` directly to an argument becomes a `let`;
- later: inlining small functions, matching on a known constructor, unboxed tuples, register
  allocation.

### Functions and closures

From milestone 2 a value can be a function. How functions run in the compiled code:

- **Closure conversion** first turns the program into a *core* program in which no function
  refers to a variable of an enclosing function. Every `fun` becomes a numbered *code* (its
  argument, the variables it captures, its body) and, where the `fun` was, an expression that
  builds a closure from that code and the current values of the captured variables. A variable
  of an enclosing function is read from the closure. The core program means the same as the
  original one (proven as a step of the proof that the compiled program does what the program
  means).
- **A closure** is a heap block: a header word, the address of its code, then one field per
  captured variable, in the order the code lists them. `letrec` builds the blocks of all its
  functions first, then fills in their fields, so that each can capture itself and the others.
- **A call** evaluates the function, then the argument, then jumps to the closure's code with the
  argument in `rax` and the closure in `rbx`, pushing the address to return to. The callee checks
  the stack (its frame must fit above the stack limit, or it stops with `out of memory`), keeps
  the closure and the argument on the stack, computes the body into `rax` and returns. Calls are
  not tail calls yet: every call takes stack, so a program that recurses without end eventually
  stops with `out of memory` (proper tail calls are a later optimization).
- **Code addresses are opaque.** The compiled code only stores code addresses in closures and on
  the stack, compares nothing with them and computes nothing from them; the machine model leaves
  their values unspecified (any distinct words), and the proof holds whatever they are.
- **The heap** is a region the runtime reserves and passes to the program, with its end. The
  compiled code keeps the next free word in `r15` and the end in `r14`, and before writing a block
  checks that it fits, stopping with `out of memory` otherwise. Nothing is ever freed yet.

**Running forever.** What a program means is defined with a budget: evaluation with budget `n`
gives the outcome, or "not finished" when evaluating needs more than `n` calls in a row (each
function body a call evaluates spends one unit of the budget; everything else is free, since
without calls every expression finishes). A
program runs forever when it is not finished for every budget. The correctness statement says,
for every budget: when the program has an outcome within that budget the compiled code ends with
that outcome (or out of memory), and when it has none the compiled code has not ended after as
many steps as the budget (or stopped with out of memory). So a program that runs forever gives
compiled code that never returns a value or an error.

**Out of memory, precisely.** The compiled code stops with `out of memory` only when the room it
was given is too small for what evaluation needs: the stack has room for fewer frames than the
deepest nesting of calls evaluation reaches, plus one (a frame takes at most 8 bytes per construct
of the program, plus 24), or the heap has room for fewer words than evaluation allocates (a
closure takes at most 2 words plus one per construct of the program). The runtime gives the
program a stack and a heap that do not overlap.

## The runtime

The runtime is a small C program (`runtime/runtime.c`), linked with the compiled code. Its `main`
reserves the heap and the stack, calls the compiled program, prints the result and exits with
status 0; on a runtime error it prints the error's name and exits with status 1 (`overflow`),
2 (`division by zero`) or 4 (`out of memory`).

**Values are words.** Every value fits in one 64-bit word:

- a natural `n` is the word `2n + 1` (its lowest bit is 1); `false`, `true` and `()` are 1, 3, 1;
- tuples, constructed values and functions are pointers to heap blocks (their lowest bit is 0).

**Heap blocks** start with a header word that gives the block's size and kind (tuple, constructor
number, function), followed by that many fields; every field is a value, except a function's
first field, which is the address of its code. A function is a block holding its code and the
values of the variables it uses (its closure).

**The stack is checked.** The runtime tells the compiled code how far its stack may grow (the
stack limit, as the argument of the program's entry). Before the stack grows past what was
checked, the compiled code compares the stack pointer with the limit and stops with `out of
memory` when the stack would not have room: once at the start of the program, for the deepest
the program's stack can get (milestone 1, where it is known in advance), and at the entry of
every function from milestone 2. The runtime keeps a margin below the limit for its own calls.

**Allocation** takes the next free words of the heap (a pointer bumped by the compiled code).
When the heap is full, the compiled code calls the runtime, which for now stops with `out of
memory`.

**Ready for a garbage collector.** So that a collector can be added without changing the compiled
code's correctness argument:

- every value the program can still use is either in a heap block reachable from the stack, or on
  the stack itself, whenever the runtime is called: no live value is held only in a register;
- the stack is a chain of frames; each call site records which slots of its frame hold values;
- a collector can tell a value that is a pointer from a number by its lowest bit, and knows each
  block's size from its header.

The runtime, the assembler, the linker and the operating system are trusted: they are not proven.
Printing the instructions as assembly text is checked by assembling and running test programs.

## Milestones

The project grows the language a feature at a time; each milestone is extracted, specified,
explored and proven before the next starts.

1. **Straight line, end to end**: naturals, booleans, unit, operations, `let`, `if`; the x86-64
   model, code generation, the runtime, a real executable. Proven: the compiled code computes the
   value or the same runtime error.
2. **Functions**: `fun`, application, `letrec`, function types; closures and closure conversion;
   the heap and its `out of memory`; calls and the stack discipline. Proven: closure conversion
   and code generation preserve meaning, including running forever.
3. **Data**: tuples, data types, constructors, `match` with nested patterns.
4. **Types**: the type checker for the whole language with System F; exhaustiveness and redundancy
   of matches (proven: an accepted match covers every value of its type); type soundness; erasure.
5. **Parsing**: the S-expression reader and the declaration/expression parser. Proven: printing a
   syntax tree and parsing it back gives the same tree; the parser rejects text it cannot read,
   with a position.
6. **Optimizations**, one at a time, each with its proof.
7. **Garbage collection**: a copying collector in the runtime, written so that it can be proven
   (for example in Rust, through the Rust pipeline) to preserve every reachable value.

Later possibilities: type inference as a
front end, printing structured results, register allocation.

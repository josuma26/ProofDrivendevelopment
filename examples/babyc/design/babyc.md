# babyc: a baby compiler, written in OCaml and proven in Lean

babyc compiles a small expression language to a stack machine. It is written in OCaml
(`ocaml/babyc`), translated to Lean by pdd-ml, and its correctness is proven about that code.

## The language

A program is an expression over integers (OCaml's `int`: 63 bits, arithmetic wraps around):

- a number;
- a variable, by name;
- the sum, difference or product of two expressions;
- a comparison `a < b`, which is 1 when `a` is less than `b` and 0 otherwise;
- a conditional `if c then a else b`, which is `a` when `c` is not 0 and `b` when it is 0;
- `let x = a in b`, which is `b` with `x` standing for the value of `a`.

An expression is evaluated in an environment that gives values to names; the most recent binding
of a name hides earlier ones. Evaluation fails when the expression uses a name the environment
does not bind; otherwise it gives exactly one value.

## The machine

The machine runs a list of instructions on a stack of integers, top first:

- `Push n` puts `n` on top;
- `Get k` copies the value `k` places below the top (0 is the top) onto the top;
- `IAdd`, `ISub`, `IMul` replace the two top values by their sum, difference or product (the
  lower one first: `ISub` computes lower minus upper);
- `ILess` replaces the two top values by 1 when the lower is less than the upper, 0 otherwise;
- `Branch (t, f)` removes the top value and runs `t` when it was not 0, `f` when it was 0;
- `Slide` removes the value just below the top.

Running stops with the stack when the instructions are done, and fails when an instruction finds
too few values on the stack.

## The compiler

The compiler translates an expression for a given list of names, the variables on the stack (the
first name is the top). Each variable becomes a `Get` of its position; while an operation's first
operand is on the stack, the positions of the variables shift by one.

**Scope.** Compilation fails exactly when the expression uses a name that is not in scope: not in
the given list and not bound by an enclosing `let`.

**Correctness.** When compilation succeeds, running the compiled code on a stack that holds the
values of the given names, at their positions, leaves the expression's value on top of that stack,
with the stack below it unchanged, and then runs whatever code follows. In particular the program's
value exists: a program that compiles never fails to evaluate.

**Positions fit in an int.** Positions are OCaml `int`s, so the compiler's guarantees assume fewer
than 2^62 names in scope plus constructs still to compile, which holds for any program and list of
names that fit in memory.

**Running a program.** Running a program compiles it with no names in scope and runs the code on
an empty stack. When the program compiles, running it gives exactly the value evaluation gives
with an empty environment.

## The optimizer

Constant folding simplifies an expression before compilation:

- an operation on two numbers becomes the number it computes;
- adding 0 (on either side) or multiplying by 1 (on either side) is dropped;
- a conditional whose condition is a number becomes the branch that number selects.

Multiplying by 0 is not folded: the other operand might use an unbound name, and folding must not
turn a failing program into one that succeeds.

**Folding keeps the meaning.** In every environment, the folded expression evaluates exactly as
the original: the same value, or failure when the original fails.

**Folding never grows a program.** The folded expression has at most as many constructs as the
original.

**Folding keeps scope.** An expression that compiles still compiles after folding.

#!/bin/sh
# Milestone 2 samples (functions, closures, recursion, heap): compiled by josc and run on the CPU.
cd "$(dirname "$0")"
J=../ocaml/josc/shell/josc; bad=0
expect() { # file, expected output (stdout+stderr), expected exit code, [env]
  b=${1%.jos}
  if ! $J "$1" -o "$b" 2>"$b.err"; then got="compile: $(cat $b.err)"; code=-
  else got=$(env $4 ./"$b" 2>&1); code=$?; fi
  if [ "$got" = "$2" ] && [ "$code" = "$3" ]; then echo "✔ $1"; else echo "✖ $1: got [$got] exit $code"; bad=$((bad+1)); fi
}
expect fn_fact.jos 2432902008176640000 0
expect fn_adder.jos 22 0
expect fn_evenodd.jos true 0
expect fn_twice.jos 107 0
expect fn_heap.jos 0 0
expect fn_heap.jos "runtime error: out of memory" 4 JOS_HEAP_MB=1
expect fn_forever.jos "runtime error: out of memory" 4
expect fn_badfun.jos "compile: josc: type error: the program's result is a function, which cannot be printed" -
expect fn_cmpfun.jos "compile: josc: type error: operands of =: cannot compare functions" -
[ $bad -eq 0 ]

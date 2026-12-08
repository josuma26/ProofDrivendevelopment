#!/bin/sh
# The hardware check: every random/pN.jos (written by Random.lean) compiled by josc and run on the
# CPU must print what the Lean semantics says (random/pN.expected). Checks the trusted parts:
# the x86 model, the assembly printer, the runtime, the assembler and linker.
cd "$(dirname "$0")/random"
J=../../ocaml/josc/shell/josc; ok=0; bad=0
for f in p*.jos; do
  p=${f%.jos}
  if ! $J "$f" -o "$p" 2>"$p.err"; then echo "✖ $p: does not compile: $(cat $p.err)"; bad=$((bad+1)); continue; fi
  ./"$p" > "$p.out" 2>&1
  if cmp -s "$p.out" "$p.expected"; then ok=$((ok+1)); else echo "✖ $p: got $(cat $p.out), expected $(cat $p.expected)"; bad=$((bad+1)); fi
done
echo "hardware check: $ok agree, $bad disagree"
[ $bad -eq 0 ]

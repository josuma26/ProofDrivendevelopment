#!/bin/sh
# builds the josc executable (shell/josc) from the extracted sources and the shell
set -e
cd "$(dirname "$0")"
B=_build; mkdir -p $B
cp ../src/syntax.ml ../src/x86.ml ../src/typecheck.ml ../src/closure.ml ../src/codegen.ml ../src/parse.ml ../src/asm.ml josc.ml $B/
cd $B
ocamlfind ocamlopt -package str -w -a syntax.ml x86.ml typecheck.ml closure.ml codegen.ml parse.ml asm.ml josc.ml -o ../josc

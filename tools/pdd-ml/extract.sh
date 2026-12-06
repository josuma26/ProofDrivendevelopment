#!/usr/bin/env bash
# pdd-ml: extract an OCaml package (<unit>/ocaml/<pkg>/src/*.ml) to <unit>/Gen/ML/<Pkg>.lean and check
# the translation: native OCaml ≡ extracted Lean on N random cases per monomorphic function.
#
#   tools/pdd-ml/extract.sh <unit> <pkg> <Mod> [N]
#
# Run from the repository root (tools/pdd extract calls it). Needs the OCaml toolchain (opam switch
# `pdd`, the one Aeneas uses: ocamlfind + compiler-libs).
set -euo pipefail
unit=$1 pkg=$2 mod=$3 n=${4:-40}
src="$unit/ocaml/$pkg/src"
build=".lake/ml-build/$pkg"
tool=".lake/pdd-ml/ml2lean"

# the translator itself, rebuilt when its source changes
if [ ! -x "$tool" ] || [ tools/pdd-ml/ml2lean.ml -nt "$tool" ]; then
  mkdir -p .lake/pdd-ml
  (cd tools/pdd-ml && ocamlfind ocamlopt -package compiler-libs.common -linkpkg -w -a ml2lean.ml -o "../../$tool") \
    || { echo "✖ could not build tools/pdd-ml/ml2lean.ml"; exit 1; }
  rm -f tools/pdd-ml/ml2lean.{cmi,cmx,o}
fi

# compile the package with typed trees (-bin-annot), modules in dependency order
rm -rf "$build"; mkdir -p "$build"
order=$(cd "$src" && ocamlfind ocamldep -sort *.ml)
cmts=() cmos=()
for f in $order; do
  b=${f%.ml}
  ocamlfind ocamlc -bin-annot -w +a-4-9-40-41-42-44-45-70 -I "$build" -c "$src/$f" -o "$build/$b.cmo" \
    || { echo "✖ $src/$f does not compile"; exit 1; }
  cmts+=("$build/$b.cmt"); cmos+=("$build/$b.cmo")
done

mkdir -p "$unit/Gen/ML"
"$tool" "$pkg" "$src" "$unit/Gen/ML/$mod.lean" "$build/conform_main.ml" "$n" "${cmts[@]}" \
  || { echo "✖ pdd-ml rejected $src (see above)"; exit 1; }

# conformance: run the native code on random inputs; every result becomes a Lean #guard
ocamlfind ocamlc -w -a -I "$build" "${cmos[@]}" "$build/conform_main.ml" -o "$build/conform" \
  || { echo "✖ the conformance driver does not compile (translator bug)"; exit 1; }
mkdir -p .lake/ml-conform
{ echo "import Gen.ML.$mod"; echo; "$build/conform" 2>"$build/conform.stats"; } > ".lake/ml-conform/$mod.lean"
echo "▶ conformance: $(cut -d' ' -f1 "$build/conform.stats") native-OCaml cases → .lake/ml-conform/$mod.lean"

#!/usr/bin/env bash
# Installs pinned Charon + Aeneas into ~/.pdd-tools and fetches Lean deps.
# Requirements: elan (>= 4), rustup, opam, GNU make (brew install make on macOS).
set -euo pipefail
AENEAS_REV=b434e6e83413c88a359dd15a2068885ccc4744c2
TOOLS=${PDD_TOOLS:-$HOME/.pdd-tools}
MAKE=$(command -v gmake || command -v make)

mkdir -p "$TOOLS"
if [ ! -d "$TOOLS/aeneas" ]; then
  git clone https://github.com/AeneasVerif/aeneas.git "$TOOLS/aeneas"
fi
cd "$TOOLS/aeneas"
git fetch -q origin && git checkout -q "$AENEAS_REV"

opam switch list | grep -q '^ *→\? *pdd ' || opam switch create pdd 5.3.0 -y
eval "$(opam env --switch=pdd)"
opam install ./src --deps-only -y
opam install "ppx_deriving_hash>=0.1.5" -y

"$MAKE" setup-charon                 # builds charon (rust, pinned via charon-pin)
opam install ./charon/charon.opam ./charon/name_matcher_parser.opam --deps-only -y
(cd src && dune build) && mkdir -p bin && cp -f src/_build/default/main.exe bin/aeneas
rm -rf charon/charon/target           # ~2GB, binaries already copied to charon/bin

cd "$(dirname "$0")/.."
lake exe cache get                     # prebuilt Mathlib
lake build Gen

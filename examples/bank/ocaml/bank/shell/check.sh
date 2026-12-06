#!/usr/bin/env bash
# End-to-end check of the OCaml binding (run from the repository root):
#   native: bank.ml on the generated SQLite shell, one transaction per operation
#   Lean:   the extracted bank.ml on Bank_db.ofDB (PDD.SQL)
# N random operation sequences must agree on every result and the final balances; on the real
# database every successful transfer must keep the total (B1).
set -euo pipefail
n=${1:-500}; b=.lake/ml-build/bank-e2e; d=examples/bank/ocaml/bank
rm -rf "$b"; mkdir -p "$b" .lake/ml-conform
cp "$d"/src/*.ml "$d"/shell/*.ml "$b"/
(cd "$b" && ocamlfind ocamlopt -package sqlite3 -linkpkg -w -a bank_db.ml bank.ml bank_sqlite.ml check.ml -o check)
"$b/check" examples/bank/sql/bank/schema.sql "$n" > .lake/ml-conform/BankE2E.lean
lake build Gen.ML.BankSql >/dev/null
lake env lean .lake/ml-conform/BankE2E.lean && echo "▶ native SQLite ≡ Lean PDD.SQL on $n operation sequences"

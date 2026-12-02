# Verification gaps (what is proven vs. what runs), and how to close them

Living list, started 2026-12-02 on maxly/finance-dashboard (findash). Every gap found while
verifying real code goes here with a plan; close them, don't hide them. Status per item:
**open**, **planned**, **closed**.

## What "verified" means for findash today
- **Proven (Lean, no sorry):** the rules Q1–Q10 of `docs/system-design.md` hold for `ts.findash`,
  a model of the fixed code (branch `pdd/design-and-fixes`, b583405) written in the pdd-ts subset
  and extracted to Lean (`proofs/Proofs/Findash.lean`).
- **Model ≡ code (tested, not proven):** `findash-harness/bugs.test.ts` runs the real TypeScript
  and SQLite on random states and compares with the model: net worth (incl. closed accounts),
  rules, allocation + offset, the split-share cap, investment refresh. All pass.
- **Regression tests in the repo:** `test/fixes.test.ts` (11 tests).
So the chain is *proof about the model* + *testing that the model is the code*. The gaps below
are the places where that chain is weaker than a proof about the code itself.

## Gaps

| # | Gap | Impact | Plan to close | Status |
|---|---|---|---|---|
| G1 | **The code is not extracted.** Money is JS `number` (IEEE floats) and much logic is SQL; pdd-ts rejects `number`, so proofs are about a hand-written model. | A model/code divergence outside the tested states would go unnoticed. | Move the money core into a pure module written in the pdd-ts subset (bigint cents), extracted and proven directly; SQL becomes storage only. Natural point: the server-side move (integer cents). Until then: widen the model ≡ code checks (G3). | planned (server move) |
| G2 | **SQL has no semantics in Lean.** (pdd-sql now gives a subset a semantics, ≡ SQLite on 2,400 random cases; see G16–G18) Views (`v_txns`), upserts (`ON CONFLICT … DO UPDATE`), cascades, `MIN/MAX`, `LEFT JOIN` are modelled by hand. | Same as G1 for everything in SQL. | Either keep SQL trivial (G1), or a Lean model of the SQLite subset we use (tables as keyed maps, the statements as functions) with a translator for our statement shapes. Decide at the server move. | open |
| G3 | **Model ≡ code coverage is partial.** Not yet differential: `applyTransactionChanges`/`syncItem` as a whole (parked edits, linking, cursor) — only the Q2/Q10 replays exercise them. | The sync model (most complex function) is checked on scenarios, not on random syncs. | Add a random-sync differential test (sequences of add/modify/remove/park across syncs) comparing DB state with `applySync`. | open (next) |
| G4 | **Lists vs keys.** The model uses lists, the DB has primary keys; specs needed `Nodup` hypotheses (Q1) and "not also modified" (Q2). | Specs are slightly weaker than the DB guarantees; a model with duplicate ids is not a DB state. | Model tables as keyed lists with a `KeysUnique` invariant (PDD.DB) and prove every operation preserves it; drop the extra hypotheses. | open |
| G5 | **Floating point.** Q8 (cent-exact sums) and Q6 (drill totals) are refuted by testing (20,000 sums; 60 months), not proven. | A pathological sum could differ by a cent. | Integer cents in the server version (closes it), or a fixmat-style error-bound proof for sums of 2-decimal floats. | planned (server move) |
| G6 | **Time and locale.** Local-day history, `toLocaleDateString`, ISO-string comparisons of `closed_at`/`taken_at`, 90-day parking expiry are not modelled. | Day-boundary and timezone bugs are outside the proofs. | Model dates as integers with an explicit time-zone parameter; property tests across time zones in CI. | open |
| G7 | **Unmodelled modules.** (regex subset now supported and proven: PDD.Regex; `\b`, lookaround, `replace`/`match` still not) Month view (beyond drill sums), recurring detection, P2P classifier, `parseDollars`/`parsePercent`, advisor facts. pdd-ts has no regex. | Q5 was fixed by reusing `parseDollars`, whose strictness is only unit-tested. | Regex subset in pdd-ts (translate to decidable matchers in Lean), then spec the parsers ("accepts exactly `$d,ddd.dd`"); model the month view's arithmetic. | open |
| G8 | **Trusted shell.** Next.js routes and server actions, origin/host checks, Plaid SDK, better-sqlite3, migrations, Keychain/AES. Security rules are tested, not proven. | Isolation/secrecy of the server version will live here. | For the server version: model the API as a PDD.LTS (sessions, auth) with PDD.DB isolation per endpoint, and conformance tests per route. | planned (server move) |
| G9 | **Legacy data.** Accounts from before the fix are linked to their connection by unique institution name; with two same-named connections and a disconnect before the next sync, the disconnected accounts are not closed. | Residual Q1 on old databases (rare). | In the disconnect route, call `accounts.get` before `item.remove` to link the item's accounts first (then close them). Add a test. | open (small) |
| G10 | **Falsify generators.** Narrow preconditions (Q10, integrity, budget thresholds) are untestable or weakly tested at random. | Bugs in narrow bands can slip past falsify (proofs catch them). | Targeted generators (`@[pdd_gen]`) for sync scenarios and integral DBs (TASKS T7.0c/d). | open |
| G11 | **Approval gate.** The findash specs (Spec.Findash) are proven but not yet reviewed/approved by the owner. | A wrong spec proven correctly is worthless. | `tools/pdd review findash`. | open (owner) |
| G13 | **Calendar round trips (prelude P3, P4) are tested, not proven.** `omega` is incomplete on Hinnant's stacked divisions. | Dates rely on 41,743-day cross-check vs JavaScript `Date` + falsify. | Structured proof: bound `doe`, `yoe`, `doy`, `mp` step by step (each a small omega goal), or a verified table over one 400-year era. | open |
| G14 | **String prelude semantics.** Case conversion is ASCII-only; `slice`/`padStart` count code points (JavaScript: UTF-16 units). | Non-ASCII / astral text can differ. | Restrict generated inputs per method and document; full Unicode case tables if needed. | open |
| G15 | **Proofs about effectful code.** Effectful functions translate and are conformance-checked (scripted ports), but proving properties of `for … in` loops with early `return`/`break` in `PDD.Eff.M` needs a lemma library (forIn over lists in StateT/Except, loop invariants). | The sync logic (findash Q2/Q10) can be extracted but not yet proven directly. | Build PDD.Eff lemmas: `forIn` invariant rule (Hoare-style for StateT/Except), `run_bind`, early-return lemmas; first target effdemo.syncAll. | open |
| G16 | **SQL: proofs about queries.** pdd-sql gives every query a meaning (PDD.SQL) checked against SQLite, but there is no lemma library yet for proving query properties (joins, upserts, cascades) on symbolic databases. | Query rules (Q3 precedence, Q1 closing) are checked by SQLite ≡ Lean, not proven. | Lemmas per construct (filter/where, upsert conflict cases, cascade closure), then prove findash_core properties. | open |
| G17 | **SQL not yet callable from proven TS code.** No generated port bridges pdd-ts and pdd-sql. | Code using SQL stays in the shell. | Generate a TypeScript `Queries` interface (typed rows) + its better-sqlite3 implementation, and a Lean port instance over `PDD.SQL.DB` (σ = DB), so effectful core code calling queries is extracted and proven end to end. | open (next) |
| G18 | **pdd-sql semantic limits.** No REAL, LIKE, subqueries, views, collations; integer overflow and AUTOINCREMENT-after-delete modelled approximately. | Queries outside the subset can't be checked. | Extend as needed; each extension comes with the differential check. | open |
| G12 | **Trusted translators.** pdd-ts (checked Node ≡ Lean on every extraction) and Lean's kernel. | Standard trust base. | Keep the differential check; adopt a TS semantics in Lean (lakatos/Tarski) when it matures. | accepted |

## Closed
(none yet)

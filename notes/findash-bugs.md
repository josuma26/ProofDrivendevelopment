# maxly/finance-dashboard @ c972b68 — bugs found with PDD

**Update 2026-12-02:** all 8 fixed on branch `pdd/design-and-fixes` (b583405) with regression tests
(`test/fixes.test.ts`); the rules are proven on a model of the fixed code (`examples/findash/Proofs/Findash.lean`)
and the harness passes 15/15 on that branch. Gaps: `notes/verification-gaps.md`.

Status: 2026-12-02. Design: `design/findash.md` (revised with the owner: server-side multi-user
service, Coinbase via its API). Method, per suspected bug:

1. **Model** of the *current* code in the pdd-ts subset (`ts/findash/src/findash.ts`, whole cents),
   extracted to Lean (`Gen.TS.Findash`; Node ≡ Lean on 480 random cases).
2. **Intended rule** as a Lean requirement (`examples/findash/Spec/Findash.lean`); `tools/pdd falsify findash`
   finds a counterexample on the model. Two control requirements (Q2ok, Q10ok) PASS, so the
   model is not rigged to fail.
3. **Replay on the real code** (`findash-harness/bugs.test.ts`, the repo's own TypeScript and
   SQLite, no mocks except the Plaid client): each test asserts the intended rule, so it fails now
   and becomes a regression test after the fix. The same file checks **model ≡ code** on random
   states (net worth, rules): both pass.

(The harness was retired on 2026-12-04, once the rules were proven on the code itself (findash_app); it is in git history at da5d38e. The replayed counterexamples live on as finance-dashboard's `test/fixes.test.ts`.)

## Confirmed (8)

| # | Bug (real code, concrete values) | Root cause | Suggested fix |
|---|---|---|---|
| **Q1** | Disconnect a bank, reconnect it: net worth **$2,000** for one $1,000 checking account. Disconnected accounts keep counting forever. | `dashboard.ts:49`: latest balance of *every* account; nothing links accounts to their item, and the DELETE route keeps the accounts (`api/plaid/items/[itemId]/route.ts`). | Store `item_id` on Plaid accounts; net worth (and drills) count only accounts of live items or non-Plaid accounts; history stays. On reconnect, match Plaid's `persistent_account_id` to reuse the old account. |
| **Q2** | Plaid reports a transaction on an account with no balance (both `current` and `available` null): **stored 0, cursor advanced to c1**; a later sync never sends it again. Lost permanently. | `plaid/map.ts:167` leaves the account out of the snapshot, so it is never inserted; `plaid/apply.ts:36` then skips its transactions; `sync.ts` saves the cursor anyway. | Insert the account row even without a balance (keep the "no false $0" rule for balances only), or don't skip: store transactions for unknown accounts after creating the account. |
| **Q3** | Rule 1 "netflix → excluded", later rule 2 "netflix.com → Entertainment": the transaction is **no longer excluded**. | `budget/rules.ts:42`: `excluded = excluded.excluded` (category/merchant use COALESCE, excluded doesn't). | Treat `excluded = 0` on a rule as "not set": `excluded = MAX(excluded.excluded, txn_overrides.excluded)` (or a nullable column). |
| **Q4** | Split share $30 entered on a $40 hold (valid); the charge settles at $25: spending counts **$30 of a $25 charge**. | `db.ts:213` (v_txns) uses `my_share` unchecked; the bound is only checked when the share is typed (`budget/actions.ts`). | Clamp in the view: `-MIN(o.my_share, -t.amount)`, or drop/flag the split when a sync changes the amount. |
| **Q5** | Budgets `0x10` and `1e3` are stored as **$16 and $1,000**; junk like `12abc` is silently ignored. | `budget/actions.ts:120` uses `Number(raw)` instead of `parseDollars` (which rejects both). | Use `parseDollars`, and report invalid fields. |
| **Q7** | Brokerage $1,000 balance with $1,500 of stock (margin), checking −$50: allocation **$1,500** vs assets **$950**. | `dashboard.ts:113` ignores a negative remainder; `dashboard.ts:131` drops classes ≤ 0. | Decide the display rule (e.g. show margin as a negative cash slice, or scale), and make the allocation sum equal assets; the drill-down contract depends on it. |
| **Q9** | Two connections named "Chase" (one brokerage, one card): **both** get `/investments/refresh` (billed per call, and errors on the card item). Card branding is also looked up by name (`dashboard.ts:214`); every connection whose browser sent no name is "Linked institution" (`api/plaid/exchange/route.ts:34`). | `plaid/sync.ts:193`: items matched to accounts by `institution_name`. | Same fix as Q1: `item_id` on accounts; match by it. |
| **Q10** | Note "team lunch" on a pending charge; Plaid removes the pending charge in one sync and adds the posted one (with `pending_transaction_id`) in the next: **the note is deleted**. | `plaid/apply.ts:54`: deleting the pending row cascades to its edits before a later sync could carry them. | Keep edits of removed *pending* transactions for a while (tombstone, or move them to a holding table keyed by the pending id) and carry them when the posted charge arrives. |

## Refuted (2)
- **Q6** (drill-downs off by a cent): 60 random months, every month figure (income, spent, saved,
  invested, left, other in/out) equals its drill-down total exactly. Reason: every part is a sum of
  whole-cent amounts (recurring amounts are rounded to cents too), so rounding parts or the total
  gives the same cents.
- **Q8** (floating-point money): 20,000 random amounts up to ±$5M summed by SQLite round to the
  exact integer-cent total. Floats are exact to the cent far beyond realistic balances; integer
  cents remain a reasonable choice for the server version, but this is not a bug today.

## Not bugs, but new work for the server version
The current app has no users at all: every query reads the whole database. The design's
isolation rules (reads, writes, ids in requests) are new requirements for the multi-user service
and map directly onto `PDD.DB` (`ReadIsolated` / `WriteIsolated` per operation), as in `ts/store`.

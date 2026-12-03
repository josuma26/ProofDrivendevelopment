# finance-dashboard: how big is the refactor toward proving the code itself?

Measured 2026-12-02 with `tools/pdd provability` on branch `pdd/design-and-fixes` (b583405), after
the framework gained dates, strings, regex, effects and SQL (TP.3–TP.6). Full report:
`notes/findash-provability.md`. Numbers are lines of code in `src/` (comments and blanks excluded).

## Where the code is
| | Lines | |
|---|---|---|
| UI (React/JSX) | 4,890 | trusted presentation; only money logic should move out of it |
| Business logic | 5,423 | the target: `lib/`, actions, API routes |
| of which provable as is | 94 | |

## Staged estimate (cumulative recipes; `--assume`)
| Stage | Recipes applied | Provable business logic |
|---|---|---|
| S0 | framework only | 94 lines (2%) |
| S1 | + R1 money as `bigint` cents | 203 (4%) |
| S2 | + R10 null→undefined, R11 parse-don't-cast, R12 small syntax | 482 (9%) |
| S3 | + R5 inject time, R7 loops as folds, R8 maps as keyed lists | 897 (17%) |
| S4 | + R2 SQL into named queries (pdd-sql), R6 strings/regex, R9 format at the edge | **3,545 (65%)** |
| S5 | + R3 decisions out of I/O | 3,572 (66%) |

What stays after S5: ~1,100 lines in two orchestrators (`advisor/facts.ts#buildFacts` 641,
`drill/index.ts#runDrill` 412) that interleave many queries with logic — they need to be split
(R3) into "load" + pure "compute" functions — plus ~750 lines of genuine shell (routes, server
actions, Plaid/market I/O) that stays trusted and thin.

## What this says
- **Every function needs several recipes.** A function is provable only when *all* its blockers
  are gone, so the curve is flat until the common blockers are all removed (S1–S3), then jumps
  at S4, when inline SQL moves into named queries: almost every `lib/` function reads the
  database inline.
- **R1 (cents) touches the most code (158 functions)** but alone unlocks little; it is the
  prerequisite for everything else and the natural first step of the server move (integer cents
  in the schema too).
- **R2 (SQL into queries.sql) is the biggest single unlock** and also what makes the server
  version's isolation provable (every query scoped by user, checked by pdd-sql).
- **Mechanical vs. design work:** R10–R12, R5, R7–R9 are mechanical (an agent with the
  provable-refactor skill, behind pinned-behaviour tests). R1 and R2 need design decisions with
  the owner (schema types, query boundaries). R3 on `buildFacts`/`runDrill` is real redesign.
- **Extractable ≠ proven.** S4 code can be extracted and conformance-checked; proving its rules
  also needs the proof libraries for effects (G15) and SQL (G16), and the pdd-sql ↔ pdd-ts
  bridge (G17).

## Suggested order (with the server move)
1. Core package `src/core/` + R1 cents + R10–R12 on `lib/budget`, `lib/dashboard`, `lib/plaid/map`
   (where the 8 bugs were).
2. R2: schema in integer cents with `user_id`; queries.sql for dashboard, sync, rules, budgets
   (pdd-sql checks each); the G17 bridge so core code calls queries through a port.
3. R3: `syncItem` → `planSync` + `applyPlan` (effects); `buildFacts`/`runDrill` → load + compute.
4. Prove: Q1–Q10 directly on the extracted core (today they are proven on a model), then the
   server's isolation rules per query.

## Progress
- **2026-12-02, f0f9175 (branch pdd/design-and-fixes):** `src/core/portfolio.ts` +
  `src/core/connections.ts` (R3 + R1 on `buildDashboard`, `investmentItems`): extracted as
  `ts/findash_app` (480 conformance cases), A1–A3 (= Q1, Q7, Q9) proven on the app's own code.
  Behaviour pinned by `test/refactor-dashboard.test.ts` (frozen legacy vs new, 300 random DBs
  each). Provable: 94 → 135 lines. Next: sync/apply as plan + effects (Q2, Q4, Q10), rules.ts
  upsert into queries.sql (Q3, D2/D3 already proven on the findash_core copy), then integer
  cents in the schema.
- **2026-12-02, 6083058:** `src/core/sync.ts` (plan for one Plaid sync) and `src/core/rules.ts`
  (rule matching/merging/tags); `apply.ts` and `rules.ts` now execute core decisions. S1–S3 (Q2,
  Q10) and R1–R3 (Q3) proven on the app code; pins: 400 random syncs + 400 random rule sets, old ≡
  new table by table, and the pins catch three planted core bugs. Provable: 135 → 198 lines (2% of
  all code, ~4% of business logic). pdd-ts gained: callbacks with fewer parameters, `flatMap`,
  more Lean keywords escaped (`to`, `try`, …).
- **2026-12-02, 082f95f + 4c2a72f:** money stored as INTEGER cents everywhere (migration with
  backup, pinned across the migration); the core's sync/rule writes go through checked queries; S4
  and Q4 proven. Provable TypeScript: 198 → 221 lines. Most of `lib/` still converts cents back to
  float dollars on read, so the next large step is R1 in TypeScript (bigint cents in lib functions)
  together with R2 (their inline SQL into queries.sql).
- **2026-12-02, 045a8a6:** Plaid mapping (account types, asset classes, snapshot accounts, merging
  positions, transaction sign/category) in `src/core/plaid.ts`; M1–M3 proven. Provable TypeScript:
  221 → 375 lines (4%). Recurring detection was left as is: the design puts its heuristics out of
  scope, so moving it would add lines with nothing to prove. Next with rules behind it: the
  spending definition and the month/drill-down figures (Q6), which need the spending SQL as checked
  queries plus GROUP BY/aggregate lemmas.
- **2026-12-02, c3db846 + d068c71:** the month's figures and drill-downs in `src/core/month.ts`
  (MS1–MS4, Q6 proven; loaded through the checked `periodTxns` query). Provable TypeScript: 375 →
  544 lines (76 functions, 5%). Next: the remaining spending SQL (budget page, cash flow, tags, the
  generic transaction drill) onto the core (G24); then `advisor/facts.ts` and the asset/account
  drills (load + compute split).
- **2026-12-02, 90262f6:** remaining spending SQL (budget page, cash flow, calendar, merchants, alerts) onto the core; SP1–SP4 proven. Provable TypeScript: 544 → 595 lines (82 functions, 5%). Framework deficiencies now dominate the cost of further slices (G25).

## After pdd-ts v2 (TP.15–TP.16), measured 2026-12-02
Provable share of finance-dashboard under cumulative recipes (`--assume`), with the framework as of
this morning vs now:

| After recipes | Before pdd-ts v2 | Now |
|---|---|---|
| none (as is) | 608 lines | 608 lines (6%) |
| R1 bigint money/counts | 695 | 847 (8%) |
| + R5 time, R6/R11 strings and parsing, R2 SQL into queries | 1,007 | **1,664 (15%)** |

The same refactoring now unlocks ~65% more code. What stays out is large multi-blocker functions
(advisor/brief facts, drills, assets view: split load/compute) and genuine shell (UI 45%, routes,
I/O). `number` itself is not supported on purpose (G26).
- **2026-12-02, 4837c64 + a89d74f:** accounts drill (AD), net worth history (H1), Assets tab
  drill-downs (AS1, AS2, after fixing a Q6 bug) on the core. Provable TypeScript: 608 → 707 lines
  (99 functions). Remaining large modules: advisor/brief facts, holding/account drills.

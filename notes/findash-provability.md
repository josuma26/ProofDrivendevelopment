# Provability report: finance-dashboard

Functions in src: **375**, 10482 lines of code. View: **current framework** (features.json).

| Class | Meaning | Functions | Lines | Share |
|---|---|---|---|---|
| **provable** | in the pdd-ts subset, and so is everything it calls: extract and prove as is | 37 | 198 | 2% |
| **framework** | blocked only by planned framework features | 2 | 28 | 0% |
| **refactor** | needs a refactoring recipe (Cents, inject time, errors as values, …) | 216 | 4622 | 44% |
| **mixed** | logic tangled with I/O, UI or libraries: extract the decision (R3) | 16 | 479 | 5% |
| **shell** | glue with little logic (routes, I/O wrappers): stays trusted, keep thin | 20 | 265 | 3% |
| **ui** | presentation (React/JSX): trusted; move money logic out of it | 84 | 4890 | 47% |

## Blockers

| Blocker | Framework feature | Status | Recipe | Functions | Lines |
|---|---|---|---|---|---|
| number | safe-integer number / Cents | none | R1 money-as-cents | 222 | 8926 |
| strings | string prelude (PDD.Str): trim, toLowerCase/UpperCase (ASCII), startsWith/endsWith/includes, split(literal), slice/padStart (literal indices), templates, String(n) | supported | R6 regex-subset | 166 | 7804 |
| nullable | null / optional chaining | none | R10 null-to-undefined | 111 | 6861 |
| destructuring | destructuring | none | R12 small-syntax | 91 | 5999 |
| float-math | IEEE floating point | none | R1 money-as-cents | 98 | 5609 |
| untyped | any / unknown / casts | none | R11 parse-dont-cast | 84 | 5072 |
| time | dates prelude (ts/prelude: LocalDate, Instant, explicit offset) | available | R5 inject-time | 79 | 5068 |
| ui | UI (JSX / React) | none | shell | 84 | 4890 |
| mutation | local mutation (do-notation) | planned | R7 loops-as-folds | 72 | 4516 |
| sql | pdd-sql: schema.sql + named queries.sql → PDD.SQL semantics (SELECT/JOIN/LEFT JOIN/GROUP BY/aggregates/CASE/COALESCE/IN, INSERT/upsert, UPDATE, DELETE + cascades, NOT NULL/UNIQUE/FK/CHECK), ≡ SQLite on random DBs | available | R2 aggregation-out-of-sql | 73 | 3891 |
| collections | Map / Set | planned | R8 maps-as-keyed-lists | 50 | 3383 |
| async-io | effects: ports (interfaces) + PDD.Eff.M (async/await, throw, try/catch, let mut, for/break, push) | supported | R3 decision-from-effect | 43 | 2766 |
| loops | bounded loops: for…of over range(n) with break/continue (effectful functions); folds elsewhere | available | R7 loops-as-folds | 39 | 2693 |
| strings-other | other string APIs (replace, match, localeCompare, normalize, indexOf, charCodeAt, JSON, Number/parseInt) | none | R6 regex-subset | 50 | 2567 |
| library | third-party library calls | none | R3 decision-from-effect | 38 | 2517 |
| format | number/date formatting | none | R9 format-at-the-edge | 23 | 1970 |
| regex | regex subset (PDD.Regex: verified derivative matcher; .test on literals / top-level consts) | supported | R6 regex-subset | 39 | 1908 |
| exceptions | effects: throw new Error(msg) / try-catch in effectful functions (PDD.Eff.M); errors-as-values elsewhere | supported | R4 errors-as-values | 42 | 1003 |
| oop | classes / this | none | R12 small-syntax | 8 | 738 |
| regex-other | regexes outside the subset (\\b, lookaround, backreferences, g/y/m/s/u flags) | none | R6 regex-subset | 19 | 526 |
| io | direct I/O (fs, fetch, crypto, child_process, console) | none | R3 decision-from-effect | 18 | 428 |
| recursion | recursion with a measure | none | R7 loops-as-folds | 1 | 412 |
| random | randomness | none | R3 decision-from-effect | 3 | 50 |
| env | process.env / globals | none | R3 decision-from-effect | 6 | 34 |

## Modules

| Module | provable | framework | refactor | mixed | shell | ui |
|---|---|---|---|---|---|---|
| src/lib/advisor/facts.ts |  |  | 803 |  |  |  |
| src/lib/drill/index.ts |  |  | 495 |  |  |  |
| src/app/budget/page.tsx | 1 |  | 8 |  |  | 463 |
| src/lib/brief/facts.ts | 1 |  | 351 |  |  |  |
| src/app/assets/page.tsx |  |  | 4 |  |  | 302 |
| src/lib/assets/view.ts | 1 |  | 293 |  |  |  |
| src/app/budget/transactions/page.tsx |  |  | 1 |  |  | 263 |
| src/app/budget/income/page.tsx |  |  | 8 |  |  | 218 |
| src/lib/db.ts |  |  | 211 |  | 12 |  |
| src/lib/budget/queries.ts |  |  | 208 |  |  |  |
| src/lib/budget/month.ts |  |  | 203 |  |  |  |
| src/components/drill/DrillHost.tsx | 1 |  | 10 |  |  | 188 |
| src/app/budget/cashflow/page.tsx |  |  | 1 |  |  | 196 |
| src/components/budget/PayCard.tsx |  |  |  |  |  | 195 |
| src/lib/dashboard.ts |  |  | 187 |  |  |  |
| src/components/budget/TxnRowItem.tsx |  |  | 4 |  |  | 171 |
| src/lib/budget/recurring.ts |  |  | 169 |  |  |  |
| src/lib/plaid/sync.ts |  |  | 44 | 106 | 17 |  |
| src/app/advisor/page.tsx |  |  | 4 |  |  | 157 |
| src/app/budget/recurring/page.tsx |  |  | 1 |  |  | 144 |
| src/lib/advisor/review.ts |  |  | 144 |  |  |  |
| src/lib/advisor/plan.ts |  |  | 86 | 55 |  |  |
| src/app/budget/actions.ts |  |  | 3 | 107 | 31 |  |
| src/app/accounts/page.tsx |  |  | 1 |  |  | 139 |
| src/components/assets/ManualAssets.tsx |  |  |  |  |  | 137 |
| src/lib/plaid/map.ts | 22 | 28 | 83 |  |  |  |
| src/app/budget/budgets/page.tsx |  |  |  |  |  | 132 |
| src/components/budget/MoneyFlow.tsx |  |  |  |  |  | 126 |
| src/components/BalanceChart.tsx |  |  | 2 |  |  | 122 |
| src/components/assets/IntradayChart.tsx |  |  | 7 |  |  | 117 |
| src/components/OrbitAllocation.tsx |  |  |  |  |  | 110 |
| src/lib/plaid/apply.ts |  |  | 107 |  |  |  |
| src/lib/market/quotes.ts |  |  | 94 |  | 10 |  |
| src/lib/budget/income.ts |  |  | 101 |  |  |  |
| src/lib/advisor/simulate.ts |  |  | 98 |  |  |  |
| src/components/SyncButton.tsx |  |  | 5 | 31 | 6 | 55 |
| src/components/assets/Breakdown.tsx |  |  |  |  |  | 95 |
| src/lib/market/logos.ts | 4 |  | 36 | 23 | 30 |  |
| src/components/AssetList.tsx |  |  | 4 |  |  | 89 |
| src/components/budget/SpendPaceChart.tsx |  |  |  |  |  | 90 |
| src/components/TopNav.tsx |  |  |  |  |  | 87 |
| src/app/page.tsx |  |  |  |  |  | 87 |
| src/lib/advisor/overlap.ts |  |  | 83 |  |  |  |
| src/components/CardCredits.tsx |  |  | 11 |  |  | 72 |
| src/lib/ingest.ts | 3 |  | 78 |  |  |  |
| src/components/PlaidConnect.tsx |  |  |  |  |  | 78 |
| src/lib/budget/rules.ts |  |  | 75 |  |  |  |
| src/lib/advisor/diversify.ts |  |  | 72 |  |  |  |
| src/components/AccountsHealth.tsx |  |  |  |  |  | 71 |
| src/components/budget/SpendCalendar.tsx |  |  | 1 |  |  | 67 |
| src/core/portfolio.ts | 65 |  |  |  |  |  |
| src/lib/income/pay.ts | 1 |  | 63 |  |  |  |
| src/components/ReconnectButton.tsx |  |  |  |  | 21 | 43 |
| src/components/assets/SecurityLogo.tsx |  |  |  |  |  | 61 |
| src/lib/manual-assets.ts | 1 |  | 30 |  | 28 |  |
| src/components/ThemeToggle.tsx | 5 |  | 8 |  |  | 46 |
| src/components/AccountsGroup.tsx |  |  |  |  |  | 58 |
| src/lib/advisor/securities.ts | 7 |  | 24 | 25 |  |  |
| src/lib/assets/treemap.ts |  |  | 53 |  |  |  |
| src/components/CreditCards.tsx | 4 |  |  |  |  | 49 |
| src/components/assets/Sparkline.tsx |  |  |  |  |  | 52 |
| src/lib/market/history.ts |  |  | 25 |  | 26 |  |
| src/components/assets/HeatMap.tsx |  |  |  |  |  | 51 |
| src/components/InstitutionLogo.tsx |  |  |  |  |  | 50 |
| src/core/rules.ts | 47 |  |  |  |  |  |
| src/lib/budget/p2p.ts |  |  | 45 |  |  |  |
| src/components/assets/ViewToggle.tsx |  |  |  |  |  | 45 |
| src/app/api/plaid/exchange/route.ts |  |  |  | 42 |  |  |
| src/lib/cards/benefits.ts |  |  | 40 |  |  |  |
| src/lib/budget/tags.ts |  |  | 40 |  |  |  |
| src/lib/format.ts |  |  | 38 |  |  |  |
| src/lib/secrets.ts |  |  | 9 |  | 29 |  |
| src/app/apple-icon.tsx |  |  |  |  |  | 38 |
| src/components/CountUp.tsx |  |  | 4 |  |  | 34 |
| src/components/Card.tsx |  |  |  |  |  | 38 |
| src/components/SubmitButton.tsx |  |  |  |  |  | 36 |
| src/components/ActivityList.tsx |  |  | 2 |  |  | 33 |
| src/components/drill/Drill.tsx |  |  |  |  |  | 32 |
| src/lib/advisor/market.ts |  |  | 18 | 13 |  |  |
| src/app/api/plaid/link-token/route.ts |  |  |  | 31 |  |  |
| src/components/advisor/FactValue.tsx |  |  | 15 |  |  | 16 |
| src/app/layout.tsx |  |  |  |  |  | 30 |
| src/components/Logo.tsx |  |  |  |  |  | 29 |
| src/components/budget/BudgetTabs.tsx |  |  |  |  |  | 28 |
| src/components/DisconnectButton.tsx |  |  |  |  | 13 | 14 |
| src/components/Stamp.tsx |  |  |  |  |  | 26 |
| src/components/AssetIcon.tsx |  |  |  |  |  | 26 |
| src/lib/plaid/client.ts |  |  | 25 |  |  |  |
| src/components/assets/LiveRefresh.tsx |  |  |  | 23 |  |  |
| src/components/budget/Progress.tsx |  |  |  |  |  | 23 |
| src/lib/spending.ts |  |  | 21 |  |  |  |
| src/lib/http.ts |  |  |  | 12 | 8 |  |
| src/app/api/plaid/items/[itemId]/route.ts |  |  |  |  | 20 |  |
| src/components/CategoryIcon.tsx |  |  |  |  |  | 20 |
| src/components/EmptyState.tsx |  |  |  |  |  | 19 |
| src/app/assets/actions.ts |  |  | 1 | 11 | 6 |  |
| src/core/sync.ts | 17 |  |  |  |  |  |
| src/lib/forms.ts |  |  | 16 |  |  |  |
| src/app/budget/layout.tsx |  |  |  |  |  | 15 |
| src/app/api/plaid/refresh-investments/route.ts |  |  | 13 |  |  |  |
| src/app/api/plaid/sync/route.ts |  |  | 13 |  |  |  |
| src/app/manifest.ts | 12 |  |  |  |  |  |
| src/app/drill-action.ts |  |  | 9 |  |  |  |
| src/proxy.ts |  |  |  |  | 8 |  |
| src/lib/cents.ts |  |  | 7 |  |  |  |
| src/components/Loading.tsx |  |  |  |  |  | 7 |
| src/lib/remote-host.ts |  |  | 6 |  |  |  |
| src/core/connections.ts | 5 |  |  |  |  |  |
| src/lib/budget/categories.ts | 1 |  |  |  |  |  |
| src/lib/advisor/fund-holdings.ts |  |  | 1 |  |  |  |

## Candidates to extract the decision from the effect (mixed, by logic)

- `src/app/budget/actions.ts#updateTransaction` (58 lines, 42 decisions): async-io, number, untyped, sql, nullable, exceptions, float-math, strings, mutation, destructuring, time, library
- `src/lib/advisor/plan.ts#loadProfile` (55 lines, 26 decisions): untyped, exceptions, strings-other, io, nullable, number, float-math, regex, strings, mutation
- `src/lib/market/logos.ts#isLightLogo` (23 lines, 21 decisions): async-io, exceptions, destructuring, library, number, loops, mutation, float-math, nullable
- `src/app/budget/actions.ts#savePay` (23 lines, 16 decisions): async-io, number, exceptions, nullable, float-math, library
- `src/lib/advisor/market.ts#readSeries` (13 lines, 9 decisions): exceptions, strings-other, io, strings, nullable, number, untyped, regex
- `src/lib/http.ts#rejectCrossOrigin` (12 lines, 9 decisions): number, exceptions, library, nullable
- `src/app/api/plaid/link-token/route.ts#POST` (31 lines, 9 decisions): async-io, destructuring, untyped, exceptions, regex, regex-other, number, library
- `src/app/budget/actions.ts#saveBudgets` (26 lines, 9 decisions): async-io, sql, collections, nullable, strings, number, mutation, loops, exceptions, destructuring, library
- `src/components/SyncButton.tsx#refresh` (31 lines, 9 decisions): async-io, nullable, exceptions, number, io, untyped, library, strings, mutation
- `src/lib/plaid/sync.ts#refreshInvestments` (28 lines, 8 decisions): async-io, nullable, time, number, exceptions, library, sql
- `src/lib/advisor/securities.ts#loadLocalSecurities` (25 lines, 7 decisions): untyped, exceptions, strings-other, io, destructuring, nullable, loops, mutation, strings
- `src/lib/plaid/sync.ts#syncItem` (45 lines, 7 decisions): async-io, number, nullable, time, exceptions, library, collections, mutation, sql
- `src/components/assets/LiveRefresh.tsx#LiveRefresh` (23 lines, 7 decisions): destructuring, library, number, time, nullable
- `src/lib/plaid/sync.ts#syncTransactions` (33 lines, 6 decisions): async-io, loops, number, mutation, exceptions, library, sql, nullable
- `src/app/api/plaid/exchange/route.ts#POST` (42 lines, 6 decisions): async-io, untyped, nullable, regex, regex-other, number, strings, exceptions, destructuring, library, time, sql
- `src/app/assets/actions.ts#saveAsset` (11 lines, 6 decisions): async-io, number, nullable, exceptions, library

## Refactoring work by recipe (refactor + mixed functions)

| Recipe | Blockers | Functions | Lines |
|---|---|---|---|
| R1 money-as-cents | number, float-math | 162 | 4487 |
| R10 null-to-undefined | nullable | 80 | 3779 |
| R7 loops-as-folds | mutation, loops, recursion | 62 | 3598 |
| R2 aggregation-out-of-sql | sql | 60 | 3334 |
| R11 parse-dont-cast | untyped | 68 | 3310 |
| R5 inject-time | time | 61 | 2750 |
| R8 maps-as-keyed-lists | collections | 42 | 2558 |
| R12 small-syntax | destructuring, oop | 25 | 2218 |
| R6 regex-subset | strings-other, regex-other | 44 | 1472 |
| R3 decision-from-effect | env, library, io | 22 | 513 |
| R9 format-at-the-edge | format | 11 | 475 |

## Provable now

`src/lib/budget/categories.ts#isKnownCategory`, `src/lib/manual-assets.ts#isManualId`, `src/core/portfolio.ts#isLiability`, `src/core/portfolio.ts#counts`, `src/core/portfolio.ts#defaultClass`, `src/core/portfolio.ts#assetClasses`, `src/core/portfolio.ts#remainder`, `src/core/portfolio.ts#classPart`, `src/core/portfolio.ts#classTotal`, `src/core/portfolio.ts#assetsOf`, `src/core/portfolio.ts#liabilitiesOf`, `src/core/portfolio.ts#allocationOf`, `src/core/portfolio.ts#allocationOffsetOf`, `src/core/portfolio.ts#portfolio`, `src/lib/advisor/securities.ts#each`, `src/lib/assets/view.ts#isLiability`, `src/lib/income/pay.ts#isFrequency`, `src/app/manifest.ts#manifest`, `src/core/connections.ts#investmentItemIds`, `src/lib/ingest.ts#fail`, `src/core/rules.ts#normalizeMatch`, `src/core/rules.ts#ruleMatches`, `src/core/rules.ts#ruleTags`, `src/core/rules.ts#applyRule`, `src/core/rules.ts#runRules`, `src/lib/plaid/map.ts#assetClass`, `src/lib/plaid/map.ts#plaidAccountId`, `src/lib/plaid/map.ts#displayName`, `src/core/sync.ts#pendingOf`, `src/core/sync.ts#planTxnChanges`, `src/lib/brief/facts.ts#isLiability`, `src/lib/market/logos.ts#SOURCE`, `src/lib/market/logos.ts#isSafePng`, `src/components/ThemeToggle.tsx#apply`, `src/components/drill/DrillHost.tsx#useDrill`, `src/components/CreditCards.tsx#cardName`, `src/app/budget/page.tsx#href`

# Provability report: finance-dashboard

Functions in src: **355**, 10313 lines of code. View: **current framework** (features.json).

| Class | Meaning | Functions | Lines | Share |
|---|---|---|---|---|
| **provable** | in the pdd-ts subset, and so is everything it calls: extract and prove as is | 9 | 26 | 0% |
| **framework** | blocked only by planned framework features | 41 | 182 | 2% |
| **refactor** | needs a refactoring recipe (Cents, inject time, errors as values, …) | 185 | 4471 | 43% |
| **mixed** | logic tangled with I/O, UI or libraries: extract the decision (R3) | 16 | 479 | 5% |
| **shell** | glue with little logic (routes, I/O wrappers): stays trusted, keep thin | 20 | 265 | 3% |
| **ui** | presentation (React/JSX): trusted; move money logic out of it | 84 | 4890 | 47% |

## Blockers

| Blocker | Framework feature | Status | Recipe | Functions | Lines |
|---|---|---|---|---|---|
| number | safe-integer number / Cents | none | R1 money-as-cents | 222 | 8868 |
| strings | string prelude | planned | R6 regex-subset | 177 | 8186 |
| nullable | null / optional chaining | none | R10 null-to-undefined | 110 | 6818 |
| destructuring | destructuring | none | R12 small-syntax | 91 | 6001 |
| float-math | IEEE floating point | none | R1 money-as-cents | 96 | 5602 |
| time | dates prelude (LocalDate, Instant) | planned | R5 inject-time | 79 | 5060 |
| untyped | any / unknown / casts | none | R11 parse-dont-cast | 84 | 5042 |
| ui | UI (JSX / React) | none | shell | 84 | 4890 |
| mutation | local mutation (do-notation) | planned | R7 loops-as-folds | 73 | 4625 |
| sql | pdd-sql (SQL subset semantics) | planned | R2 aggregation-out-of-sql | 73 | 3861 |
| collections | Map / Set | planned | R8 maps-as-keyed-lists | 50 | 3423 |
| loops | general loops (while/for;;/break) | planned | R7 loops-as-folds | 40 | 2842 |
| async-io | effects (ports + monad) | planned | R3 decision-from-effect | 43 | 2766 |
| library | third-party library calls | none | R3 decision-from-effect | 38 | 2517 |
| format | number/date formatting | none | R9 format-at-the-edge | 23 | 1970 |
| regex | regex subset | planned | R6 regex-subset | 40 | 1957 |
| exceptions | effects (Except) | planned | R4 errors-as-values | 42 | 1003 |
| oop | classes / this | none | R12 small-syntax | 8 | 738 |
| io | direct I/O (fs, fetch, crypto, child_process, console) | none | R3 decision-from-effect | 18 | 428 |
| recursion | recursion with a measure | none | R7 loops-as-folds | 1 | 412 |
| random | randomness | none | R3 decision-from-effect | 3 | 50 |
| env | process.env / globals | none | R3 decision-from-effect | 6 | 34 |

## Modules

| Module | provable | framework | refactor | mixed | shell | ui |
|---|---|---|---|---|---|---|
| src/lib/advisor/facts.ts |  |  | 803 |  |  |  |
| src/lib/drill/index.ts |  |  | 495 |  |  |  |
| src/app/budget/page.tsx |  | 8 | 1 |  |  | 463 |
| src/lib/brief/facts.ts | 1 | 1 | 350 |  |  |  |
| src/app/assets/page.tsx |  | 2 | 2 |  |  | 302 |
| src/lib/assets/view.ts | 1 | 15 | 278 |  |  |  |
| src/app/budget/transactions/page.tsx |  |  | 1 |  |  | 263 |
| src/app/budget/income/page.tsx |  | 2 | 6 |  |  | 218 |
| src/lib/db.ts |  | 19 | 192 |  | 12 |  |
| src/lib/budget/queries.ts |  | 3 | 205 |  |  |  |
| src/lib/budget/month.ts |  | 1 | 202 |  |  |  |
| src/components/drill/DrillHost.tsx | 1 | 1 | 9 |  |  | 188 |
| src/lib/dashboard.ts | 1 | 3 | 194 |  |  |  |
| src/app/budget/cashflow/page.tsx |  | 1 |  |  |  | 196 |
| src/components/budget/PayCard.tsx |  |  |  |  |  | 195 |
| src/components/budget/TxnRowItem.tsx |  | 4 |  |  |  | 171 |
| src/lib/budget/recurring.ts |  | 7 | 162 |  |  |  |
| src/lib/plaid/sync.ts |  | 16 | 24 | 106 | 17 |  |
| src/app/advisor/page.tsx |  |  | 4 |  |  | 157 |
| src/app/budget/recurring/page.tsx |  | 1 |  |  |  | 144 |
| src/lib/advisor/review.ts |  |  | 144 |  |  |  |
| src/lib/advisor/plan.ts |  |  | 86 | 55 |  |  |
| src/app/budget/actions.ts |  |  | 3 | 107 | 31 |  |
| src/app/accounts/page.tsx |  | 1 |  |  |  | 139 |
| src/components/assets/ManualAssets.tsx |  |  |  |  |  | 137 |
| src/lib/plaid/map.ts |  | 50 | 83 |  |  |  |
| src/app/budget/budgets/page.tsx |  |  |  |  |  | 132 |
| src/components/budget/MoneyFlow.tsx |  |  |  |  |  | 126 |
| src/components/BalanceChart.tsx |  | 2 |  |  |  | 122 |
| src/components/assets/IntradayChart.tsx |  |  | 7 |  |  | 117 |
| src/components/OrbitAllocation.tsx |  |  |  |  |  | 110 |
| src/lib/market/quotes.ts |  |  | 94 |  | 10 |  |
| src/lib/budget/income.ts |  |  | 101 |  |  |  |
| src/lib/plaid/apply.ts |  |  | 99 |  |  |  |
| src/lib/advisor/simulate.ts |  |  | 98 |  |  |  |
| src/components/SyncButton.tsx |  |  | 5 | 31 | 6 | 55 |
| src/components/assets/Breakdown.tsx |  |  |  |  |  | 95 |
| src/lib/market/logos.ts | 3 | 1 | 36 | 23 | 30 |  |
| src/components/AssetList.tsx |  |  | 4 |  |  | 89 |
| src/components/budget/SpendPaceChart.tsx |  |  |  |  |  | 90 |
| src/components/TopNav.tsx |  |  |  |  |  | 87 |
| src/app/page.tsx |  |  |  |  |  | 87 |
| src/lib/advisor/overlap.ts |  |  | 83 |  |  |  |
| src/components/CardCredits.tsx |  |  | 11 |  |  | 72 |
| src/lib/ingest.ts |  | 3 | 78 |  |  |  |
| src/components/PlaidConnect.tsx |  |  |  |  |  | 78 |
| src/lib/advisor/diversify.ts |  |  | 72 |  |  |  |
| src/components/AccountsHealth.tsx |  |  |  |  |  | 71 |
| src/components/budget/SpendCalendar.tsx |  | 1 |  |  |  | 67 |
| src/lib/income/pay.ts | 1 |  | 63 |  |  |  |
| src/components/ReconnectButton.tsx |  |  |  |  | 21 | 43 |
| src/components/assets/SecurityLogo.tsx |  |  |  |  |  | 61 |
| src/lib/manual-assets.ts |  | 11 | 20 |  | 28 |  |
| src/components/ThemeToggle.tsx | 5 |  | 8 |  |  | 46 |
| src/components/AccountsGroup.tsx |  |  |  |  |  | 58 |
| src/lib/advisor/securities.ts |  | 7 | 24 | 25 |  |  |
| src/lib/assets/treemap.ts |  |  | 53 |  |  |  |
| src/components/CreditCards.tsx |  | 4 |  |  |  | 49 |
| src/components/assets/Sparkline.tsx |  |  |  |  |  | 52 |
| src/lib/market/history.ts |  |  | 25 |  | 26 |  |
| src/components/assets/HeatMap.tsx |  |  |  |  |  | 51 |
| src/components/InstitutionLogo.tsx |  |  |  |  |  | 50 |
| src/lib/budget/rules.ts |  | 1 | 47 |  |  |  |
| src/lib/budget/p2p.ts |  |  | 45 |  |  |  |
| src/components/assets/ViewToggle.tsx |  |  |  |  |  | 45 |
| src/app/api/plaid/exchange/route.ts |  |  |  | 42 |  |  |
| src/lib/cards/benefits.ts |  |  | 40 |  |  |  |
| src/lib/budget/tags.ts |  | 7 | 33 |  |  |  |
| src/lib/format.ts |  |  | 38 |  |  |  |
| src/lib/secrets.ts |  |  | 9 |  | 29 |  |
| src/app/apple-icon.tsx |  |  |  |  |  | 38 |
| src/components/CountUp.tsx |  |  | 4 |  |  | 34 |
| src/components/Card.tsx |  |  |  |  |  | 38 |
| src/components/SubmitButton.tsx |  |  |  |  |  | 36 |
| src/components/ActivityList.tsx |  | 2 |  |  |  | 33 |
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
| src/lib/spending.ts |  | 8 | 13 |  |  |  |
| src/lib/http.ts |  |  |  | 12 | 8 |  |
| src/app/api/plaid/items/[itemId]/route.ts |  |  |  |  | 20 |  |
| src/components/CategoryIcon.tsx |  |  |  |  |  | 20 |
| src/components/EmptyState.tsx |  |  |  |  |  | 19 |
| src/app/assets/actions.ts |  |  | 1 | 11 | 6 |  |
| src/lib/forms.ts |  |  | 16 |  |  |  |
| src/app/budget/layout.tsx |  |  |  |  |  | 15 |
| src/app/api/plaid/refresh-investments/route.ts |  |  | 13 |  |  |  |
| src/app/api/plaid/sync/route.ts |  |  | 13 |  |  |  |
| src/app/manifest.ts | 12 |  |  |  |  |  |
| src/app/drill-action.ts |  |  | 9 |  |  |  |
| src/proxy.ts |  |  |  |  | 8 |  |
| src/components/Loading.tsx |  |  |  |  |  | 7 |
| src/lib/remote-host.ts |  |  | 6 |  |  |  |
| src/lib/budget/categories.ts | 1 |  |  |  |  |  |
| src/lib/advisor/fund-holdings.ts |  |  | 1 |  |  |  |

## Candidates to extract the decision from the effect (mixed, by logic)

- `src/app/budget/actions.ts#updateTransaction` (58 lines, 42 decisions): async-io, number, untyped, sql, nullable, exceptions, float-math, strings, mutation, destructuring, time, library
- `src/lib/advisor/plan.ts#loadProfile` (55 lines, 26 decisions): untyped, exceptions, strings, io, nullable, number, float-math, regex, mutation
- `src/lib/market/logos.ts#isLightLogo` (23 lines, 21 decisions): async-io, exceptions, destructuring, library, number, loops, mutation, float-math, nullable
- `src/app/budget/actions.ts#savePay` (23 lines, 16 decisions): async-io, number, exceptions, nullable, float-math, library
- `src/lib/advisor/market.ts#readSeries` (13 lines, 9 decisions): exceptions, strings, io, nullable, number, untyped, regex
- `src/lib/http.ts#rejectCrossOrigin` (12 lines, 9 decisions): number, exceptions, library, nullable
- `src/app/api/plaid/link-token/route.ts#POST` (31 lines, 9 decisions): async-io, destructuring, untyped, exceptions, regex, number, library
- `src/app/budget/actions.ts#saveBudgets` (26 lines, 9 decisions): async-io, sql, collections, nullable, strings, number, mutation, loops, exceptions, destructuring, library
- `src/components/SyncButton.tsx#refresh` (31 lines, 9 decisions): async-io, nullable, exceptions, number, io, untyped, library, strings, mutation
- `src/lib/plaid/sync.ts#refreshInvestments` (28 lines, 8 decisions): async-io, nullable, time, number, exceptions, library, sql
- `src/lib/advisor/securities.ts#loadLocalSecurities` (25 lines, 7 decisions): untyped, exceptions, strings, io, destructuring, nullable, loops, mutation
- `src/lib/plaid/sync.ts#syncItem` (45 lines, 7 decisions): async-io, number, nullable, time, exceptions, library, collections, mutation, sql
- `src/components/assets/LiveRefresh.tsx#LiveRefresh` (23 lines, 7 decisions): destructuring, library, number, time, nullable
- `src/lib/plaid/sync.ts#syncTransactions` (33 lines, 6 decisions): async-io, loops, number, mutation, exceptions, library, sql, nullable
- `src/app/api/plaid/exchange/route.ts#POST` (42 lines, 6 decisions): async-io, untyped, nullable, regex, number, strings, exceptions, destructuring, library, time, sql
- `src/app/assets/actions.ts#saveAsset` (11 lines, 6 decisions): async-io, number, nullable, exceptions, library

## Refactoring work by recipe (refactor + mixed functions)

| Recipe | Blockers | Functions | Lines |
|---|---|---|---|
| R1 money-as-cents | number, float-math | 161 | 4420 |
| R10 null-to-undefined | nullable | 79 | 3736 |
| R6 regex-subset | strings, regex | 92 | 3663 |
| R7 loops-as-folds | mutation, loops, recursion | 62 | 3642 |
| R11 parse-dont-cast | untyped | 68 | 3280 |
| R2 aggregation-out-of-sql | sql | 54 | 3252 |
| R5 inject-time | time | 42 | 2710 |
| R8 maps-as-keyed-lists | collections | 42 | 2598 |
| R12 small-syntax | destructuring, oop | 25 | 2220 |
| R4 errors-as-values | exceptions | 27 | 656 |
| R3 decision-from-effect | env, async-io, library, io | 27 | 592 |
| R9 format-at-the-edge | format | 11 | 475 |

## Provable now

`src/lib/budget/categories.ts#isKnownCategory`, `src/lib/dashboard.ts#isLiability`, `src/lib/assets/view.ts#isLiability`, `src/lib/income/pay.ts#isFrequency`, `src/app/manifest.ts#manifest`, `src/lib/brief/facts.ts#isLiability`, `src/lib/market/logos.ts#isSafePng`, `src/components/ThemeToggle.tsx#apply`, `src/components/drill/DrillHost.tsx#useDrill`

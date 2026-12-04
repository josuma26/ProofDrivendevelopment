# Provability report: finance-dashboard

Functions in src: **451**, 10973 lines of code. View: **current framework** (features.json).

| Class | Meaning | Functions | Lines | Share |
|---|---|---|---|---|
| **provable** | in the pdd-ts subset, and so is everything it calls: extract and prove as is | 101 | 733 | 7% |
| **framework** | blocked only by planned framework features | 0 | 0 | 0% |
| **refactor** | needs a refactoring recipe (Cents, inject time, errors as values, …) | 229 | 4574 | 42% |
| **mixed** | logic tangled with I/O, UI or libraries: extract the decision (R3) | 17 | 519 | 5% |
| **shell** | glue with little logic (routes, I/O wrappers): stays trusted, keep thin | 20 | 265 | 2% |
| **ui** | presentation (React/JSX): trusted; move money logic out of it | 84 | 4882 | 44% |

## Blockers

| Blocker | Framework feature | Status | Recipe | Functions | Lines |
|---|---|---|---|---|---|
| number | safe-integer number / Cents | none | R1 money-as-cents | 218 | 8843 |
| strings | string prelude (PDD.Str): trim, toLowerCase/UpperCase (ASCII), startsWith/endsWith/includes, split(literal), slice/padStart (literal indices), templates, String(n) | supported | R6 regex-subset | 178 | 8046 |
| nullable | null as absence (Option): T | null, === null, ??, one-level ?. (never mixed with undefined) | supported | R10 null-to-undefined | 112 | 6662 |
| destructuring | object destructuring { a, b: c } in declarations, parameters and callbacks | supported | R12 small-syntax | 73 | 5546 |
| float-math | IEEE floating point | none | R1 money-as-cents | 96 | 5488 |
| time | dates prelude (ts/prelude: LocalDate, Instant, explicit offset) | available | R5 inject-time | 79 | 4959 |
| untyped | any / unknown / casts | none | R11 parse-dont-cast | 84 | 4900 |
| ui | UI (JSX / React) | none | shell | 84 | 4882 |
| destructuring-other | array destructuring, rest, defaults, nested patterns | none | R12 small-syntax | 71 | 4309 |
| mutation | local mutation: let accumulators, ++/--, push onto local arrays (do-notation; pure functions as Id.run do) | supported | R7 loops-as-folds | 60 | 3635 |
| sql | pdd-sql: schema.sql + named queries.sql → PDD.SQL semantics (SELECT/JOIN/LEFT JOIN/GROUP BY/aggregates/CASE/COALESCE/IN, INSERT/upsert, UPDATE, DELETE + cascades, NOT NULL/UNIQUE/FK/CHECK), ≡ SQLite on random DBs | available | R2 aggregation-out-of-sql | 74 | 3547 |
| collections | Map / Set with string, bigint, boolean or enum keys (PDD.JsMap/JsSet: insertion order; get/has/keys/values/entries; set/add/delete on locals; for…of incl. [k, v]) | supported | R8 maps-as-keyed-lists | 53 | 3524 |
| mutation-other | other mutation: field assignment, sort/splice/pop/shift/unshift/reverse/fill, Map/Set set/add/delete | none | R7 loops-as-folds | 35 | 3363 |
| nullable-other | non-null assertion (!), optional chaining chains/calls/indexing | none | R10 null-to-undefined | 25 | 2958 |
| async-io | effects: ports (interfaces) + PDD.Eff.M (async/await, throw, try/catch, let mut, for/break, push) | supported | R3 decision-from-effect | 43 | 2760 |
| library | third-party library calls | none | R3 decision-from-effect | 38 | 2511 |
| strings-other | other string APIs (replace, match, localeCompare, normalize, indexOf, charCodeAt, JSON, Number/parseInt) | none | R6 regex-subset | 52 | 2487 |
| loops | for…of with break/continue and early return (pure and effectful functions) | supported | R7 loops-as-folds | 26 | 2180 |
| format | number/date formatting | none | R9 format-at-the-edge | 23 | 1977 |
| regex | regex subset (PDD.Regex: verified derivative matcher; .test on literals / top-level consts) | supported | R6 regex-subset | 40 | 1771 |
| exceptions | effects: throw new Error(msg) / try-catch in effectful functions (PDD.Eff.M); errors-as-values elsewhere | supported | R4 errors-as-values | 43 | 1043 |
| loops-other | while/do/for(;;)/for…in, labelled break | none | R7 loops-as-folds | 24 | 1034 |
| oop | classes / this | none | R12 small-syntax | 8 | 745 |
| regex-other | regexes outside the subset (\\b, lookaround, backreferences, g/y/m/s/u flags) | none | R6 regex-subset | 20 | 564 |
| io | direct I/O (fs, fetch, crypto, child_process, console) | none | R3 decision-from-effect | 19 | 466 |
| recursion | recursion with a measure | none | R7 loops-as-folds | 1 | 419 |
| collections-other | WeakMap/WeakSet, object keys, forEach/clear, Map/Set mutation through expressions | none | R8 maps-as-keyed-lists | 3 | 357 |
| random | randomness | none | R3 decision-from-effect | 3 | 50 |
| env | process.env / globals | none | R3 decision-from-effect | 6 | 34 |

## Modules

| Module | provable | framework | refactor | mixed | shell | ui |
|---|---|---|---|---|---|---|
| src/lib/advisor/facts.ts |  |  | 789 |  |  |  |
| src/lib/drill/index.ts |  |  | 502 |  |  |  |
| src/app/budget/page.tsx | 1 |  | 8 |  |  | 463 |
| src/lib/brief/facts.ts | 1 |  | 336 |  |  |  |
| src/app/assets/page.tsx |  |  | 4 |  |  | 302 |
| src/lib/assets/view.ts | 1 |  | 289 |  |  |  |
| src/lib/db.ts |  |  | 220 | 38 | 12 |  |
| src/app/budget/transactions/page.tsx |  |  | 1 |  |  | 263 |
| src/app/budget/income/page.tsx |  |  | 8 |  |  | 218 |
| src/core/month.ts | 220 |  |  |  |  |  |
| src/lib/budget/queries.ts |  |  | 220 |  |  |  |
| src/components/drill/DrillHost.tsx | 1 |  | 10 |  |  | 188 |
| src/components/budget/PayCard.tsx |  |  |  |  |  | 195 |
| src/app/budget/cashflow/page.tsx |  |  | 1 |  |  | 188 |
| src/lib/dashboard.ts |  |  | 182 |  |  |  |
| src/components/budget/TxnRowItem.tsx |  |  | 4 |  |  | 171 |
| src/lib/budget/recurring.ts |  |  | 169 |  |  |  |
| src/lib/plaid/sync.ts |  |  | 44 | 106 | 17 |  |
| src/app/advisor/page.tsx |  |  | 4 |  |  | 157 |
| src/core/plaid.ts | 156 |  |  |  |  |  |
| src/lib/budget/month.ts |  |  | 147 |  |  |  |
| src/app/budget/recurring/page.tsx |  |  | 1 |  |  | 144 |
| src/lib/advisor/review.ts |  |  | 144 |  |  |  |
| src/app/budget/actions.ts |  |  | 3 | 109 | 31 |  |
| src/lib/advisor/plan.ts | 4 |  | 82 | 55 |  |  |
| src/app/accounts/page.tsx |  |  | 1 |  |  | 139 |
| src/components/assets/ManualAssets.tsx |  |  |  |  |  | 137 |
| src/app/budget/budgets/page.tsx |  |  |  |  |  | 132 |
| src/components/budget/MoneyFlow.tsx |  |  |  |  |  | 126 |
| src/components/BalanceChart.tsx |  |  | 2 |  |  | 122 |
| src/components/assets/IntradayChart.tsx |  |  | 7 |  |  | 117 |
| src/core/portfolio.ts | 117 |  |  |  |  |  |
| src/lib/plaid/map.ts | 20 |  | 93 |  |  |  |
| src/components/OrbitAllocation.tsx |  |  |  |  |  | 110 |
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
| src/lib/plaid/apply.ts |  |  | 85 |  |  |  |
| src/lib/advisor/overlap.ts | 6 |  | 77 |  |  |  |
| src/components/CardCredits.tsx |  |  | 11 |  |  | 72 |
| src/lib/ingest.ts | 3 |  | 78 |  |  |  |
| src/lib/income/pay.ts | 1 |  | 77 |  |  |  |
| src/components/PlaidConnect.tsx |  |  |  |  |  | 78 |
| src/lib/advisor/diversify.ts |  |  | 72 |  |  |  |
| src/components/AccountsHealth.tsx |  |  |  |  |  | 71 |
| src/components/budget/SpendCalendar.tsx |  |  | 1 |  |  | 67 |
| src/lib/budget/rules.ts |  |  | 67 |  |  |  |
| src/components/ReconnectButton.tsx |  |  |  |  | 21 | 43 |
| src/components/assets/SecurityLogo.tsx |  |  |  |  |  | 61 |
| src/lib/manual-assets.ts | 1 |  | 30 |  | 28 |  |
| src/components/ThemeToggle.tsx | 5 |  | 8 |  |  | 46 |
| src/components/AccountsGroup.tsx |  |  |  |  |  | 58 |
| src/lib/advisor/securities.ts | 7 |  | 24 | 25 |  |  |
| src/core/rules.ts | 56 |  |  |  |  |  |
| src/core/history.ts | 46 |  | 9 |  |  |  |
| src/lib/assets/treemap.ts |  |  | 53 |  |  |  |
| src/components/CreditCards.tsx | 4 |  |  |  |  | 49 |
| src/lib/budget/p2p.ts |  |  | 52 |  |  |  |
| src/components/assets/Sparkline.tsx |  |  |  |  |  | 52 |
| src/lib/market/history.ts |  |  | 25 |  | 26 |  |
| src/components/assets/HeatMap.tsx |  |  |  |  |  | 51 |
| src/components/InstitutionLogo.tsx |  |  |  |  |  | 50 |
| src/components/assets/ViewToggle.tsx |  |  |  |  |  | 45 |
| src/app/api/plaid/exchange/route.ts |  |  |  | 42 |  |  |
| src/lib/cards/benefits.ts | 3 |  | 37 |  |  |  |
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
| src/core/assets.ts | 27 |  |  |  |  |  |
| src/core/sync.ts | 27 |  |  |  |  |  |
| src/components/DisconnectButton.tsx |  |  |  |  | 13 | 14 |
| src/components/Stamp.tsx |  |  |  |  |  | 26 |
| src/components/AssetIcon.tsx |  |  |  |  |  | 26 |
| src/lib/sql/sqlite.ts | 4 |  | 21 |  |  |  |
| src/lib/plaid/client.ts |  |  | 25 |  |  |  |
| src/components/assets/LiveRefresh.tsx |  |  |  | 23 |  |  |
| src/components/budget/Progress.tsx |  |  |  |  |  | 23 |
| src/lib/spending.ts |  |  | 21 |  |  |  |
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
| src/lib/cents.ts |  |  | 7 |  |  |  |
| src/components/Loading.tsx |  |  |  |  |  | 7 |
| src/lib/remote-host.ts |  |  | 6 |  |  |  |
| src/core/connections.ts | 5 |  |  |  |  |  |
| src/lib/budget/categories.ts | 1 |  |  |  |  |  |
| src/lib/advisor/fund-holdings.ts |  |  | 1 |  |  |  |

## Candidates to extract the decision from the effect (mixed, by logic)

- `src/app/budget/actions.ts#updateTransaction` (60 lines, 48 decisions): async-io, number, untyped, sql, nullable, exceptions, float-math, strings, mutation-other, destructuring-other, time, library
- `src/lib/advisor/plan.ts#loadProfile` (55 lines, 26 decisions): untyped, exceptions, strings-other, io, nullable, number, float-math, nullable-other, regex, strings, mutation-other
- `src/lib/market/logos.ts#isLightLogo` (23 lines, 21 decisions): async-io, exceptions, destructuring, library, number, loops-other, mutation, float-math, loops, nullable
- `src/app/budget/actions.ts#savePay` (23 lines, 16 decisions): async-io, number, exceptions, nullable, float-math, library
- `src/lib/advisor/market.ts#readSeries` (13 lines, 9 decisions): exceptions, strings-other, io, strings, nullable, number, untyped, regex
- `src/lib/http.ts#rejectCrossOrigin` (12 lines, 9 decisions): number, exceptions, library, nullable
- `src/app/api/plaid/link-token/route.ts#POST` (31 lines, 9 decisions): async-io, destructuring, untyped, exceptions, regex, regex-other, number, library
- `src/app/budget/actions.ts#saveBudgets` (26 lines, 9 decisions): async-io, sql, collections, nullable, strings, number, mutation, loops, exceptions, destructuring-other, library
- `src/components/SyncButton.tsx#refresh` (31 lines, 9 decisions): async-io, nullable, exceptions, number, io, untyped, library, strings, mutation-other
- `src/lib/db.ts#moneyToCents` (38 lines, 8 decisions): strings, io, sql, strings-other, number, untyped, exceptions, destructuring-other, loops, regex, regex-other
- `src/lib/plaid/sync.ts#refreshInvestments` (28 lines, 8 decisions): async-io, destructuring-other, nullable, time, number, exceptions, library, sql
- `src/lib/advisor/securities.ts#loadLocalSecurities` (25 lines, 7 decisions): untyped, exceptions, strings-other, io, destructuring-other, nullable, loops, mutation-other, strings, nullable-other
- `src/lib/plaid/sync.ts#syncItem` (45 lines, 7 decisions): async-io, number, nullable, time, exceptions, library, collections, mutation-other, sql
- `src/components/assets/LiveRefresh.tsx#LiveRefresh` (23 lines, 7 decisions): destructuring, library, destructuring-other, number, time, nullable
- `src/lib/plaid/sync.ts#syncTransactions` (33 lines, 6 decisions): async-io, loops-other, number, mutation, exceptions, library, loops, sql, nullable, mutation-other
- `src/app/api/plaid/exchange/route.ts#POST` (42 lines, 6 decisions): async-io, untyped, nullable, regex, regex-other, number, strings, nullable-other, exceptions, destructuring, library, time, sql
- `src/app/assets/actions.ts#saveAsset` (11 lines, 6 decisions): async-io, number, nullable, exceptions, library

## Refactoring work by recipe (refactor + mixed functions)

| Recipe | Blockers | Functions | Lines |
|---|---|---|---|
| R1 money-as-cents | number, float-math | 159 | 4440 |
| R11 parse-dont-cast | untyped | 69 | 3319 |
| R2 aggregation-out-of-sql | sql | 62 | 3171 |
| R7 loops-as-folds | mutation-other, loops-other, recursion | 42 | 3000 |
| R12 small-syntax | destructuring-other, oop | 52 | 2829 |
| R5 inject-time | time | 61 | 2649 |
| R10 null-to-undefined | nullable-other | 19 | 2217 |
| R6 regex-subset | strings-other, regex-other | 46 | 1392 |
| R3 decision-from-effect | env, library, io | 23 | 553 |
| R9 format-at-the-edge | format | 11 | 482 |
| R8 maps-as-keyed-lists | collections-other | 3 | 357 |

## Provable now

`src/core/portfolio.ts#isLiability`, `src/core/portfolio.ts#counts`, `src/core/portfolio.ts#defaultClass`, `src/core/portfolio.ts#assetClasses`, `src/core/portfolio.ts#remainder`, `src/core/portfolio.ts#classPart`, `src/core/portfolio.ts#classTotal`, `src/core/portfolio.ts#assetsOf`, `src/core/portfolio.ts#liabilitiesOf`, `src/core/portfolio.ts#allocationOf`, `src/core/portfolio.ts#allocationOffsetOf`, `src/core/portfolio.ts#portfolio`, `src/core/portfolio.ts#inAccounts`, `src/core/portfolio.ts#accountLine`, `src/core/portfolio.ts#accountsDrill`, `src/core/portfolio.ts#isInvestedType`, `src/core/portfolio.ts#netWorthFacts`, `src/core/month.ts#notSpending`, `src/core/month.ts#netted`, `src/core/month.ts#categoryOf`, `src/core/month.ts#isSpending`, `src/core/month.ts#isIncome`, `src/core/month.ts#isCashAccount`, `src/core/month.ts#isCashTransfer`, `src/core/month.ts#isInvesting`, `src/core/month.ts#isOtherTransfer`, `src/core/month.ts#isOtherIn`, `src/core/month.ts#isOtherOut`, `src/core/month.ts#isSavingsFlow`, `src/core/month.ts#total`, `src/core/month.ts#spendKey`, `src/core/month.ts#addSpend`, `src/core/month.ts#byCategory`, `src/core/month.ts#monthFigures`, `src/core/month.ts#sumCents`, `src/core/month.ts#drillOf`, `src/core/month.ts#expectedDrill`, `src/core/month.ts#monthDrill`, `src/core/month.ts#figureOf`, `src/core/month.ts#spentIn`, `src/core/month.ts#incomeIn`, `src/core/month.ts#suggestedBudget`, `src/core/month.ts#addMerchant`, `src/core/month.ts#byMerchant`, `src/core/month.ts#largeCharges`, `src/lib/budget/categories.ts#isKnownCategory`, `src/lib/sql/sqlite.ts#sqliteQueries`, `src/lib/cards/benefits.ts#detectProduct`, `src/lib/manual-assets.ts#isManualId`, `src/core/history.ts#closedAtOf`, `src/core/history.ts#historyEvents`, `src/core/history.ts#netWorthOf`, `src/core/history.ts#historyStep`, `src/lib/advisor/securities.ts#each`, `src/core/assets.ts#lineTotal`, `src/core/assets.ts#classValue`, `src/core/assets.ts#classTotals`, `src/core/assets.ts#shownClasses`, `src/core/assets.ts#classOffset`, `src/core/assets.ts#addPart`, `src/core/assets.ts#classParts`, `src/lib/assets/view.ts#isLiability`, `src/lib/advisor/plan.ts#satelliteKindOf`, `src/lib/income/pay.ts#isFrequency`, `src/lib/advisor/overlap.ts#holdingsOf`, `src/app/manifest.ts#manifest`, `src/core/connections.ts#investmentItemIds`, `src/lib/ingest.ts#fail`, `src/core/rules.ts#normalizeMatch`, `src/core/rules.ts#ruleMatches`, `src/core/rules.ts#ruleTags`, `src/core/rules.ts#applyRule`, `src/core/rules.ts#runRules`, `src/core/rules.ts#writeRuleOverride`, `src/core/sync.ts#pendingOf`, `src/core/sync.ts#planTxnChanges`, `src/core/sync.ts#writeUpserts`, `src/core/sync.ts#writeDeletes`, `src/core/plaid.ts#savingsSubtypes`, `src/core/plaid.ts#retirementSubtypes`, `src/core/plaid.ts#accountType`, `src/core/plaid.ts#assetClassOf`, `src/core/plaid.ts#plaidAccountId`, `src/core/plaid.ts#hasBalance`, `src/core/plaid.ts#balanceOf`, `src/core/plaid.ts#samePosition`, `src/core/plaid.ts#addHolding`, `src/core/plaid.ts#mergeHoldings`, `src/core/plaid.ts#snapshotAccounts`, `src/core/plaid.ts#toTxnRef`, `src/lib/plaid/map.ts#accountType`, `src/lib/plaid/map.ts#assetClass`, `src/lib/plaid/map.ts#displayName`, `src/lib/plaid/map.ts#toAccountRows`, `src/lib/brief/facts.ts#isLiability`, `src/lib/market/logos.ts#SOURCE`, `src/lib/market/logos.ts#isSafePng`, `src/components/ThemeToggle.tsx#apply`, `src/components/drill/DrillHost.tsx#useDrill`, `src/components/CreditCards.tsx#cardName`, `src/app/budget/page.tsx#href`

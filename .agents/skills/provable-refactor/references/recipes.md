# Recipes: removing provability blockers

Each recipe is keyed by the blocker kinds `tools/pdd provability` reports (features.json). Every
recipe is a behaviour-preserving refactor: pin behaviour first (old vs new on random inputs).

## R1 money-as-cents  (number, float-math)
**Before:** `amount: number` dollars; `Math.round(x * 100) / 100` sprinkled around; `REAL` columns.
**After:** core type `Cents = bigint` (exact, unbounded); conversion only at the edges:
`toCents(n: number)` when reading the DB/API, `toDollars(c)` for display and JSON.
- Counts and indices that must stay `number` (array lengths, pagination) belong in the shell.
- Storage: keep `REAL` for now (convert on read), or migrate to `INTEGER` cents.
- Percentages/ratios: keep them as rationals `(num, den)` in the core, round once at display.
- The pinned test compares old dollars with new cents ÷ 100 (rounded to the cent).

## R2 aggregation-out-of-sql  (sql)
**Before:** `SELECT …, SUM(amount) … GROUP BY`, views with `CASE`/`COALESCE` that encode rules,
`ON CONFLICT … DO UPDATE SET x = …` that decides precedence.
**After:** SQL loads rows by key (`SELECT * FROM t WHERE user_id = ?`); the core computes
(`netWorth(rows)`, `effectiveTxn(txn, override)`, `applyRules(rules, txn, edit)`), and the shell
writes results back. The rule moves from SQL text into a proven function.
- Keep SQL where it is plain storage or where the data set is too large to load: then use pdd-sql
  (SQL subset semantics) for that statement instead.
- Indexes and constraints (`PRIMARY KEY`, `CHECK`) stay; state them as invariants the core
  preserves (PDD.DB `Preserves`, `KeysUnique`).

## R3 decision-from-effect  (async-io, io, library, env, random)
**Before:** a function that fetches, decides and writes, interleaved (`syncItem`).
**After:** `plan(state, inputs) → Plan` (pure, in the core) + `execute(plan)` (shell).
- Inputs are *values*: the pages Plaid returned, the rows read, `now`, a random seed, the config.
- The plan is data: rows to upsert/delete, the next cursor, errors to record.
- If the steps depend on each other's results (pagination, retries), use the effects feature:
  ports (an interface of async operations) + a monadic core function, so the orchestration is
  proven against stated assumptions about the ports.

## R4 errors-as-values  (exceptions)
**Before:** `throw new Error("…")` for validation; `try/catch` around logic.
**After:** `type Result<T> = { ok: true; value: T } | { ok: false; error: string }` in the core;
the shell turns `ok: false` into an HTTP error / thrown error for the framework. (With the
effects feature, `throw` inside an effectful core function becomes `Except`.)

## R5 inject-time  (time)
**Before:** `new Date()`, `Date.now()`, `toLocaleDateString("en-CA")`, `getMonth()` inside logic.
**After:** the core takes `now: Instant` (epoch milliseconds, bigint) and `tz` (an offset, or a
zone resolved by the shell) and uses the dates prelude: `LocalDate` (days since epoch), `ymd`,
`addDays`, `addMonths` (clamped), `monthEnd`, `dayOfWeek`, ISO formatting/parsing.
- Comparisons of ISO strings (`"2026-11-01" <= d`) become `LocalDate` comparisons.

## R6 regex-subset  (regex, strings)
**Before:** `/^\d+(\.\d{1,2})?$/.test(v)`, `.replace(/,(?=\d{3})/g, "")`, `.toLowerCase()`.
**After:** regexes in the supported subset (literals, classes, `* + ? {m,n}`, `|`, groups,
anchors; no lookaround or backreferences) used with `.test`; string prelude for trim, case
(ASCII), split, slice, padStart. Rewrite lookarounds as explicit scanning (a small loop over
characters) or two regex tests.

## R7 loops-as-folds  (loops, mutation, recursion)
**Before:** `for (let i = 0; …)`, `while`, `break`, `arr.push(...)` in a loop, `obj.x = …`.
**After:** `for (const x of xs)` updating `let` accumulators (→ `List.foldl`), `map/filter/reduce`,
spreads instead of `push`, `{ ...o, x }` instead of field assignment. Early exit → `find`/`some`,
or a flag accumulator. Recursion → a fold over an explicit list, or (feature) recursion with a
decreasing measure.

## R8 maps-as-keyed-lists  (collections)
**Before:** `new Map()`, `m.set(k, v)`, `m.get(k)`, `new Set`.
**After:** a keyed list `readonly { key: K; value: V }[]` with prelude helpers (`lookup`, `upsert`,
`groupBy`), or (feature) Map/Set mapped to finite maps in Lean. Keys must be primitives.

## R9 format-at-the-edge  (format)
**Before:** `toFixed`, `toLocaleString`, `Intl.NumberFormat` inside logic.
**After:** the core returns cents/values; formatting happens in UI/shell only.

## R10 null-to-undefined  (nullable)
**Before:** `string | null`, `x?.y`, `x!`.
**After:** `T | undefined` (→ `Option`), narrowing by `if (x === undefined) return …` or a ternary;
bind a field to a const before testing it. DB `NULL` becomes `undefined` at the storage edge.

## R11 parse-dont-cast  (untyped)
**Before:** `as Foo`, `any`, `unknown` passed around, `JSON.parse(x) as T`.
**After:** validate at the edge into typed core values (`parseSnapshot` style), the core never
sees `unknown`; `as` only in the shell after validation.

## R12 small-syntax  (destructuring, oop)
**Before:** `function f({ a, b }: Args)`, `const [x, y] = …`, classes with methods.
**After:** named parameters / field access (`args.a`), plain data types + functions.

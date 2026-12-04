# findash: a real app, proven where it decides

finance-dashboard (a personal-finance web app: Plaid sync, budgets, net worth, multi-user with
encrypted vaults) refactored so that its decisions are code the proofs are about, not a model of
it. The app lives in its own repository; this directory holds its design, specs and proofs.

| Design doc | What it covers | Code |
|---|---|---|
| `design/findash.md` | the system design and rules Q1–Q10, proven on a model (`ts/findash`): where the bugs were found | `ts/findash` (model) |
| `design/findash_core.md` | first slice of the app's own code: sync planning, rules, disconnects | `ts/findash_core`, `sql/findash_core` |
| `design/findash_tenant.md` | multi-user isolation of the app's queries (T1–T3) | `sql/findash_tenant` |
| `design/findash_vault.md` | per-user encrypted vaults | (spec over PDD.Secrecy) |
| `design/findash_app.md` | the app's provable core (`src/core`) and its checked SQL: balances, tags, carried edits, P2P, search, sign-in, history | `ts/findash_app`, `sql/findash_app`, `sql/findash_shared` |

## Linking the app

`ts/findash_app/src`, `sql/findash_app` and `sql/findash_shared` are symlinks into a
finance-dashboard checkout (they are gitignored, so this repository never holds the app's code):

```bash
APP=/path/to/finance-dashboard
ln -s "$APP/src/core"   examples/findash/ts/findash_app/src
ln -s "$APP/sql"        examples/findash/sql/findash_app
ln -s "$APP/sql/shared" examples/findash/sql/findash_shared
tools/pdd extract findash_app          # the core, checked Node ≡ Lean
tools/pdd sql findash_app              # the SQL, checked against SQLite; regenerates the app's bindings
tools/pdd sql findash_shared
tools/pdd check
```

The extracted Lean (`Gen/TS/FindashApp.lean`, `Gen/SQL/FindashApp.lean`, …) is committed here, so
the proofs build without the app; re-extracting after an app change shows what moved.

# Finance app (M7, long-term goal) — vision and working notes

Status: tracking note, started 2026-12-01. Not yet a design doc in the pipeline; it becomes
`design/finance*.md` (several docs, one per component) when M7 starts. Update this file as
decisions are made.

## Goal
A personal-finance app built with PDD: users link bank accounts through the **Plaid API**, see
their **transactions** and **net worth**; data synced from Plaid is stored in a database that we
must keep **secure**. Backend: Node.js/TypeScript (recommended, see
[languages-survey.md](languages-survey.md)) or Kotlin/Spring Boot.

## Architecture sketch (to be turned into diagrams in the design docs)
```mermaid
flowchart LR
  U[User / web client] -->|session| API[HTTP API]
  API -->|link token, exchange| PL[Plaid client]
  PL -->|accounts, transactions| SY[Sync engine]
  SY -->|upserts| DB[(Postgres, encrypted fields)]
  API -->|queries| CORE[Verified core]
  CORE -->|reads| DB
  KMS[Key management] -->|data keys| DB
```
- **Verified core (tier P, pdd-ts):** money arithmetic (integer cents, `bigint`, per-currency),
  net worth (assets − liabilities by account type), transaction views (filter/sort/aggregate by
  period and category), sync reconciliation (Plaid `added/modified/removed` cursors applied
  idempotently: no duplicates, removed stay removed, final state = Plaid's view), authorization
  policy (a user only ever sees their own items).
- **Protocol models (PDD.LTS):** Plaid item lifecycle (link → active → login-required → revoked),
  sync cursor protocol, session/token lifecycle; safety + liveness ("every webhook is eventually
  processed" under fairness).
- **Trusted shell (tier T):** HTTP server, Plaid SDK calls, Postgres driver, crypto library;
  tested (integration + mutants), kept small.

## Security requirements to elicit (draft list)
- Plaid `access_token`s encrypted at rest (envelope encryption, key outside the DB), never logged,
  never returned to the client.
- Tenant isolation: every query is scoped to the authenticated user (model: no state where user A
  reads B's rows); row-level security in Postgres as defense in depth.
- Webhook authenticity (Plaid JWT verification) and replay protection (cf. cmdlink sequence numbers).
- Idempotent sync: replayed or reordered webhooks never duplicate or resurrect transactions.
- Deletion: unlinking an item removes its tokens and (per retention policy) its data.
- Least data: store only fields the views need; PII inventory.
- Audit log of sensitive actions; rate limits on link/exchange endpoints.

## Open questions (for the M7 elicitation)
- Node vs Kotlin final call; hosting; which Plaid products (Transactions, Balance, Investments?).
- Multi-currency net worth: convert (rates source?) or report per currency?
- Pending transactions: count in net worth / views or not?
- Retention after unlink; account sharing between household members?

## Prerequisites in the framework (tracked in TASKS M7)
- pdd-ts backend (tier P for TS) — started 2026-12-01 with `ts/ledger`, a preview of the core.
- Conformance runner for Kotlin (tier C), in case Kotlin is chosen.
- Database/state modelling: tables as finite maps in Lean, queries as functions; tenant isolation
  as an invariant.

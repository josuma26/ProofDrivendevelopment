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
- pdd-ts backend (tier P for TS) — v0 done 2026-12-01: `ts/ledger` (net worth, spending, sync reconciliation) 11/11 proven. v1 needs (T7.0b): division with explicit zero handling, optional values, generics, imports.
- Conformance runner for Kotlin (tier C) — done: `kotlin/ledger` conforms to the same model. If Kotlin is chosen, the core stays tier C unless a Kotlin subset extractor is built.
- Database/state modelling — done 2026-12-02: `PDD.DB` + `ts/store` (15/15 proven: isolation, secrets, integrity, complete unlink, write authorisation).
- pdd-ts v1 — done 2026-12-02 (imports, Option, guarded division, loops, generics); `ts/budget` 7/7 proven.
- **Next for M7**: design docs for the Plaid item lifecycle and sync protocol (PDD.LTS + liveness: every webhook eventually processed), the HTTP API shell (tier T), and the elicitation of the open questions above.

# Finance dashboard (maxly/finance-dashboard)

Design reconstructed from the code at commit `c972b68`, revised with the owner (2026-12-02): the
app becomes a server-side service with an API for many users, and Coinbase is synced through its
API like Plaid. Statements are what the app must guarantee. The rules marked **(Q1)…(Q10)** came
out of the review of the current code; Q1–Q5, Q7, Q9 and Q10 are suspected bugs in it. Out of scope for now: the portfolio advisor, the morning brief,
recurring-charge detection heuristics, live market data, and the UI's look.

## Purpose
A personal-finance service: each user signs in and sees their net worth, balances, holdings,
transactions, spending and budgets. Data comes from Plaid (banks, cards, brokerages), from
Coinbase (crypto) through its API, and from values the user types in (homes, cars, loans). The
service runs on a server with one database for all users, and the web client talks to it only
through its API.

## Components

```mermaid
flowchart LR
  BR[Web client] -->|authenticated requests| AU[Authentication]
  AU -->|user id| API[Service API]
  API -->|link, exchange, sync, remove| PL[Plaid]
  API -->|connect, sync| CB[Coinbase]
  API -->|reads and writes for that user| DB[(Database)]
  KM[Key management] -->|encrypts tokens and keys| DB
  DB -->|reads| VW[Views: dashboard, month, drill-downs]
  VW -->|figures| API
  MK[Market data] -->|ticker prices| DB
```

- **Web client** shows figures computed by the service; it never computes money itself.
- **Authentication** establishes which user a request comes from; nothing else is trusted for it.
- **Service API** links, syncs and disconnects Plaid and Coinbase connections, and edits
  transactions, rules, budgets, pay and hand-entered assets, always for the authenticated user.
- **Views** compute everything shown from that user's data.
- **Key management** holds the key that encrypts stored access tokens and API keys, outside the
  database.
- **Market data** receives ticker symbols only.

## Data and conventions
- An **account** has a stable id, an institution, a name and a type: checking, savings,
  brokerage, retirement, crypto, credit card, loan, other, property, vehicle or valuables.
  **Credit cards and loans are liabilities**; every other type is an asset.
- A **snapshot** is a point in time with a source (plaid, a JSON file, manual). It records a
  balance for some accounts and optionally their holdings. An account's balance is always stored
  as a positive amount owed for liabilities.
- A **holding** is a position in one account: symbol, asset class (cash, stocks, crypto, bonds,
  other, property), quantity, value and optionally price and cost basis.
- A **transaction** belongs to an account and has a date, a description, an amount (negative is
  money out), a category, a merchant and whether it is still pending.
- Money is in US dollars; figures are shown rounded to the cent. **(Q8)** Every figure is exact to
  the cent: summing and rounding never change a total by a cent.

## Users and the API
- Every account, snapshot, holding, transaction, edit, rule, tag, budget, connection and pay
  profile belongs to exactly one user.
- Every API request is authenticated; a request without a valid session is refused.
- **Isolation (reads)**: what the API returns to a user depends only on that user's data.
- **Isolation (writes)**: nothing a user does changes another user's data.
- Ids in requests (a transaction, a rule, a connection) only ever refer to the requesting user's
  own rows: someone else's id behaves exactly like an id that does not exist.

## Coinbase
- A user connects Coinbase with read-only API credentials, stored encrypted like Plaid tokens.
  The service never places orders or moves funds.
- **Syncing** Coinbase is deterministic: it reads the user's portfolios, balances and prices from
  the Coinbase API and records one snapshot, with one account per portfolio (id
  `coinbase-<portfolio>`) and a holding per asset. Stablecoins (USDC and similar) are cash.
- The same Coinbase money is never counted twice: a Coinbase account linked through Plaid is not
  counted while Coinbase is connected directly.

## Balances and net worth
- Each account's current balance is its balance in the latest snapshot that includes it (by
  time, then by insertion order). A snapshot that leaves an account out does not change it.
- **Net worth** is the total of the current balances of asset accounts minus the total of the
  current balances of liability accounts. **(Q1)** Accounts of a disconnected connection no
  longer count (their history up to the disconnect stays), so reconnecting the same institution
  never counts the same money twice.
- **Net worth history** has one point per local calendar day that has a snapshot: the net worth
  at the end of that day, where every account carries its latest balance up to that moment.
- The **allocation** splits assets by asset class: an account with holdings contributes each
  holding's value to its class and, when its balance is larger than its holdings, the difference
  as cash; an account without holdings contributes its balance to its type's default class
  (checking and savings → cash, brokerage and retirement → stocks, crypto → crypto, property,
  vehicle and valuables → property, other → other). **(Q7)** The allocation always adds up to
  total assets: money borrowed against positions (margin) and overdrafts net against cash, and a
  class that nets below zero (which a chart can't draw) is reported as a separate offset, so the
  slices plus the offset equal total assets.
- **Hand-entered assets and loans** are ordinary accounts whose ids start with `manual-`. Saving
  a value adds a snapshot (so history keeps old values); the value must be between $0 and $1B.
  Deleting one removes it and its whole history, including from past net worth.

## Plaid connections

```mermaid
stateDiagram-v2
  [*] --> Linked: exchange public token
  Linked --> Linked: sync succeeds
  Linked --> Failing: sync fails (error recorded)
  Failing --> Linked: sync succeeds
  Failing --> Linked: reconnect in update mode
  Linked --> [*]: disconnect
  Failing --> [*]: disconnect
```

- **Linking** exchanges a public token for an access token and stores it encrypted. Linking an
  item that is already stored replaces only its token (its sync position is kept).
- **Syncing** an item:
  1. records one snapshot with the balance of each of its accounts. An account for which Plaid
     reports no balance at all is left out, so its last known balance stands instead of a false $0;
  2. attaches holdings to their accounts, merging positions of the same symbol within an account
     (quantities and values add; cost basis adds only if every part has one);
  3. fetches transaction changes since the stored cursor, page by page, and applies all of them
     together with the new cursor at once, or none (if Plaid reports a change during paging, it
     starts again from the stored cursor, at most 3 extra times);
  4. records the sync time and clears the error, or records the error.
- **Applying transaction changes**: added and modified transactions are stored (replacing the
  stored version), removed ones are deleted. When a pending charge posts, the user's edits and
  tags on the pending transaction move to the posted one; edits already on the posted one win.
  **(Q10)** This holds whether the posted charge arrives in the same sync as the pending one's
  removal or in a later one.
- **(Q2)** No transaction is lost: every transaction Plaid reports is stored, or the cursor does
  not move past it.
- **(Q9)** A connection is identified by the connection itself, never by its institution's name:
  two connections to institutions with the same name are never mixed up.
- Transactions are stored with money out negative (Plaid reports money out as positive).
- **Disconnecting** revokes the access token at Plaid and deletes it locally; past balances and
  transactions are kept for history.

## Transactions as the user sees them
- A transaction's **edits** (category, merchant name, excluded, note, the user's share of a split
  purchase) are kept apart from the bank's data, so a sync never overwrites them.
- **Manual edits beat rules.** A rule matches transactions whose merchant or description contains
  its text (ignoring case), optionally within an amount range; it can set a category, a merchant
  name, exclusion and tags. **Later rules win over earlier ones**, field by field: **(Q3)** a rule
  changes only what it sets, so a later rule that sets a category does not undo an earlier rule's
  exclusion. Person-to-person payments
  (Venmo, Zelle, …) are classified first, so rules and edits override them.
- A **split purchase** records the user's share, between $0 and the full charge; only the share
  counts as the user's spending. **(Q4)** The share counted is never more than the charge, also
  after the bank changes the amount.
- An **excluded** transaction counts nowhere in spending, income or budgets.

## Spending, budgets and the month
- **Spending** is the money out of non-excluded transactions, except income, transfers, loan
  payments and credit-card payments; in the person-to-person category money coming back is
  subtracted (only the net counts).
- A **budget** is a monthly amount (≥ $0) per spending category; for a year it is twelve times
  that.
- **The month (or year)** shows income received, income still expected, spent, bills still due,
  saved, invested, and **what's left** = income received + income still expected − spent − bills
  still due − saved − invested. Income still expected and bills still due are only shown for the
  period containing today.
- **Drill-downs**: tapping a figure lists what it is made of, and the listed amounts (with their
  sign) plus any adjustments **add up to the figure tapped**, exactly to the cent **(Q6)**.

## Input validation
- Typed dollar amounts accept forms like `$1,250.50`, `1250` or `12.5`: non-negative, at most two
  decimals, below $1B; anything else (such as `1e5` or `0x10`) is rejected. Percents are 0–100.
  **(Q5)** Budget amounts follow the same rule, and invalid input is reported, not ignored.
- Every value that reaches the database from a form or request is validated first.

## Security and privacy
- Every request is authenticated and every query is scoped to the authenticated user (see Users).
- Every request that changes data must come from the service's own web client: requests without
  an Origin header, or from another origin, are refused.
- Plaid access tokens and Coinbase API keys are encrypted at rest with a key kept outside the
  database; they are never logged, never returned by the API, and never sent anywhere except to
  Plaid or Coinbase respectively.
- Outbound calls other than Plaid send ticker symbols only, never quantities, values or accounts.

## Review log
Questions raised on the code at `c972b68` and their outcome (the owner judged Q1–Q10 to be bugs;
each is now a rule above and is checked against the code in `notes/findash-bugs.md`):
Q1 disconnected accounts still count · Q2 transactions lost when an account has no balance ·
Q3 later rule resets exclusion · Q4 split share above the charge · Q5 loose budget parsing ·
Q6 drill-down totals off by a cent · Q7 allocation ≠ assets · Q8 floating-point money ·
Q9 connections matched by institution name · Q10 edits lost when a charge posts in a later sync.
The current code is single-user: it has no notion of users at all, so the isolation rules are new
work for the server version, not bugs in the local app.

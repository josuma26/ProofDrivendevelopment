# Store

The database layer of the finance app (M7, see notes/finance-app.md): the users' linked bank
logins (Plaid **items**), their accounts and their transactions, and the operations the API
performs on them. The code is TypeScript (`ts/store`): the database is a value and every
operation is a function of it and of the **authenticated user** making the request.

## Tables
- **Items**: an id, the user who linked it, the Plaid access token, a status (active, login
  required, revoked) and the sync cursor.
- **Accounts**: an id, the user, the item it came from, a type and a balance in cents.
- **Transactions**: an id, the user, the item, the account, an amount in cents and whether it is
  pending.

A user's data is the rows of the three tables that carry that user's id.

## Integrity
Item ids are unique. Every account and every transaction belongs to an existing item of the same
user. Every operation keeps this true.

## Operations
- **Link** a new item for the user. An item id that already exists, whoever owns it, is refused and
  nothing changes.
- **Unlink** one of the user's items: the item and its access token are deleted, together with
  every account and transaction of that item.
- **Set the status** of one of the user's items.
- **Put accounts**: replace the accounts of one of the user's items with fresh ones. The stored rows
  always carry the user's and the item's ids, whatever the input says. Nothing changes if the user
  does not own the item.
- **Sync transactions** of one of the user's active items: remove the removed ids, store the
  added transactions (replacing older versions) and remember the next cursor. Nothing changes if
  the user does not own an active item with that id.
- **Queries**: the user's items (id and status only), accounts, transactions and net worth (assets
  minus credit and loan balances).

## Security
- **Isolation (reads)**: what a query returns to a user depends only on that user's data; other
  users' data could be deleted without changing the answer.
- **Isolation (writes)**: an operation by one user never changes another user's data.
- **Secrets**: access tokens never reach a client: the answer to every query is the same whatever
  the stored tokens are.
- **Unlinking is complete**: after unlinking, nothing of that item remains for the user.

# Ledger

The core of a personal-finance app (preview of M7, see notes/finance-app.md): from the accounts and
transactions a bank aggregator (Plaid) reports, compute a user's net worth and spending, and keep
the stored transactions in step with the aggregator's sync feed. The code is TypeScript
(`ts/ledger`), verified through the pdd-ts backend.

## Data
Money amounts are whole cents, exact integers of any size.

- An **account** has an id, a type and a balance. The types are depository, credit, loan and
  investment. Credit and loan accounts are **liabilities**; depository and investment accounts are
  **assets**. A liability's balance is the amount owed.
- A **transaction** has an id, the id of its account, an amount, whether it is still pending, and a
  category. A positive amount is money leaving the account; a negative amount is money coming in
  (a refund or income).

## Views
- **Net worth** is the total balance of all asset accounts minus the total balance of all
  liability accounts.
- Linking another set of accounts adds its net worth: the net worth of two sets of accounts
  together is the sum of their net worths.
- **Spending** in a category is the total of the posted (not pending) transactions in that
  category that take money out. Pending transactions, refunds and income do not count, so spending
  is never negative.

## Sync
The aggregator sends changes as pages. A page lists added transactions, modified transactions and
the ids of removed transactions. A page never mentions the same transaction id twice (not twice in
one list, and not in two lists).

Applying a page to the stored transactions:
- a removed transaction is no longer stored;
- every added or modified transaction that is not also removed is stored, in its new version;
- every stored transaction the page does not mention stays as it was;
- nothing else is stored: every stored transaction was stored before or comes from the page.

Webhooks can be delivered twice, so applying the same page twice must give the same result as
applying it once. If the stored transactions have distinct ids, they still have distinct ids
after applying a page.

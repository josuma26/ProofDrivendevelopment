# finance-dashboard app core (src/core, the code that runs)

The provable core of maxly/finance-dashboard (`src/core/`, branch pdd/design-and-fixes), linked
here as `ts/findash_app`. The rules are those of the system design (design/findash.md), now about
the app's own code rather than a model of it. Amounts are whole cents.

- The dashboard counts only open accounts: an account whose connection was disconnected (closed)
  changes none of the dashboard's totals or its allocation.
- The allocation slices plus the allocation offset (classes that net below zero) add up exactly to
  total assets.
- Only connections that own an open brokerage or retirement account get an investments refresh.
- A sync never loses a transaction: every added transaction of a known account is written, and is
  deleted only if the same sync removes it.
- When a posted charge arrives together with (or after) its pending charge, the user's edits move
  to the posted charge, and the pending charge's edits are not parked.
- A removed charge whose posted charge has not arrived keeps its edits parked, so they are not lost.
- Rules never touch a transaction the user edited by hand: its override stays as it was and rules
  add no tags to it.
- Rules never un-exclude a transaction: its `excluded` value never decreases.
- On a transaction without edits, the result is excluded exactly when some matching rule excludes.
- The sync's writes keep that promise in the database: after the rows of one sync are written and
  the removed ones deleted (through the app's checked queries), every added transaction of a known
  account that the sync did not remove has a row in the transactions table.
- The amount a split charge counts for (the user's share) is never more money out than the charge
  itself, also after the bank lowers the charge.
- A Plaid snapshot records the balance of each account for which Plaid reports a balance (its
  current balance, else its available one), and leaves out an account with no balance at all, so
  its last known balance stands instead of a false $0.
- Positions of the same symbol within an account are merged: values add, and the cost basis adds
  only if every part has one (otherwise it is unknown). Every position belongs to a merged one.
- Transactions are stored with money out negative (Plaid reports money out as positive); paying
  your own credit card is its own category.
- Spending is the money out of non-excluded transactions, except income, transfers, loan payments
  and credit-card payments; in the person-to-person category money coming back is subtracted.
- An excluded transaction counts nowhere in the month's figures.
- The month's spending by category adds up exactly to the month's spending.
- What's left = income received + income still expected − spent − bills still due − saved −
  invested; saved is the savings activity listed for it minus the bills still due from savings.
- Drill-downs (Q6): tapping one of the month's figures lists what it is made of, and the listed
  amounts (with their sign) plus any adjustments add up exactly to the figure tapped.
- Every place that shows spending (budget page, cash flow, calendar, alerts) uses the same
  definition as the month: spending over a day or a month is the month view's spending on the
  transactions of that day or month.
- Spending by merchant adds up exactly to spending.
- A suggested monthly budget is the average spending of three months, rounded up to a multiple of $10.
- The large-charge alert lists exactly the spending transactions of at least the alert amount.
- Drill-downs (Q6) for accounts: the accounts listed for net worth, assets or what you owe add up
  exactly to the dashboard's net worth, assets or liabilities.
- Net worth history has one point per local calendar day, in date order. Each day's point is the
  net worth right after that day's last change: the sum of every account's latest balance at that
  moment, where an account's latest balance is its last recorded balance, and a closed account counts
  for nothing. Events later that day that change nothing leave the point as it is.
- Drill-downs (Q6) on the Assets tab: the classes listed for total assets, plus an adjustment for
  classes that net below zero, add up exactly to total assets; each class's holdings add up exactly
  to the class.
- The advisor's and the daily brief's figures agree with the app: their net worth, assets and
  debts are the dashboard's, their invested total is the investment accounts' drill-down total,
  and their spending (per day, per month, by category) is the month view's spending.

## Balances and tags

- Each account's current balance is its balance in the latest snapshot that includes it (by time,
  then by insertion order): there is exactly one current balance for each account that has any
  balance, it is one of that account's recorded balances, and no recorded balance of that account
  is later.
- Tags compare ignoring case (by their lower-case key). The totals per tag count each tagged
  transaction once, under its tag's key: a tag's spending is the spending (the month view's
  definition) of its transactions in the period, and there is one total per tag key in use.

## Carrying edits

- When a pending charge posts, edits already on the posted charge win: its override is left
  exactly as it was.
- An edit leaves the pending charge only by landing on the posted charge: when the posted charge
  has no override, the pending charge's override becomes the posted charge's, and the pending
  charge keeps none.
- Tags merge by key: every tag key on the pending charge ends up on the posted charge, and the
  posted charge keeps all its own tags.
- The writes are exactly the decisions: writing the planned operations in order (an override or
  tag that already exists is left alone, as the queries do) gives the overrides and tags the
  planner decided.

## Person-to-person payments

- The person-to-person classifier never touches a transaction the user edited by hand: it neither
  labels it nor clears its label.
- Clearing an outdated person-to-person label loses no edit: it only clears an override that is
  exactly that label (set by the classifier, nothing else in it).
- Money to or from a brokerage or exchange is never a person-to-person payment.

## Search and reports

- A search with no filters lists every transaction; a tag filter compares by the tag's key
  (ignoring case), listing exactly the transactions that carry it.
- A report's years are exactly the years of its transactions, newest first, each once.

## Sign-in

Users sign in with an email and a password; a session token in a cookie keeps them signed in. The
cryptography (scrypt with a fresh random salt per password, 256-bit random session tokens stored
only as their SHA-256, constant-time comparison) is in the shell and assumed correct; these rules
are about the decisions.

- A session token signs in only the user it was issued to, and only until it expires: whoever
  presents a token is the user of a stored session with exactly that token's hash that has not
  expired. With a collision-free token hash, that means the very token issued for that session.
- An unknown email and a wrong password are indistinguishable: they get the same answer, and in
  both cases the password is checked against exactly one stored hash (a dummy one for an unknown
  email), so they cost the same work.
- A user is signed in only when the password matched their own stored hash and the email has had
  fewer than ten failed attempts in the window.
- An attempt counts as a failed attempt only when its password was checked and did not sign
  anyone in: attempts refused because of the limit don't count, so retrying can't keep an email
  locked beyond the window.
- Signing up never touches an account someone has claimed: an email already in use is refused,
  the unclaimed owner of a single-user database is claimed by the first sign-up, and otherwise a
  new user is created.
- A password is accepted when it has between 12 and 256 characters.


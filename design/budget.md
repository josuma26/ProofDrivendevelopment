# Budget

Budgets for the finance app (M7, see notes/finance-app.md): a user sets a monthly spending limit
per category and sees how much of each is used. The code is TypeScript (`ts/budget`) and uses
the ledger's transactions (design/ledger.md).

## Rules
- A budget has a category and a limit in cents.
- What was **spent** in a category is counted exactly like the ledger's spending: posted (not
  pending) transactions in that category that take money out.
- The **percent used** is the spent amount as a whole percentage of the limit, rounded down. A
  budget whose limit is not positive has no percent.
- A budget is **over** when what was spent reaches its limit and something was spent. It is
  **near** when it is not over, the limit is positive and at least 80% of it is used. Otherwise it
  is **under**.
- Each line of the budget report shows the category, the amount spent, the limit, the percent
  used and the status.
- The money **remaining** in a category is the limit of the first budget for that category minus
  what was spent there; without a budget for the category there is nothing remaining to show.
- The **average** of some amounts is their total divided by how many there are, rounded toward
  zero; there is no average of no amounts.

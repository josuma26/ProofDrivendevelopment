# finance-dashboard app core (src/core, the code that runs)

The provable core of maxly/finance-dashboard (`src/core/`, branch pdd/design-and-fixes), linked
here as `ts/findash_app`. The rules are those of the system design (design/findash.md), now about
the app's own code rather than a model of it. Amounts are whole cents.

- The dashboard counts only open accounts: an account whose connection was disconnected (closed)
  changes none of the dashboard's totals or its allocation.
- The allocation slices plus the allocation offset (classes that net below zero) add up exactly to
  total assets.
- Only connections that own an open brokerage or retirement account get an investments refresh.

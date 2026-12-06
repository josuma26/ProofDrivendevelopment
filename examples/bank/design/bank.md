# bank: money movements in OCaml on a SQLite database

The bank keeps accounts in a SQLite database (`sql/bank`): each account has an id and a balance in
cents, and the database refuses a negative balance. The operations are written in OCaml
(`ocaml/bank`) against the queries of `sql/bank`, through the generated OCaml binding. Each
operation runs in one database transaction: when it fails, nothing it wrote is kept.

## Operations

- A deposit adds a positive amount to an account's balance.
- A withdrawal takes a positive amount from an account's balance, when the balance covers it.
- A transfer withdraws an amount from one account and deposits it into another.

## Rules

**Transfers keep the money.** A transfer that succeeds leaves the total of all balances unchanged.

**No transfer to the same account.** A transfer from an account to itself is refused with "same
account".

**Amounts are positive.** A deposit or withdrawal of an amount that is zero or negative is refused
with "amount must be positive".

**No overdraft.** A withdrawal from an account whose balance is smaller than the amount is refused
with "insufficient funds".

**Integers that do not fit are refused.** Balances are OCaml `int`s (63 bits) while SQLite stores
64-bit integers: an operation that reads a balance an OCaml `int` cannot hold is refused, never
wrapped around.

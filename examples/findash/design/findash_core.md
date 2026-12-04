# finance-dashboard core over SQL (verification slice)

The first slice of finance-dashboard's logic proven as code rather than as a model: TypeScript
core functions (`ts/findash_core/src/core.ts`) over the SQL queries in
`sql/findash_core/queries.sql`. The rules come from the system design (design/findash.md).

- Disconnecting a connection closes its accounts and deletes it; afterwards no open account
  belongs to that connection.
- Categorisation rules write their verdicts as overrides with source `rule`. A rule never changes
  an override the user made by hand (any other source), and it never un-excludes a transaction: a
  transaction's `excluded` flag never decreases when rules are applied.

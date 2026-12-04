# finance-dashboard for many users (the checked queries)

The multi-user server of maxly/finance-dashboard (docs/system-design.md, "Users and the API"):
one database for all users, every row belongs to exactly one user, and every request runs for the
authenticated user. The database code is the app's checked queries (sql/findash_app), rewritten
for a schema where every table has a `user_id` (sql/findash_tenant). The user a query runs for is
its `:user` parameter, which the server takes from the authenticated session.

- Isolation (reads): what a query returns to a user depends only on that user's data; other users'
  data could be deleted without changing the answer.
- Isolation (writes): nothing a user does changes another user's data.
- Ids in requests only ever refer to the requesting user's own rows: someone else's id behaves
  exactly like an id that does not exist. Adding, changing or deleting a transaction or an edit
  succeeds or fails, and leaves the user's own data, exactly as it would if no other user existed.

-- The queries of sql/findash_app (finance-dashboard's src/core), scoped to the requesting user
-- (:user, which the server takes from the authenticated session, never from the request).

-- name: knownAccounts
SELECT id FROM accounts WHERE user_id = :user

-- name: upsertTxn
INSERT INTO transactions (user_id, id, account_id, date, description, amount_cents, category, merchant, pending)
VALUES (:user, :id, :account_id, :date, :description, :amount_cents, :category?, :merchant?, :pending)
ON CONFLICT (user_id, id) DO UPDATE SET
  account_id = excluded.account_id, date = excluded.date, description = excluded.description,
  amount_cents = excluded.amount_cents, category = excluded.category, merchant = excluded.merchant,
  pending = excluded.pending

-- name: deleteTxn
DELETE FROM transactions WHERE user_id = :user AND id = :id

-- name: ruleOverride
INSERT INTO txn_overrides (user_id, txn_id, category, merchant, excluded, source)
VALUES (:user, :txn, :category?, :merchant?, :excluded, 'rule')
ON CONFLICT (user_id, txn_id) DO UPDATE SET
  category = excluded.category, merchant = excluded.merchant, excluded = excluded.excluded
WHERE txn_overrides.source = 'rule'

-- name: setNote
UPDATE txn_overrides SET note = :note? WHERE user_id = :user AND txn_id = :txn

-- name: shownAmount
SELECT t.id, CASE WHEN o.my_share_cents IS NOT NULL AND t.amount_cents < 0 THEN 0 - MIN(o.my_share_cents, 0 - t.amount_cents) ELSE t.amount_cents END AS amount_cents, t.amount_cents AS original_cents
FROM transactions t LEFT JOIN txn_overrides o ON o.user_id = :user AND o.txn_id = t.id
WHERE t.user_id = :user

-- name: periodTxns
SELECT t.id, t.date, CASE WHEN o.my_share_cents IS NOT NULL AND t.amount_cents < 0 THEN 0 - MIN(o.my_share_cents, 0 - t.amount_cents) ELSE t.amount_cents END AS amount_cents, COALESCE(o.category, t.category) AS category, COALESCE(o.excluded, 0) AS excluded, COALESCE(o.merchant, t.merchant) AS merchant, t.description, a.type AS account_type
FROM transactions t LEFT JOIN txn_overrides o ON o.user_id = :user AND o.txn_id = t.id JOIN accounts a ON a.user_id = :user AND a.id = t.account_id
WHERE t.user_id = :user AND t.date >= :start AND t.date <= :end

-- name: openAccounts
SELECT id, type, item_id FROM accounts WHERE closed = 0 ORDER BY id

-- name: spentByCategory
SELECT COALESCE(o.category, t.category) AS category, SUM(t.amount) AS total
FROM transactions t LEFT JOIN txn_overrides o ON o.txn_id = t.id
WHERE COALESCE(o.excluded, 0) = 0 AND t.amount < 0
GROUP BY COALESCE(o.category, t.category)

-- name: shownAmount
SELECT t.id, CASE WHEN o.my_share IS NOT NULL AND t.amount < 0 THEN 0 - o.my_share ELSE t.amount END AS amount
FROM transactions t LEFT JOIN txn_overrides o ON o.txn_id = t.id

-- name: ruleOverride
INSERT INTO txn_overrides (txn_id, category, excluded, source) VALUES (:txn, :category, :excluded, 'rule')
ON CONFLICT (txn_id) DO UPDATE SET category = COALESCE(excluded.category, txn_overrides.category),
  excluded = MAX(excluded.excluded, txn_overrides.excluded)
WHERE txn_overrides.source = 'rule'

-- name: closeItemAccounts
UPDATE accounts SET closed = 1 WHERE item_id = :item

-- name: deleteItem
DELETE FROM plaid_items WHERE item_id = :item

-- name: setBudget
INSERT INTO budgets (category, amount) VALUES (:category, :amount)
ON CONFLICT (category) DO UPDATE SET amount = excluded.amount

-- name: countTxns
SELECT COUNT(*) AS n, SUM(amount) AS total, MIN(amount) AS lo, MAX(amount) AS hi FROM transactions WHERE pending IN (0, 1)

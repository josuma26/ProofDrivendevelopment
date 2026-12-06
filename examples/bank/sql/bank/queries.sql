-- name: balanceOf
SELECT balance FROM accounts WHERE id = :id

-- name: allAccounts
SELECT id, balance FROM accounts ORDER BY id

-- name: openAccount
INSERT INTO accounts (id, balance) VALUES (:id, 0)

-- name: setBalance
UPDATE accounts SET balance = :balance WHERE id = :id

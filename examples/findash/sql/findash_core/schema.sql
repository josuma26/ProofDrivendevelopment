-- finance-dashboard's core tables, in the pdd-sql subset (amounts in integer cents)
CREATE TABLE IF NOT EXISTS plaid_items (
  item_id           TEXT PRIMARY KEY,
  institution_name  TEXT NOT NULL,
  cursor            TEXT
);
CREATE TABLE IF NOT EXISTS accounts (
  id         TEXT PRIMARY KEY,
  item_id    TEXT REFERENCES plaid_items(item_id) ON DELETE CASCADE,
  type       TEXT NOT NULL,
  closed     INTEGER NOT NULL DEFAULT 0
);
CREATE TABLE IF NOT EXISTS transactions (
  id          TEXT PRIMARY KEY,
  account_id  TEXT NOT NULL REFERENCES accounts(id) ON DELETE CASCADE,
  amount      INTEGER NOT NULL,
  category    TEXT,
  pending     INTEGER NOT NULL DEFAULT 0
);
CREATE TABLE IF NOT EXISTS txn_overrides (
  txn_id    TEXT PRIMARY KEY REFERENCES transactions(id) ON DELETE CASCADE,
  category  TEXT,
  excluded  INTEGER NOT NULL DEFAULT 0,
  my_share  INTEGER,
  source    TEXT NOT NULL DEFAULT 'manual'
);
CREATE TABLE IF NOT EXISTS budgets (
  category  TEXT PRIMARY KEY,
  amount    INTEGER NOT NULL CHECK (amount >= 0)
);
CREATE INDEX IF NOT EXISTS idx_txn_account ON transactions(account_id);

-- pdd-sql: tenant user_id
-- finance-dashboard's checked tables for the multi-user server (docs/system-design.md, "Users and
-- the API"): every row belongs to one user, and every key and foreign key includes the user, so
-- ids are per user (another user's id behaves like an id that does not exist). PDD.Tenancy proves
-- the isolation rules for every query in queries.sql.
CREATE TABLE accounts (
  user_id      TEXT NOT NULL,
  id           TEXT NOT NULL,
  institution  TEXT NOT NULL,
  name         TEXT NOT NULL,
  type         TEXT NOT NULL,
  item_id      TEXT,
  closed_at    TEXT,
  PRIMARY KEY (user_id, id)
);
CREATE TABLE transactions (
  user_id       TEXT NOT NULL,
  id            TEXT NOT NULL,
  account_id    TEXT NOT NULL,
  date          TEXT NOT NULL,
  description   TEXT NOT NULL,
  amount_cents  INTEGER NOT NULL,
  category      TEXT,
  merchant      TEXT,
  pending       INTEGER NOT NULL DEFAULT 0,
  PRIMARY KEY (user_id, id),
  FOREIGN KEY (user_id, account_id) REFERENCES accounts (user_id, id)
);
CREATE TABLE txn_overrides (
  user_id         TEXT NOT NULL,
  txn_id          TEXT NOT NULL,
  category        TEXT,
  merchant        TEXT,
  excluded        INTEGER NOT NULL DEFAULT 0,
  note            TEXT,
  source          TEXT NOT NULL DEFAULT 'manual',
  my_share_cents  INTEGER,
  PRIMARY KEY (user_id, txn_id),
  FOREIGN KEY (user_id, txn_id) REFERENCES transactions (user_id, id) ON DELETE CASCADE
);

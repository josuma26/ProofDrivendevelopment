-- bank: accounts with a balance in cents; a balance is never negative
CREATE TABLE IF NOT EXISTS accounts (
  id       TEXT PRIMARY KEY,
  balance  INTEGER NOT NULL CHECK (balance >= 0)
);

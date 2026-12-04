# finance-dashboard: prove everything provable (worklist)

Owner direction (2026-12-03): every query and decision proven where possible; classic unit and
integration tests minimized; temporary refactoring pins removed afterwards; then this repo is
reorganized into the framework plus examples/.

Inventory (finance-dashboard branch pdd/multi-user, 165 raw SQL statements outside the checked
queries; features per statement, a statement can have several): plain 48 · dynamic text 32 ·
shared database 29 · REAL / dollars 24 · AUTOINCREMENT tables 20 · DDL/migrations 17 · NOCASE
tags 12 · OR IGNORE/REPLACE 10 · market tables 10 · subqueries 9 · string functions 8 ·
group_concat/json 2 · window 1 · UNION 1 · date functions 1.

## Status (2026-12-04)
- Phase 1 done (schema v4, migration tested with a backup).
- Phase 3 done (finance-dashboard b235e98): 61 vault + 32 shared queries, all checked against
  SQLite (2,440 + 1,280 random cases) with tenancy theorems; no raw SQL outside the generated
  drivers, db.ts migrations and takeOwnerData, enforced by an ESLint rule.
- Phase 2 partly: latestBalances, tagKey, tagTotals in the core (extracted, conformance-checked,
  not yet proven); search/filters, P2P own-account match, year lists and the carry/park steps
  are still shell code over checked queries.
- Next: phase 4 proofs (latestBalances, tagTotals, carries), then phase 2 leftovers, then pins.

## Phases
1. **Schema v4 (vault and shared).** Random TEXT ids with (user_id, id) keys instead of
   AUTOINCREMENT (snapshots, txn_rules, advisor_reviews); txn_tags gets `tag_key` (lowercase,
   computed by the core) instead of COLLATE NOCASE; quantities and prices as integer micro-units,
   percents as basis points (holdings, pay_profile, quotes, monthly_prices).
2. **Logic into the provable core (pdd-ts)** instead of new SQL features: latest balance per
   account (the subqueries), transaction search and merchant/tag matching (string functions,
   group_concat), the own-account match for P2P (julianday), year lists (substr), carrying and
   parking edits (UPDATE/INSERT OR IGNORE/REPLACE → plan in the core, writes as checked upserts:
   closes G21).
3. **Every statement a checked query.** Vault: sql/queries.sql (tenant schema). Shared database:
   sql/shared/{schema,queries}.sql (users, sessions, vaults, inbox, plaid_links, login_failures,
   market data). Dynamic SQL → static queries with nullable parameters or core filtering. Code
   calls only the generated drivers; a lint fails on `prepare(`/`exec(` elsewhere (migrations in
   db.ts excepted and tested).
4. **Proofs** for the new core functions and queries (latest balance, search, carries, …); then
   remove test/legacy and the randomized old-vs-new pins, and tests a proof now covers.
5. **Repo reorganization**: framework (spec/PDD, tools/) + examples/<name>/{design, code, spec,
   proofs} for every example; findash material easy to reference from finance-dashboard.

## Inventory
| where | features | statement |
|---|---|---|
| src/app/advisor/page.tsx:63 | rowid | SELECT MAX(taken_at) AS t FROM snapshots WHERE user_id = ?` |
| src/app/api/plaid/items/[itemId]/route.ts:35 | plain | DELETE FROM plaid_items WHERE user_id = ? AND item_id = ?` |
| src/app/api/plaid/items/[itemId]/route.ts:37 | shared | DELETE FROM plaid_links WHERE user_id = ? AND item_id = ?` |
| src/app/budget/actions.ts:27 | real | SELECT id, merchant, description, category, amount_cents / 100.0 AS amount FROM transacti |
| src/app/budget/actions.ts:48 | plain | INSERT INTO txn_overrides (user_id, txn_id, category, merchant, excluded, note, my_share_ |
| src/app/budget/actions.ts:74 | rowid | INSERT INTO txn_rules (user_id, match, category, merchant, excluded, tags, amount_min_cen |
| src/app/budget/actions.ts:101 | plain | DELETE FROM txn_overrides WHERE user_id = ? AND txn_id = ?` |
| src/app/budget/actions.ts:102 | nocase | DELETE FROM txn_tags WHERE user_id = ? AND txn_id = ?` |
| src/app/budget/actions.ts:115 | rowid | DELETE FROM txn_rules WHERE user_id = ? AND id = ?` |
| src/app/budget/actions.ts:117 | plain | DELETE FROM txn_overrides WHERE user_id = ? AND source = 'rule'` |
| src/app/budget/actions.ts:118 | nocase | DELETE FROM txn_tags WHERE user_id = ? AND source = 'rule'` |
| src/app/budget/actions.ts:137 | orIgnore | INSERT OR IGNORE INTO recurring_ignored (user_id, merchant_key) VALUES (?, ?)` |
| src/app/budget/actions.ts:145 | plain | DELETE FROM recurring_ignored WHERE user_id = ?` |
| src/app/budget/recurring/page.tsx:37 | plain | SELECT COUNT(*) AS n FROM recurring_ignored WHERE user_id = ?` |
| src/lib/advisor/facts.ts:116 | subquery, window, rowid, real |  WITH ranked AS ( SELECT b.account_id, b.balance_cents / 100.0 AS balance_usd, s.id AS sn |
| src/lib/advisor/facts.ts:154 | real |  SELECT symbol, name, asset_class, value_cents / 100.0 AS value_usd, cost_basis_cents / 1 |
| src/lib/advisor/facts.ts:950 | rowid | SELECT source, MAX(taken_at) AS last FROM snapshots WHERE user_id = ? GROUP BY source` |
| src/lib/advisor/facts.ts:956 | plain | SELECT MAX(date) AS d FROM transactions WHERE user_id = ?` |
| src/lib/advisor/review.ts:204 | rowid | INSERT INTO advisor_reviews (user_id, created_at, facts_generated_at, review_json, facts_ |
| src/lib/advisor/review.ts:213 | rowid | SELECT id, created_at, review_json, facts_json FROM advisor_reviews WHERE user_id = ? ORD |
| src/lib/assets/view.ts:146 | rowid, real |  SELECT h.price_usd, s.taken_at FROM holdings h JOIN snapshots s ON s.user_id = h.user_id |
| src/lib/assets/view.ts:151 | rowid, real |  SELECT MIN(s.taken_at) AS t FROM holdings h JOIN snapshots s ON s.user_id = h.user_id AN |
| src/lib/assets/view.ts:155 | real |  SELECT h.cost_basis_cents / 100.0 AS cost_basis_usd FROM holdings h WHERE h.user_id = ?  |
| src/lib/auth-store.ts:76 | shared | SELECT id, email, password_hash FROM users` |
| src/lib/auth-store.ts:107 | shared | UPDATE users SET email = ?, password_hash = ?, public_key = ?, wrapped_key = ?, kek_salt  |
| src/lib/auth-store.ts:112 | shared | INSERT INTO users (id, email, password_hash, public_key, wrapped_key, kek_salt, created_a |
| src/lib/auth-store.ts:133 | shared | DELETE FROM login_failures WHERE at <= ?` |
| src/lib/auth-store.ts:135 | shared | SELECT COUNT(*) AS n FROM login_failures WHERE email = ? AND at > ?` |
| src/lib/auth-store.ts:143 | shared | INSERT INTO login_failures (email, at) VALUES (?, ?)` |
| src/lib/auth-store.ts:146 | shared | DELETE FROM login_failures WHERE email = ?` |
| src/lib/auth-store.ts:148 | shared | SELECT wrapped_key, kek_salt FROM users WHERE id = ?` |
| src/lib/auth-store.ts:161 | shared | INSERT INTO sessions (token_hash, user_id, created_at, expires_at, wrapped_key) VALUES (? |
| src/lib/auth-store.ts:170 | shared | DELETE FROM sessions WHERE expires_at <= ?` |
| src/lib/auth-store.ts:193 | shared | SELECT token_hash, user_id, expires_at, wrapped_key FROM sessions WHERE token_hash = ?` |
| src/lib/auth-store.ts:210 | shared | DELETE FROM sessions WHERE token_hash = ?` |
| src/lib/brief/facts.ts:53 | rowid, real |  SELECT b.account_id, b.balance_cents / 100.0 AS balance_usd, s.id AS snapshot_id, s.take |
| src/lib/brief/facts.ts:137 | real | SELECT symbol, quantity, price_usd, value_cents / 100.0 AS value_usd FROM holdings WHERE  |
| src/lib/brief/facts.ts:185 | plain |  SELECT date, amount, category, merchant, description, pending FROM v_txns WHERE user_id  |
| src/lib/brief/facts.ts:367 | plain | SELECT institution_name, last_synced_at, last_error FROM plaid_items WHERE user_id = ? OR |
| src/lib/brief/facts.ts:372 | string, rowid | SELECT MAX(taken_at) AS t FROM snapshots WHERE user_id = ? AND source LIKE 'coinbase%'` |
| src/lib/budget/income.ts:35 | dynamic, real | SELECT COALESCE((SUM(v.amount_cents) / 100.0), 0) AS s FROM v_txns v WHERE v.user_id = @u |
| src/lib/budget/income.ts:49 | string, dynamic | SELECT DISTINCT CAST(substr(v.date, 1, 4) AS INTEGER) AS y FROM v_txns v WHERE v.user_id  |
| src/lib/budget/income.ts:58 | subquery, concat_json, dynamic, nocase |  SELECT v.id, v.date, v.amount, v.merchant, v.description, a.name AS account, (SELECT gro |
| src/lib/budget/income.ts:109 | dynamic | SELECT DISTINCT v.description FROM v_txns v WHERE v.user_id = @user AND ${INCOME_WHERE}` |
| src/lib/budget/income.ts:117 | dynamic |  SELECT v.id, v.date, v.amount, v.description FROM v_txns v WHERE v.user_id = @user AND v |
| src/lib/budget/month.ts:124 | plain | SELECT date, amount, merchant, description FROM v_txns WHERE user_id = ? AND date >= ? AN |
| src/lib/budget/month.ts:141 | plain | SELECT a.type FROM transactions t JOIN accounts a ON a.user_id = t.user_id AND a.id = t.a |
| src/lib/budget/p2p.ts:39 | real |  SELECT t.id, t.account_id, t.date, t.description, t.amount_cents, t.amount_cents / 100.0 |
| src/lib/budget/p2p.ts:54 | date, dynamic |  SELECT 1 FROM transactions m WHERE m.user_id = @user AND m.account_id <> @account_id AND |
| src/lib/budget/p2p.ts:60 | plain |  INSERT INTO txn_overrides (user_id, txn_id, category, source) VALUES (?, ?, 'P2P', 'rule |
| src/lib/budget/p2p.ts:66 | plain |  DELETE FROM txn_overrides WHERE user_id = ? AND txn_id = ? AND source = 'rule' AND categ |
| src/lib/budget/queries.ts:88 | dynamic, real | SELECT COUNT(*) AS n, COALESCE((SUM(v.amount_cents) / 100.0), 0) AS net FROM v_txns v WHE |
| src/lib/budget/queries.ts:98 | dynamic | ${TXN_SELECT} WHERE v.user_id = @user${w} ORDER BY v.date DESC, v.id DESC LIMIT @limit OF |
| src/lib/budget/queries.ts:105 | plain | SELECT DISTINCT a.id, a.name, a.institution FROM accounts a JOIN transactions t ON t.user |
| src/lib/budget/queries.ts:147 | real | SELECT category, amount_cents / 100.0 AS amount FROM budgets WHERE user_id = ?` |
| src/lib/budget/queries.ts:239 | plain | SELECT id, date, amount, merchant, description, category FROM v_txns WHERE user_id = ? AN |
| src/lib/budget/queries.ts:246 | plain | SELECT merchant_key FROM recurring_ignored WHERE user_id = ?` |
| src/lib/budget/rules.ts:46 | dynamic | ${RULE_SELECT} ORDER BY id` |
| src/lib/budget/rules.ts:61 | plain | SELECT id, description, merchant, amount_cents FROM transactions WHERE user_id = ?` |
| src/lib/budget/rules.ts:71 | plain | SELECT txn_id, category, merchant, excluded, source FROM txn_overrides WHERE user_id = ?` |
| src/lib/budget/rules.ts:90 | orIgnore, nocase | INSERT OR IGNORE INTO txn_tags (user_id, txn_id, tag, source) VALUES (?, ?, ?, 'rule')` |
| src/lib/budget/rules.ts:117 | dynamic | ${RULE_SELECT} ORDER BY id DESC` |
| src/lib/budget/save.ts:29 | plain | INSERT INTO budgets (user_id, category, amount_cents) VALUES (?, ?, ?) ON CONFLICT(user_i |
| src/lib/budget/save.ts:31 | plain | DELETE FROM budgets WHERE user_id = ? AND category = ?` |
| src/lib/budget/tags.ts:30 | orIgnore, nocase | INSERT OR IGNORE INTO txn_tags (user_id, txn_id, tag, source) VALUES (?, ?, ?, 'manual')` |
| src/lib/budget/tags.ts:32 | nocase | DELETE FROM txn_tags WHERE user_id = ? AND txn_id = ?` |
| src/lib/budget/tags.ts:40 | string, nocase | SELECT MIN(tag) AS tag, COUNT(*) AS n FROM txn_tags WHERE user_id = ? GROUP BY lower(tag) |
| src/lib/budget/tags.ts:52 | string, dynamic, nocase | SELECT MIN(g.tag) AS tag, COALESCE(SUM(CASE WHEN ${SPENDING_WHERE} THEN -v.amount END), 0 |
| src/lib/cli-user.ts:11 | shared | SELECT id, email FROM users ORDER BY created_at` |
| src/lib/cli-user.ts:58 | shared | SELECT email FROM users WHERE id = ?` |
| src/lib/dashboard.ts:31 | subquery, rowid, real |  SELECT a.id, a.institution, a.name, a.type, b.balance_cents, b.balance_cents / 100.0 AS  |
| src/lib/dashboard.ts:49 | real |  SELECT account_id, symbol, name, asset_class, quantity, price_usd, value_cents, value_ce |
| src/lib/dashboard.ts:157 | plain | SELECT id, closed_at FROM accounts WHERE user_id = ? AND closed_at IS NOT NULL ORDER BY c |
| src/lib/dashboard.ts:160 | rowid |  SELECT s.taken_at, b.account_id, b.balance_cents, a.type FROM snapshots s JOIN balances  |
| src/lib/dashboard.ts:214 | subquery, union | SELECT a.id, p.logo_png_b64, p.primary_color FROM accounts a JOIN plaid_items p ON p.user |
| src/lib/dashboard.ts:227 | plain | SELECT date, description, amount FROM v_txns WHERE user_id = ? AND account_id = ? AND dat |
| src/lib/db.ts:83 | shared | DELETE FROM sessions` |
| src/lib/db.ts:375 | dynamic, ddl, real |  DROP VIEW IF EXISTS v_txns; CREATE VIEW v_txns AS SELECT t.user_id, t.id, t.account_id,  |
| src/lib/db.ts:394 | plain | SELECT 1 FROM sqlite_master WHERE type = 'table' AND name = ?` |
| src/lib/db.ts:409 | ddl | DROP VIEW IF EXISTS v_txns" |
| src/lib/db.ts:411 | dynamic, ddl | ALTER TABLE ${t} RENAME TO ${t}__v1` |
| src/lib/db.ts:413 | orIgnore, shared | INSERT OR IGNORE INTO users (id, email, password_hash, created_at) VALUES (?, NULL, NULL, |
| src/lib/db.ts:418 | dynamic, ddl | PRAGMA table_info(${t})` |
| src/lib/db.ts:422 | dynamic | INSERT INTO ${t} (user_id, ${common.join(", ")}) SELECT ?, ${common.join(", ")} FROM ${t} |
| src/lib/db.ts:426 | dynamic, ddl | DROP TABLE ${t}__v1` |
| src/lib/db.ts:427 | ddl | PRAGMA foreign_key_check" |
| src/lib/db.ts:441 | dynamic, ddl | VACUUM INTO '${bak.replaceAll("'", "''")}'` |
| src/lib/db.ts:449 | ddl, nocase, rowid, real, market |  CREATE TABLE IF NOT EXISTS accounts ( id TEXT PRIMARY KEY, institution TEXT NOT NULL, na |
| src/lib/db.ts:631 | ddl |  CREATE TABLE IF NOT EXISTS parked_edits ( pending_id TEXT PRIMARY KEY, category TEXT, me |
| src/lib/db.ts:649 | dynamic, ddl | PRAGMA table_info(${table})` |
| src/lib/db.ts:682 | ddl | DROP VIEW IF EXISTS v_txns" |
| src/lib/db.ts:684 | plain | SELECT sql FROM sqlite_master WHERE type = 'table' AND name = ?` |
| src/lib/db.ts:687 | dynamic, ddl | PRAGMA table_info(${table})` |
| src/lib/db.ts:697 | dynamic | INSERT INTO ${table}__cents (${cols.join(", ")}) SELECT ${exprs.join(", ")} FROM ${table} |
| src/lib/db.ts:698 | dynamic, ddl | DROP TABLE ${table}` |
| src/lib/db.ts:699 | dynamic, ddl | ALTER TABLE ${table}__cents RENAME TO ${table}` |
| src/lib/db.ts:701 | ddl | PRAGMA foreign_key_check" |
| src/lib/db.ts:712 | dynamic, ddl | PRAGMA table_info(${table})` |
| src/lib/db.ts:714 | dynamic, ddl | ALTER TABLE ${table} ADD COLUMN ${column} ${type}` |
| src/lib/db.ts:721 | subquery, string |  UPDATE accounts SET item_id = ( SELECT p.item_id FROM plaid_items p WHERE p.institution_ |
| src/lib/db.ts:734 | subquery, string, rowid |  UPDATE accounts SET closed_at = ( SELECT MAX(s.taken_at) FROM balances b JOIN snapshots  |
| src/lib/drill/index.ts:205 | dynamic | SELECT ${TXN_COLS} ${TXN_FROM} AND v.id IN (${ids.map((_, i) => ` |
| src/lib/drill/index.ts:250 | dynamic | SELECT ${TXN_COLS} ${TXN_FROM} AND ${where.join(" AND ")} ORDER BY v.date DESC, v.amount` |
| src/lib/drill/index.ts:519 | dynamic | SELECT ${TXN_COLS} ${TXN_FROM} AND v.account_id = @account ORDER BY v.date DESC LIMIT 100 |
| src/lib/drill/index.ts:532 | string, rowid, real | SELECT substr(s.taken_at, 1, 10) AS d, b.balance_cents / 100.0 AS v FROM balances b JOIN  |
| src/lib/income/pay.ts:39 | real | SELECT frequency, k401_pct, employer_pct, roth_ira_max, updated_at, gross_yearly_cents /  |
| src/lib/income/pay.ts:48 | real |  INSERT INTO pay_profile (user_id, frequency, gross_yearly_cents, net_per_paycheck_cents, |
| src/lib/ingest.ts:61 | plain |  INSERT INTO accounts (user_id, id, institution, name, type) VALUES (@user, @id, @institu |
| src/lib/ingest.ts:67 | rowid | INSERT INTO snapshots (user_id, taken_at, source) VALUES (?, ?, ?)` |
| src/lib/ingest.ts:68 | plain | INSERT INTO balances (user_id, snapshot_id, account_id, balance_cents) VALUES (?, ?, ?, ? |
| src/lib/ingest.ts:71 | real |  INSERT INTO holdings (user_id, snapshot_id, account_id, symbol, name, asset_class, quant |
| src/lib/manual-assets.ts:44 | subquery, string, rowid, real | SELECT a.id, a.name, a.type AS kind, b.balance_cents / 100.0 AS value, s.taken_at AS as_o |
| src/lib/manual-assets.ts:75 | plain | SELECT 1 FROM accounts WHERE user_id = ? AND id = ?` |
| src/lib/manual-assets.ts:78 | plain | INSERT INTO accounts (user_id, id, institution, name, type) VALUES (?, ?, ?, ?, ?) ON CON |
| src/lib/manual-assets.ts:83 | rowid | INSERT INTO snapshots (user_id, taken_at, source) VALUES (?, ?, ?)` |
| src/lib/manual-assets.ts:85 | plain | INSERT INTO balances (user_id, snapshot_id, account_id, balance_cents) VALUES (?, ?, ?, ? |
| src/lib/manual-assets.ts:99 | plain | DELETE FROM balances WHERE user_id = ? AND account_id = ?` |
| src/lib/manual-assets.ts:100 | plain | DELETE FROM accounts WHERE user_id = ? AND id = ?` |
| src/lib/manual-assets.ts:102 | subquery, rowid | DELETE FROM snapshots WHERE user_id = ? AND source = ? AND NOT EXISTS (SELECT 1 FROM bala |
| src/lib/market/history.ts:35 | real, market | INSERT INTO monthly_prices (symbol, month, close) VALUES (?, ?, ?) ON CONFLICT(symbol, mo |
| src/lib/market/history.ts:59 | real, market | SELECT month, close FROM monthly_prices WHERE symbol = ? ORDER BY month` |
| src/lib/market/logos.ts:28 | dynamic, market | SELECT symbol, png_b64, light FROM security_logos WHERE png_b64 IS NOT NULL AND symbol IN |
| src/lib/market/logos.ts:69 | market | SELECT symbol, png_b64 FROM security_logos WHERE png_b64 IS NOT NULL AND light IS NULL` |
| src/lib/market/logos.ts:71 | market | UPDATE security_logos SET light = ? WHERE symbol = ?` |
| src/lib/market/logos.ts:82 | market | SELECT symbol, png_b64 IS NOT NULL AS ok, checked_at FROM security_logos` |
| src/lib/market/logos.ts:97 | market |  INSERT INTO security_logos (symbol, png_b64, light, checked_at) VALUES (?, ?, ?, ?) ON C |
| src/lib/market/quotes.ts:96 | dynamic, market | SELECT * FROM quotes WHERE symbol IN (${symbols.map(() => "?").join(",")})` |
| src/lib/market/quotes.ts:129 | real, market |  INSERT INTO quotes (symbol, price, prev_close, market_time, points, fetched_at) VALUES ( |
| src/lib/plaid/apply.ts:24 | orIgnore | UPDATE OR IGNORE txn_overrides SET txn_id = ? WHERE user_id = ? AND txn_id = ?` |
| src/lib/plaid/apply.ts:25 | orIgnore, nocase | UPDATE OR IGNORE txn_tags SET txn_id = ? WHERE user_id = ? AND txn_id = ?` |
| src/lib/plaid/apply.ts:26 | subquery, concat_json, orIgnore, nocase |  INSERT OR REPLACE INTO parked_edits (user_id, pending_id, category, merchant, excluded,  |
| src/lib/plaid/apply.ts:38 | plain | SELECT * FROM parked_edits WHERE user_id = ? AND pending_id = ?` |
| src/lib/plaid/apply.ts:39 | plain | DELETE FROM parked_edits WHERE user_id = ? AND pending_id = ?` |
| src/lib/plaid/apply.ts:40 | orIgnore |  INSERT OR IGNORE INTO txn_overrides (user_id, txn_id, category, merchant, excluded, note |
| src/lib/plaid/apply.ts:44 | orIgnore, nocase | INSERT OR IGNORE INTO txn_tags (user_id, txn_id, tag, source) VALUES (?, ?, ?, ?)` |
| src/lib/plaid/apply.ts:107 | plain | DELETE FROM parked_edits WHERE user_id = ? AND parked_at < ?` |
| src/lib/plaid/sync.ts:77 | shared | SELECT * FROM plaid_links WHERE user_id = ? ORDER BY created_at` |
| src/lib/plaid/sync.ts:82 | shared | INSERT INTO plaid_links (user_id, item_id, access_token, created_at) VALUES (?, ?, ?, ?)  |
| src/lib/plaid/sync.ts:134 | shared | UPDATE plaid_links SET cursor = ?, fetched_at = ? WHERE user_id = ? AND item_id = ? AND c |
| src/lib/plaid/sync.ts:186 | plain |  INSERT INTO accounts (user_id, id, institution, name, type, item_id) VALUES (@user, @id, |
| src/lib/plaid/sync.ts:199 | plain | UPDATE accounts SET closed_at = ? WHERE user_id = ? AND item_id = ? AND closed_at IS NULL |
| src/lib/plaid/sync.ts:212 | plain | INSERT INTO plaid_items (user_id, item_id, access_token, institution_id, institution_name |
| src/lib/plaid/sync.ts:222 | plain | SELECT user_id, item_id, institution_id, institution_name, created_at, last_synced_at, la |
| src/lib/plaid/sync.ts:236 | plain | SELECT item_id, institution_id, institution_name, created_at, last_synced_at, last_error  |
| src/lib/plaid/sync.ts:277 | plain | UPDATE plaid_items SET last_error = ? WHERE user_id = ? AND item_id = ?` |
| src/lib/plaid/sync.ts:279 | plain | UPDATE plaid_items SET last_synced_at = ?, last_error = NULL WHERE user_id = ? AND item_i |
| src/lib/plaid/sync.ts:309 | plain | UPDATE plaid_items SET logo_png_b64 = ?, primary_color = ?, branding_checked_at = ? WHERE |
| src/lib/plaid/sync.ts:348 | plain | UPDATE plaid_items SET investments_refreshed_at = ? WHERE user_id = ? AND item_id = ?` |
| src/lib/plaid/sync.ts:369 | plain | SELECT item_id, type, (closed_at IS NOT NULL) AS closed FROM accounts WHERE user_id = ?` |
| src/lib/spending.ts:72 | plain | SELECT t.id, t.date, t.description, t.merchant, t.amount, t.category, t.pending, a.name A |
| src/lib/vault.ts:57 | shared | INSERT INTO vaults (user_id, sealed_key, data, version, updated_at) VALUES (?, ?, ?, 1, ? |
| src/lib/vault.ts:77 | shared | SELECT sealed_key, data, version FROM vaults WHERE user_id = ?` |
| src/lib/vault.ts:87 | shared | UPDATE vaults SET data = ?, version = version + 1, updated_at = ? WHERE user_id = ? AND v |
| src/lib/vault.ts:93 | shared | SELECT id, sealed FROM inbox WHERE user_id = ? ORDER BY id` |
| src/lib/vault.ts:102 | shared | DELETE FROM inbox WHERE user_id = ? AND id = ?` |
| src/lib/vault.ts:111 | shared | SELECT public_key FROM users WHERE id = ?` |
| src/lib/vault.ts:115 | shared | INSERT INTO inbox (user_id, sealed, created_at) VALUES (?, ?, ?)` |
| src/lib/vault.ts:132 | dynamic | SELECT * FROM ${t} WHERE user_id = ?` |
| src/lib/vault.ts:135 | dynamic | INSERT INTO ${t} (${cols.join(", ")}) VALUES (${cols.map((k) => ` |
| src/lib/vault.ts:142 | plain | SELECT item_id, access_token, cursor, created_at FROM plaid_items WHERE user_id = ?` |
| src/lib/vault.ts:146 | orIgnore, shared | INSERT OR REPLACE INTO plaid_links (user_id, item_id, access_token, cursor, created_at) V |
| src/lib/vault.ts:151 | dynamic | DELETE FROM ${t} WHERE user_id = ?` |
| scripts/seed-demo.ts:140 | plain | INSERT INTO transactions (user_id, id, account_id, date, description, amount_cents, categ |
| scripts/seed-demo.ts:172 | plain | INSERT INTO budgets (user_id, category, amount_cents) VALUES (?, ?, ?)` |
| scripts/sync.ts:15 | shared | SELECT DISTINCT user_id FROM plaid_links` |

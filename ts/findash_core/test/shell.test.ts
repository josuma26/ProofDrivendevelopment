// The trusted shell on real SQLite, run through the proven core (D1–D3 scenarios).
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { DatabaseSync } from "node:sqlite";
import { sqliteQueries } from "../shell/sqlite.ts";
import { applyRules, disconnect } from "../src/core.ts";

function fresh() {
  const db = new DatabaseSync(":memory:");
  db.exec("PRAGMA foreign_keys = ON");
  db.exec(readFileSync(new URL("../../../sql/findash_core/schema.sql", import.meta.url), "utf8"));
  db.exec(`INSERT INTO plaid_items VALUES ('i', 'Bank', NULL);
    INSERT INTO accounts (id, item_id, type) VALUES ('a', 'i', 'depository');
    INSERT INTO transactions (id, account_id, amount, category) VALUES ('t1', 'a', -500, 'Food'), ('t2', 'a', -300, 'Fun');
    INSERT INTO txn_overrides (txn_id, category, excluded, source) VALUES ('t1', 'Food', 1, 'rule'), ('t2', 'Gifts', 0, 'manual');`);
  return db;
}

test("D2: a rule never un-excludes; D3: manual overrides untouched", async () => {
  const db = fresh();
  await applyRules(sqliteQueries(db), [
    { txn: "t1", category: "Food", excluded: 0n },
    { txn: "t2", category: "Fun", excluded: 1n },
  ]);
  const rows = db.prepare("SELECT txn_id, category, excluded, source FROM txn_overrides ORDER BY txn_id").all();
  assert.deepEqual(rows.map((r) => ({ ...r })), [
    { txn_id: "t1", category: "Food", excluded: 1, source: "rule" },
    { txn_id: "t2", category: "Gifts", excluded: 0, source: "manual" },
  ]);
});

test("D1: no open account of a disconnected connection", async () => {
  const db = fresh();
  const q = sqliteQueries(db);
  await disconnect(q, "i");
  assert.equal((await q.openAccounts()).filter((a) => a.item_id === "i").length, 0);
});

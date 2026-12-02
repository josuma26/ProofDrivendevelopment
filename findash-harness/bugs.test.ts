// Replays the counterexamples found on the model (spec/Spec/Findash.lean, ts/findash) against the
// REAL code of maxly/finance-dashboard, and checks the model against the code on random states.
//
//   cd <finance-dashboard clone> && FD_REPO=$PWD npx tsx --test <this file>
//
// Each "Qn" test asserts the INTENDED rule from design/findash.md: a failure is the bug, and the
// test becomes a regression test once fixed. "model ≡ code" tests must pass: they show that the
// model the counterexamples were found on behaves like the code.
import { test } from "node:test";
import assert from "node:assert/strict";
import { createRequire } from "node:module";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import * as M from "../ts/findash/src/findash";

const REPO = process.env.FD_REPO ?? "/Users/josesulaimanmanzur/Desktop/maxly/finance-dashboard";
const req = createRequire(path.join(REPO, "package.json"));
const Database = req("better-sqlite3");
process.env.FINANCE_TOKEN_KEY ??= "11".repeat(32); // test key, never a real one
const src = (p: string) => import(path.join(REPO, "src/lib", p));

async function freshDb() {
  const { migrate } = await src("db.ts");
  const db = new Database(path.join(fs.mkdtempSync(path.join(os.tmpdir(), "fd-bugs-")), "t.db"));
  db.pragma("foreign_keys = ON");
  migrate(db);
  return db;
}
const account = (db: any, id: string, institution: string, type: string) =>
  db.prepare(`INSERT INTO accounts (id, institution, name, type) VALUES (?, ?, ?, ?)`).run(id, institution, id, type);
const snapshot = (db: any, takenAt: string, balances: [string, number][]) => {
  const s = Number(db.prepare(`INSERT INTO snapshots (taken_at, source) VALUES (?, 'test')`).run(takenAt).lastInsertRowid);
  for (const [a, v] of balances) db.prepare(`INSERT INTO balances (snapshot_id, account_id, balance_usd) VALUES (?, ?, ?)`).run(s, a, v);
  return s;
};
const plaidItem = (db: any, id: string, name: string, token = "enc") =>
  db.prepare(`INSERT INTO plaid_items (item_id, access_token, institution_name, created_at) VALUES (?, ?, ?, '2026-01-01')`)
    .run(id, token, name);
const txn = (id: string, account_id: string, amount: number, pending = 0, pending_id: string | null = null) => ({
  id, account_id, date: "2026-11-20", description: "CAFE", amount, category: "FOOD_AND_DRINK", merchant: "Cafe", pending, pending_id,
});

// ── Q1: disconnected accounts still count; reconnecting counts the same money twice ─────────
test("Q1: reconnecting a bank does not count its money twice", async () => {
  const db = await freshDb();
  const { buildDashboard } = await src("dashboard.ts");
  const sync = await src("plaid/sync.ts");
  // what a sync records: the account belongs to its connection (fixed code only)
  const link = (id: string, item: string) => sync.linkAccounts?.(db, item, [{ id, institution: "Chase", name: id, type: "checking" }]);
  plaidItem(db, "item-1", "Chase");
  account(db, "plaid-old", "Chase", "checking");
  link("plaid-old", "item-1");
  snapshot(db, "2026-11-01T10:00:00Z", [["plaid-old", 1000]]);
  sync.closeItemAccounts?.(db, "item-1"); // what DELETE /api/plaid/items/[id] does (fixed code)
  db.prepare(`DELETE FROM plaid_items WHERE item_id = 'item-1'`).run();
  plaidItem(db, "item-2", "Chase"); // reconnect: Plaid issues new account ids
  account(db, "plaid-new", "Chase", "checking");
  link("plaid-new", "item-2");
  snapshot(db, "2026-11-02T10:00:00Z", [["plaid-new", 1000]]);
  assert.equal(buildDashboard(db).net_worth, 1000, "the same $1,000 checking account is counted twice");
});

// ── Q2: transactions of an account without a balance are dropped, and the cursor moves on ──
test("Q2: a transaction Plaid reports is never lost", async () => {
  const db = await freshDb();
  const { syncItem } = await src("plaid/sync.ts");
  const { encryptSecret } = await src("secrets.ts");
  plaidItem(db, "item-1", "Bank", encryptSecret("access-sandbox-x"));
  const item = db.prepare(`SELECT * FROM plaid_items`).get();
  const plaid = {
    accounts: { get: async () => ({ item: { products: ["transactions"] }, accounts: [{
      account_id: "a1", name: "Loan", mask: null, type: "loan", subtype: "student",
      balances: { current: null, available: null } }] }) },
    transactions: { sync: async ({ cursor }: { cursor?: string }) => cursor
      ? { added: [], modified: [], removed: [], next_cursor: "c1", has_more: false }
      : { added: [{ transaction_id: "t1", account_id: "a1", date: "2026-11-20", name: "PAYMENT", amount: 200,
          pending: false, merchant_name: null, personal_finance_category: { primary: "LOAN_PAYMENTS" } }],
          modified: [], removed: [], next_cursor: "c1", has_more: false } },
    institutions: { getById: async () => { throw new Error("offline"); } },
  };
  await syncItem(db, plaid, item);
  await syncItem(db, plaid, db.prepare(`SELECT * FROM plaid_items`).get()); // a later sync: Plaid has nothing new
  const stored = db.prepare(`SELECT COUNT(*) AS n FROM transactions`).get().n;
  const cursor = db.prepare(`SELECT cursor FROM plaid_items`).get().cursor;
  assert.ok(stored === 1 || cursor === null, `transaction t1 dropped (stored ${stored}) and cursor advanced to ${cursor}`);
});

// ── Q3: a later rule that only sets a category un-excludes ───────────────────────────────────
test("Q3: a later rule does not undo an earlier rule's exclusion", async () => {
  const db = await freshDb();
  const { applyTransactionChanges } = await src("plaid/apply.ts");
  const { applyRules } = await src("budget/rules.ts");
  account(db, "acc", "Bank", "credit_card");
  applyTransactionChanges(db, [{ ...txn("t1", "acc", -15.99), description: "NETFLIX.COM", merchant: "Netflix" }], [], []);
  const rule = db.prepare(`INSERT INTO txn_rules (match, category, excluded, created_at) VALUES (?, ?, ?, '2026-11-01')`);
  rule.run("netflix", null, 1); // "my employer pays for Netflix: exclude it"
  rule.run("netflix.com", "ENTERTAINMENT", 0); // later: "Netflix is entertainment"
  applyRules(db);
  assert.equal(db.prepare(`SELECT excluded FROM v_txns WHERE id = 't1'`).get().excluded, 1, "Netflix counts as spending again");
});

// ── Q4: a split share larger than the charge after the bank changes the amount ───────────────
test("Q4: the share counted is never more than the charge", async () => {
  const db = await freshDb();
  const { applyTransactionChanges } = await src("plaid/apply.ts");
  account(db, "acc", "Bank", "credit_card");
  applyTransactionChanges(db, [txn("t1", "acc", -40)], [], []);
  // updateTransaction accepted this: share 30 ≤ charge 40
  db.prepare(`INSERT INTO txn_overrides (txn_id, my_share, source) VALUES ('t1', 30, 'manual')`).run();
  applyTransactionChanges(db, [], [txn("t1", "acc", -25)], []); // the hold settles lower
  const v = db.prepare(`SELECT amount, original_amount FROM v_txns WHERE id = 't1'`).get();
  assert.ok(Math.abs(v.amount) <= Math.abs(v.original_amount), `counts $${-v.amount} of a $${-v.original_amount} charge`);
});

// ── Q5: budgets accept 1e3 / 0x10 and silently ignore junk ──────────────────────────────────
test("Q5: budget amounts are parsed as strictly as every other dollar field", async () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "fd-q5-"));
  process.env.FINANCE_DB = path.join(dir, "t.db");
  const { saveBudgets } = await import(path.join(REPO, "src/app/budget/actions.ts"));
  const { parseDollars } = await src("forms.ts");
  const form = new FormData();
  form.set("budget:FOOD_AND_DRINK", "0x10");
  form.set("budget:TRAVEL", "1e3");
  await saveBudgets(form).catch(() => {}); // refresh() needs a Next request; the write happens before it
  const { getDb } = await src("db.ts");
  const rows = getDb().prepare(`SELECT category, amount FROM budgets ORDER BY category`).all();
  assert.equal(parseDollars("0x10"), null);
  assert.equal(parseDollars("1e3"), null);
  assert.deepEqual(rows, [], `stored ${JSON.stringify(rows)} from "0x10" and "1e3"`);
});

// ── Q7: allocation does not add up to assets ────────────────────────────────────────────────
test("Q7: the allocation adds up to total assets", async () => {
  const db = await freshDb();
  const { buildDashboard } = await src("dashboard.ts");
  account(db, "brk", "Broker", "brokerage");
  account(db, "chk", "Bank", "checking");
  const s = snapshot(db, "2026-11-01T10:00:00Z", [["brk", 1000], ["chk", -50]]);
  // margin: $1,500 of stock against $500 borrowed (balance $1,000); checking overdrawn by $50
  db.prepare(`INSERT INTO holdings (snapshot_id, account_id, symbol, asset_class, quantity, value_usd) VALUES (?, 'brk', 'VTI', 'stocks', 5, 1500)`).run(s);
  const d = buildDashboard(db);
  const alloc =
    d.allocation.reduce((t: number, a: { value_usd: number }) => t + a.value_usd, 0) + (d.allocation_offset ?? 0);
  assert.equal(alloc, d.assets, `allocation $${alloc} vs assets $${d.assets}`);
});

// ── Q9: connections matched by institution name ─────────────────────────────────────────────
test("Q9: only the connection that has investments is refreshed (billed per call)", async () => {
  const db = await freshDb();
  const { investmentItems, linkAccounts } = await src("plaid/sync.ts");
  plaidItem(db, "item-brokerage", "Chase");
  plaidItem(db, "item-card", "Chase");
  account(db, "plaid-inv", "Chase", "brokerage");
  account(db, "plaid-card", "Chase", "credit_card");
  // what a sync records (fixed code only): each account belongs to its connection
  linkAccounts?.(db, "item-brokerage", [{ id: "plaid-inv", institution: "Chase", name: "x", type: "brokerage" }]);
  linkAccounts?.(db, "item-card", [{ id: "plaid-card", institution: "Chase", name: "x", type: "credit_card" }]);
  const ids = investmentItems(db).map((i: { item_id: string }) => i.item_id).sort();
  assert.deepEqual(ids, ["item-brokerage"], `refreshes ${ids.join(", ")}`);
});

// ── Q10: edits lost when the posted charge arrives in a later sync ──────────────────────────
test("Q10: edits on a pending charge survive when it posts in a later sync", async () => {
  const db = await freshDb();
  const { applyTransactionChanges } = await src("plaid/apply.ts");
  account(db, "acc", "Bank", "credit_card");
  applyTransactionChanges(db, [txn("pend1", "acc", -4.5, 1)], [], []);
  db.prepare(`INSERT INTO txn_overrides (txn_id, note, source) VALUES ('pend1', 'team lunch', 'manual')`).run();
  applyTransactionChanges(db, [], [], ["pend1"]); // sync 1: the pending charge disappears
  applyTransactionChanges(db, [txn("post1", "acc", -4.5, 0, "pend1")], [], []); // sync 2: posted, pointing back
  const note = db.prepare(`SELECT note FROM txn_overrides WHERE txn_id = 'post1'`).get()?.note ?? null;
  assert.equal(note, "team lunch", "the note was deleted with the pending charge");
});

// ── Q6, Q8: refuted? (random states; must PASS) ─────────────────────────────────────────────
let seed = 7;
const rnd = () => ((seed = (seed * 1103515245 + 12345) & 0x7fffffff) / 0x7fffffff);
const cents = (max: number) => Math.round((rnd() * 2 - 1) * max * 100) / 100;

test("Q6 (refutation): month drill-downs add up to their figure, to the cent", async () => {
  const { monthView } = await src("budget/month.ts");
  const { runDrill } = await src("drill/index.ts");
  const cats = ["INCOME", "FOOD_AND_DRINK", "TRANSFER_OUT", "TRANSFER_IN", "P2P", "TRAVEL", null];
  for (let k = 0; k < 60; k++) {
    const db = await freshDb();
    account(db, "chk", "Bank", "checking");
    account(db, "sav", "Bank", "savings");
    const ins = db.prepare(`INSERT INTO transactions (id, account_id, date, description, amount, category) VALUES (?, ?, ?, ?, ?, ?)`);
    for (let i = 0; i < 40; i++)
      ins.run(`t${i}`, rnd() < 0.3 ? "sav" : "chk", `2026-10-${String(1 + Math.floor(rnd() * 28)).padStart(2, "0")}`,
        rnd() < 0.2 ? "Transfer to Vanguard" : "Something", cents(900), cats[Math.floor(rnd() * cats.length)]);
    const now = new Date("2026-11-15T12:00:00");
    const m = monthView(db, now, { kind: "month", month: "2026-10" });
    for (const part of ["income_received", "spent", "saved", "invested", "left", "other_in", "other_out"] as const) {
      const d = runDrill(db, { kind: "month", part, period: "2026-10" }, now);
      const figure = part === "other_in" ? m.other_transfers.in : part === "other_out" ? m.other_transfers.out : m[part];
      assert.equal(d.total, figure, `${part}: drill ${d.total} vs figure ${figure}`);
    }
  }
});

test("Q8 (refutation): float sums of cent amounts round to the exact total", async () => {
  const db = await freshDb();
  account(db, "acc", "Bank", "checking");
  const ins = db.prepare(`INSERT INTO transactions (id, account_id, date, description, amount) VALUES (?, 'acc', '2026-11-01', 'x', ?)`);
  let exact = 0n, n = 0;
  for (let i = 0; i < 20000; i++) {
    const c = Math.round((rnd() * 2 - 1) * 5e8); // up to ±$5M per transaction, in cents
    exact += BigInt(c);
    ins.run(`t${n++}`, c / 100);
  }
  const s = db.prepare(`SELECT SUM(amount) AS s FROM transactions`).get().s;
  assert.equal(BigInt(Math.round(s * 100)), exact);
});

// ── model ≡ code (must PASS): the counterexamples were found on a faithful model ─────────────
const hasClosed = async () => {
  const db = await freshDb();
  return db.prepare(`PRAGMA table_info(accounts)`).all().some((c: { name: string }) => c.name === "closed_at");
};

test("model ≡ code: net worth", async () => {
  const { buildDashboard } = await src("dashboard.ts");
  const types: M.AType[] = ["checking", "savings", "brokerage", "credit_card", "loan", "property"];
  for (let k = 0; k < 100; k++) {
    const db = await freshDb();
    const accts: M.Account[] = [];
    for (let i = 0; i < 4; i++) {
      const closed = (await hasClosed()) && rnd() < 0.3;
      const a = { id: `a${i}`, itemId: "", institution: "Bank", type: types[Math.floor(rnd() * types.length)], closed };
      accts.push(a);
      account(db, a.id, a.institution, a.type);
      if (closed) db.prepare(`UPDATE accounts SET closed_at = '2026-12-01T00:00:00Z' WHERE id = ?`).run(a.id);
    }
    const bs: M.Balance[] = [];
    for (let s = 0; s < 4; s++) {
      const row: [string, number][] = [];
      for (const a of accts) if (rnd() < 0.6) { const c = Math.round((rnd() * 2 - 1) * 1e6); row.push([a.id, c / 100]); bs.push({ seq: BigInt(s), accountId: a.id, cents: BigInt(c) }); }
      snapshot(db, `2026-11-0${1 + s}T10:00:00Z`, row);
    }
    assert.equal(BigInt(Math.round(buildDashboard(db).net_worth * 100)), M.netWorth(accts, bs));
  }
});

test("model ≡ code: rules (category, excluded)", async () => {
  const { applyTransactionChanges } = await src("plaid/apply.ts");
  const { applyRules } = await src("budget/rules.ts");
  for (let k = 0; k < 100; k++) {
    const db = await freshDb();
    account(db, "acc", "Bank", "checking");
    applyTransactionChanges(db, [{ ...txn("t1", "acc", -5), description: "SHOP", merchant: null, category: null }], [], []);
    const rules: M.Rule[] = [];
    for (let i = 0; i < 1 + Math.floor(rnd() * 4); i++) {
      const r = { category: rnd() < 0.5 ? "" : ["TRAVEL", "ENTERTAINMENT"][Math.floor(rnd() * 2)], excluded: rnd() < 0.5 };
      rules.push(r);
      db.prepare(`INSERT INTO txn_rules (match, category, excluded, created_at) VALUES ('shop', ?, ?, '2026-11-01')`).run(r.category || null, r.excluded ? 1 : 0);
    }
    applyRules(db);
    const v = db.prepare(`SELECT category, excluded FROM v_txns WHERE id = 't1'`).get();
    const m = M.applyRules(rules);
    assert.deepEqual({ category: v.category ?? "", excluded: v.excluded === 1 }, m);
  }
});

test("model ≡ code: allocation (+ offset) and assets", async () => {
  const { buildDashboard } = await src("dashboard.ts");
  const types: M.AType[] = ["checking", "savings", "brokerage", "retirement", "crypto", "credit_card", "property", "other"];
  const classes: M.AClass[] = ["cash", "stocks", "crypto", "bonds", "other", "property"];
  for (let k = 0; k < 150; k++) {
    const db = await freshDb();
    const curs: M.Cur[] = [];
    const s = snapshot(db, "2026-11-01T10:00:00Z", []);
    for (let i = 0; i < 3; i++) {
      const type = types[Math.floor(rnd() * types.length)];
      const cents = Math.round((rnd() * 2 - 0.5) * 1e5);
      account(db, `a${i}`, "Bank", type);
      db.prepare(`INSERT INTO balances (snapshot_id, account_id, balance_usd) VALUES (?, ?, ?)`).run(s, `a${i}`, cents / 100);
      const positions: M.Pos[] = [];
      for (let j = 0; j < Math.floor(rnd() * 3); j++) {
        const cls = classes[Math.floor(rnd() * classes.length)];
        const pc = Math.round(rnd() * 1e5);
        positions.push({ cls, cents: BigInt(pc) });
        db.prepare(
          `INSERT INTO holdings (snapshot_id, account_id, symbol, asset_class, quantity, value_usd) VALUES (?, ?, ?, ?, 1, ?)`,
        ).run(s, `a${i}`, `S${j}`, cls, pc / 100);
      }
      curs.push({ type, cents: BigInt(cents), positions });
    }
    const d = buildDashboard(db);
    const slices = d.allocation.reduce((t: number, a: { value_usd: number }) => t + a.value_usd, 0);
    assert.equal(BigInt(Math.round(d.assets * 100)), M.assets(curs));
    assert.equal(BigInt(Math.round(slices * 100)), M.allocationTotal(curs));
    assert.equal(BigInt(Math.round(d.allocation_offset * 100)), M.allocationOffset(curs));
  }
});

test("model ≡ code: shown amount of a split charge (v_txns)", async () => {
  const { applyTransactionChanges } = await src("plaid/apply.ts");
  for (let k = 0; k < 150; k++) {
    const db = await freshDb();
    account(db, "acc", "Bank", "credit_card");
    const cents = Math.round((rnd() * 2 - 1.5) * 1e4);
    const share = Math.round(rnd() * 1.5e4);
    applyTransactionChanges(db, [txn("t1", "acc", cents / 100)], [], []);
    if (share > 0) db.prepare(`INSERT INTO txn_overrides (txn_id, my_share, source) VALUES ('t1', ?, 'manual')`).run(share / 100);
    const v = db.prepare(`SELECT amount FROM v_txns WHERE id = 't1'`).get();
    const t: M.Txn = { id: "t1", accountId: "acc", cents: BigInt(cents), pending: false, pendingId: "" };
    const edits: M.Edit[] = share > 0 ? [{ txnId: "t1", note: "", share: BigInt(share) }] : [];
    assert.equal(BigInt(Math.round(v.amount * 100)), M.shownCents(t, edits));
  }
});

test("model ≡ code: investment refresh picks connections", async () => {
  const { investmentItems } = await src("plaid/sync.ts");
  const types: M.AType[] = ["brokerage", "retirement", "checking", "credit_card"];
  for (let k = 0; k < 100; k++) {
    const db = await freshDb();
    const items: M.Item[] = [];
    const accts: M.Account[] = [];
    for (let i = 0; i < 3; i++) {
      const it = { id: `item${i}`, institution: rnd() < 0.5 ? "Chase" : "Ally" };
      items.push(it);
      plaidItem(db, it.id, it.institution);
    }
    for (let j = 0; j < 4; j++) {
      const it = items[Math.floor(rnd() * 3)];
      const type = types[Math.floor(rnd() * types.length)];
      const closed = rnd() < 0.25;
      accts.push({ id: `plaid-${j}`, itemId: it.id, institution: it.institution, type, closed });
      db.prepare(`INSERT INTO accounts (id, institution, name, type, item_id, closed_at) VALUES (?, ?, ?, ?, ?, ?)`).run(
        `plaid-${j}`, it.institution, "x", type, it.id, closed ? "2026-12-01" : null);
    }
    const code = investmentItems(db).map((i: { item_id: string }) => i.item_id).sort();
    const model = M.investmentItems(items, accts).map((i) => i.id).sort();
    assert.deepEqual(code, model);
  }
});

// Model of maxly/finance-dashboard, branch pdd/design-and-fixes (b583405), in whole cents.
// Each function mirrors the code it names. The specs (spec/Spec/Findash.lean) state the rules of
// docs/system-design.md and are PROVEN about this model; the harness checks model ≡ code.
// (At c972b68 the same specs had counterexamples: notes/findash-bugs.md.)

export type AType =
  | "checking" | "savings" | "brokerage" | "retirement" | "crypto" | "credit_card" | "loan"
  | "other" | "property" | "vehicle" | "valuables";
export type AClass = "cash" | "stocks" | "crypto" | "bonds" | "other" | "property";

/** An account; `itemId` is the Plaid connection it came from ("" for manual or Coinbase);
 *  `closed` once its connection was disconnected (accounts.closed_at). */
export type Account = {
  readonly id: string;
  readonly itemId: string;
  readonly institution: string;
  readonly type: AType;
  readonly closed: boolean;
};
/** A balance in a snapshot; snapshots are ordered by `seq` (taken_at, then insertion). */
export type Balance = { readonly seq: bigint; readonly accountId: string; readonly cents: bigint };
export type Item = { readonly id: string; readonly institution: string };

export function isLiability(t: AType): boolean {
  return t === "credit_card" || t === "loan";
}

// ── dashboard.ts buildDashboard: balances and net worth ────────────────────────────────────

/** The balance from the latest snapshot that includes the account (ties: the later row). */
export function latestCents(bs: readonly Balance[], accountId: string): bigint | undefined {
  let found = false;
  let seq = 0n;
  let cents = 0n;
  for (const b of bs) {
    if (b.accountId === accountId && (!found || b.seq >= seq)) {
      found = true;
      seq = b.seq;
      cents = b.cents;
    }
  }
  if (!found) {
    return undefined;
  }
  return cents;
}

/** Net worth: open accounts with a balance (dashboard.ts: `a.closed_at IS NULL`). */
export function netWorth(accounts: readonly Account[], bs: readonly Balance[]): bigint {
  let total = 0n;
  for (const a of accounts) {
    const v = latestCents(bs, a.id);
    total += a.closed ? 0n : v === undefined ? 0n : isLiability(a.type) ? -v : v;
  }
  return total;
}

/** Disconnecting a connection closes its accounts (plaid/sync.ts closeItemAccounts). */
export function closeItem(accounts: readonly Account[], itemId: string): Account[] {
  return accounts.map((a) => (a.itemId === itemId ? { ...a, closed: true } : a));
}

// ── dashboard.ts: allocation ────────────────────────────────────────────────────────────────

export type Pos = { readonly cls: AClass; readonly cents: bigint };
/** An account's current state: type, balance and positions from the same snapshot. */
export type Cur = { readonly type: AType; readonly cents: bigint; readonly positions: readonly Pos[] };

export function defaultClass(t: AType): AClass {
  if (t === "checking" || t === "savings") {
    return "cash";
  }
  if (t === "brokerage" || t === "retirement") {
    return "stocks";
  }
  if (t === "crypto") {
    return "crypto";
  }
  if (t === "property" || t === "vehicle" || t === "valuables") {
    return "property";
  }
  return "other";
}

/** What one account adds to class `k` (positions, plus the uninvested rest as cash when positive). */
export function classPart(a: Cur, k: AClass): bigint {
  if (isLiability(a.type)) {
    return 0n;
  }
  if (!a.positions.some((p) => true)) {
    return defaultClass(a.type) === k ? a.cents : 0n;
  }
  let held = 0n;
  let inK = 0n;
  for (const p of a.positions) {
    held += p.cents;
    inK += p.cls === k ? p.cents : 0n;
  }
  const rest = a.cents - held;
  return inK + (k === "cash" ? rest : 0n);
}

export function classTotal(accts: readonly Cur[], k: AClass): bigint {
  return accts.reduce((s, a) => s + classPart(a, k), 0n);
}

/** Sum of the allocation slices shown (classes with more than half a cent). */
export function allocationTotal(accts: readonly Cur[]): bigint {
  const ks: AClass[] = ["cash", "stocks", "crypto", "bonds", "other", "property"];
  return ks.reduce((s, k) => s + (classTotal(accts, k) > 0n ? classTotal(accts, k) : 0n), 0n);
}

/** Negative class totals, reported apart (Dashboard.allocation_offset). */
export function allocationOffset(accts: readonly Cur[]): bigint {
  const ks: AClass[] = ["cash", "stocks", "crypto", "bonds", "other", "property"];
  return ks.reduce((s, k) => s + (classTotal(accts, k) > 0n ? 0n : classTotal(accts, k)), 0n);
}

export function assets(accts: readonly Cur[]): bigint {
  return accts.reduce((s, a) => s + (isLiability(a.type) ? 0n : a.cents), 0n);
}

// ── plaid/apply.ts applyTransactionChanges + sync.ts: transactions, edits, cursor ───────────

export type Txn = {
  readonly id: string;
  readonly accountId: string;
  readonly cents: bigint;
  readonly pending: boolean;
  readonly pendingId: string;
};
/** A user's edit on a transaction (txn_overrides: here its note and split share; 0 = no share). */
export type Edit = { readonly txnId: string; readonly note: string; readonly share: bigint };
export type Store = {
  readonly accounts: readonly string[];
  readonly txns: readonly Txn[];
  readonly edits: readonly Edit[];
  /** parked_edits: edits of removed pending charges, keyed by the pending id. */
  readonly parked: readonly Edit[];
  readonly cursor: string;
};

/** One sync (plaid/sync.ts + apply.ts): link the Item's accounts (`linked`), upsert added+modified
 *  of known accounts, carry edits pending→posted (directly, or from parked_edits), park the edits
 *  of removed pending charges whose posted charge did not arrive now, delete removed (cascading to
 *  their edits), store the cursor. */
export function applySync(st: Store, linked: readonly string[], added: readonly Txn[], modified: readonly Txn[],
                          removed: readonly string[], nextCursor: string): Store {
  const accounts = [...st.accounts, ...linked];
  const incoming = [...added, ...modified].filter((t) => accounts.includes(t.accountId));
  const txns1 = [...st.txns.filter((t) => !incoming.some((n) => n.id === t.id)), ...incoming];
  let edits = st.edits;
  let parked = st.parked;
  for (const t of added) {
    if (t.pendingId !== "" && incoming.some((n) => n.id === t.id)) {
      edits = edits.some((e) => e.txnId === t.id) ? edits : edits.map((e) => (e.txnId === t.pendingId ? { ...e, txnId: t.id } : e));
      const p = parked.find((e) => e.txnId === t.pendingId);
      edits = p === undefined ? edits : edits.some((e) => e.txnId === t.id) ? edits : [...edits, { ...p, txnId: t.id }];
      parked = parked.filter((e) => e.txnId !== t.pendingId);
    }
  }
  const postedNow = added.filter((t) => t.pendingId !== "" && incoming.some((n) => n.id === t.id)).map((t) => t.pendingId);
  const toPark = edits.filter((e) => removed.includes(e.txnId) && !postedNow.includes(e.txnId) &&
    txns1.some((t) => t.id === e.txnId && t.pending));
  const parked2 = [...parked.filter((p) => !toPark.some((e) => e.txnId === p.txnId)), ...toPark];
  const txns2 = txns1.filter((t) => !removed.includes(t.id));
  const edits2 = edits.filter((e) => txns2.some((t) => t.id === e.txnId));
  return { accounts: accounts, txns: txns2, edits: edits2, parked: parked2, cursor: nextCursor };
}

/** v_txns.amount: the user's share for a split charge (money out), else the bank's amount. */
export function shownCents(t: Txn, edits: readonly Edit[]): bigint {
  const e = edits.find((x) => x.txnId === t.id);
  if (e === undefined) {
    return t.cents;
  }
  // capped at the charge (v_txns: -MIN(my_share, -amount))
  return e.share > 0n && t.cents < 0n ? (e.share < -t.cents ? -e.share : t.cents) : t.cents;
}

// ── budget/rules.ts applyRules: rule-made edits on one matching transaction ────────────────

export type Rule = { readonly category: string; readonly excluded: boolean };
export type RuleEdit = { readonly category: string; readonly excluded: boolean };

/** Rules in id order, all matching the transaction, which has no manual edit:
 *  category = COALESCE(rule's, previous) ("" = none), excluded = MAX(rule's, previous). */
export function applyRules(rules: readonly Rule[]): RuleEdit {
  let category = "";
  let excluded = false;
  for (const r of rules) {
    category = r.category !== "" ? r.category : category;
    excluded = excluded || r.excluded;
  }
  return { category: category, excluded: excluded };
}

// ── plaid/sync.ts investmentItems: which connections get an investments refresh ────────────

/** Connections that own an open brokerage/retirement account (matched by connection). */
export function investmentItems(items: readonly Item[], accounts: readonly Account[]): Item[] {
  return items.filter((i) =>
    accounts.some((a) => a.itemId === i.id && !a.closed && (a.type === "brokerage" || a.type === "retirement")));
}

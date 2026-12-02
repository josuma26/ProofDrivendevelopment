// Store: the finance app's database layer as pure functions over a database value
// (design/store.md). Every operation takes the authenticated user's id.

export type ItemStatus = "active" | "login_required" | "revoked";
export type AccountType = "depository" | "credit" | "loan" | "investment";

/** A linked bank login (Plaid item). The access token is a secret: never returned to clients. */
export type Item = {
  readonly id: string;
  readonly userId: string;
  readonly accessToken: string;
  readonly status: ItemStatus;
  readonly cursor: string;
};

export type AccountRow = {
  readonly id: string;
  readonly userId: string;
  readonly itemId: string;
  readonly type: AccountType;
  readonly balanceCents: bigint;
};

export type TxnRow = {
  readonly id: string;
  readonly userId: string;
  readonly itemId: string;
  readonly accountId: string;
  readonly amountCents: bigint;
  readonly pending: boolean;
};

export type Db = {
  readonly items: readonly Item[];
  readonly accounts: readonly AccountRow[];
  readonly txns: readonly TxnRow[];
};

/** What clients see of an item: no token, no cursor. */
export type ItemView = { readonly id: string; readonly status: ItemStatus };

/** Keep only one user's rows (the isolation reference: what that user may see). */
export function onlyUser(db: Db, userId: string): Db {
  return {
    items: db.items.filter((i) => i.userId === userId),
    accounts: db.accounts.filter((a) => a.userId === userId),
    txns: db.txns.filter((t) => t.userId === userId),
  };
}

export function ownsItem(db: Db, userId: string, itemId: string): boolean {
  return db.items.some((i) => i.id === itemId && i.userId === userId);
}

// ── mutations ───────────────────────────────────────────────────────────────────────────────

/** Link a new item. An item id that already exists (anyone's) is refused: no hijacking. */
export function linkItem(db: Db, userId: string, itemId: string, accessToken: string): Db {
  if (db.items.some((i) => i.id === itemId)) {
    return db;
  }
  const item: Item = { id: itemId, userId: userId, accessToken: accessToken, status: "active", cursor: "" };
  return { ...db, items: [...db.items, item] };
}

/** Unlink: delete the user's item, its token, and every account and transaction of it. */
export function unlinkItem(db: Db, userId: string, itemId: string): Db {
  return {
    items: db.items.filter((i) => !(i.id === itemId && i.userId === userId)),
    accounts: db.accounts.filter((a) => !(a.itemId === itemId && a.userId === userId)),
    txns: db.txns.filter((t) => !(t.itemId === itemId && t.userId === userId)),
  };
}

/** Plaid reported the login broken (or fixed): set the status of the user's item. */
export function setItemStatus(db: Db, userId: string, itemId: string, status: ItemStatus): Db {
  return {
    ...db,
    items: db.items.map((i) => (i.id === itemId && i.userId === userId ? { ...i, status: status } : i)),
  };
}

/** Replace the accounts of the user's item with fresh balances (only for an item the user owns;
 *  the new rows are stamped with the user's and item's ids, whatever the input says). */
export function putAccounts(db: Db, userId: string, itemId: string, fresh: readonly AccountRow[]): Db {
  if (!ownsItem(db, userId, itemId)) {
    return db;
  }
  const stamped = fresh.map((a) => ({ ...a, userId: userId, itemId: itemId }));
  const others = db.accounts.filter((a) => !(a.itemId === itemId && a.userId === userId));
  return { ...db, accounts: [...others, ...stamped] };
}

/** Apply a transactions-sync page to the user's active item and store its next cursor. */
export function syncTxns(db: Db, userId: string, itemId: string, added: readonly TxnRow[],
                         removed: readonly string[], nextCursor: string): Db {
  if (!db.items.some((i) => i.id === itemId && i.userId === userId && i.status === "active")) {
    return db;
  }
  const stamped = added.map((t) => ({ ...t, userId: userId, itemId: itemId }));
  const kept = db.txns.filter((t) => !(t.itemId === itemId && t.userId === userId &&
    (removed.includes(t.id) || added.some((a) => a.id === t.id))));
  return {
    items: db.items.map((i) => (i.id === itemId && i.userId === userId ? { ...i, cursor: nextCursor } : i)),
    accounts: db.accounts,
    txns: [...kept, ...stamped.filter((t) => !removed.includes(t.id))],
  };
}

// ── queries (client-facing) ─────────────────────────────────────────────────────────────────

export function listItems(db: Db, userId: string): ItemView[] {
  return db.items.filter((i) => i.userId === userId).map((i) => ({ id: i.id, status: i.status }));
}

export function listAccounts(db: Db, userId: string): AccountRow[] {
  return db.accounts.filter((a) => a.userId === userId);
}

export function listTxns(db: Db, userId: string): TxnRow[] {
  return db.txns.filter((t) => t.userId === userId);
}

export function netWorth(db: Db, userId: string): bigint {
  return listAccounts(db, userId).reduce(
    (s, a) => (a.type === "credit" || a.type === "loan" ? s - a.balanceCents : s + a.balanceCents), 0n);
}

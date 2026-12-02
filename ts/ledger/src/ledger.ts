// Ledger core (preview of the finance app's verified core, design/ledger.md).
// Money is integer cents in bigint: exact, no floating point.

/** Plaid account types we model. */
export type AccountType = "depository" | "credit" | "loan" | "investment";

export type Account = {
  readonly id: string;
  readonly type: AccountType;
  readonly balanceCents: bigint;
};

/** Plaid convention: a positive amount is money leaving the account. */
export type Txn = {
  readonly id: string;
  readonly accountId: string;
  readonly amountCents: bigint;
  readonly pending: boolean;
  readonly category: string;
};

export function isLiability(t: AccountType): boolean {
  return t === "credit" || t === "loan";
}

export function assetsCents(accounts: readonly Account[]): bigint {
  return accounts.filter((a) => !isLiability(a.type)).reduce((s, a) => s + a.balanceCents, 0n);
}

export function liabilitiesCents(accounts: readonly Account[]): bigint {
  return accounts.filter((a) => isLiability(a.type)).reduce((s, a) => s + a.balanceCents, 0n);
}

export function netWorthCents(accounts: readonly Account[]): bigint {
  return assetsCents(accounts) - liabilitiesCents(accounts);
}

/** Posted (not pending) outflows in a category. */
export function spendingCents(txns: readonly Txn[], category: string): bigint {
  return txns
    .filter((t) => !t.pending && t.category === category && t.amountCents > 0n)
    .reduce((s, t) => s + t.amountCents, 0n);
}

function touched(txnId: string, added: readonly Txn[], modified: readonly Txn[], removed: readonly string[]): boolean {
  return removed.includes(txnId) || modified.some((m) => m.id === txnId) || added.some((a) => a.id === txnId);
}

/** Apply one Plaid /transactions/sync page: drop removed ids, replace modified, append added. */
export function applySync(current: readonly Txn[], added: readonly Txn[], modified: readonly Txn[],
                          removed: readonly string[]): Txn[] {
  const kept = current.filter((t) => !touched(t.id, added, modified, removed));
  const mod = modified.filter((t) => !removed.includes(t.id));
  const add = added.filter((t) => !removed.includes(t.id));
  return [...kept, ...mod, ...add];
}

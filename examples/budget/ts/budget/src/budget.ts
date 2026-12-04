// Budgets (design/budget.md): per-category monthly limits and how much of each is used.
import { Txn } from "../../../../ledger/ts/ledger/src/ledger";

export type Budget = { readonly category: string; readonly limitCents: bigint };
export type Status = "under" | "near" | "over";
export type Line = {
  readonly category: string;
  readonly spentCents: bigint;
  readonly limitCents: bigint;
  readonly percent: bigint | undefined;
  readonly status: Status;
};

/** Posted outflows in a category (same rule as the ledger's spending). */
export function spentIn(txns: readonly Txn[], category: string): bigint {
  let total = 0n;
  for (const t of txns) {
    if (!t.pending && t.category === category && t.amountCents > 0n) {
      total += t.amountCents;
    }
  }
  return total;
}

/** Whole percent of the limit used (rounded down); no percent without a positive limit. */
export function percentUsed(spent: bigint, limit: bigint): bigint | undefined {
  if (limit <= 0n) {
    return undefined;
  }
  return (spent * 100n) / limit;
}

export function line(txns: readonly Txn[], b: Budget): Line {
  const spent = spentIn(txns, b.category);
  const p = percentUsed(spent, b.limitCents);
  const status: Status = p === undefined ? (spent > 0n ? "over" : "under") : p >= 100n ? "over" : p >= 80n ? "near" : "under";
  return { category: b.category, spentCents: spent, limitCents: b.limitCents, percent: p, status: status };
}

export function report(txns: readonly Txn[], budgets: readonly Budget[]): Line[] {
  return budgets.map((b) => line(txns, b));
}

export function findBudget(budgets: readonly Budget[], category: string): Budget | undefined {
  return budgets.find((b) => b.category === category);
}

/** Money left in a category's budget (negative when over); nothing if there is no budget. */
export function remaining(budgets: readonly Budget[], txns: readonly Txn[], category: string): bigint | undefined {
  const b = findBudget(budgets, category);
  if (b === undefined) {
    return undefined;
  }
  return b.limitCents - spentIn(txns, category);
}

/** Average amount (rounded toward zero); nothing for no amounts. */
export function averageCents(xs: readonly bigint[]): bigint | undefined {
  let sum = 0n;
  let n = 0n;
  for (const x of xs) {
    sum += x;
    n += 1n;
  }
  if (n === 0n) {
    return undefined;
  }
  return sum / n;
}

export function limitOr(budgets: readonly Budget[], category: string, fallback: bigint): bigint {
  const b = findBudget(budgets, category);
  return b === undefined ? fallback : b.limitCents;
}

export function lastOr<T>(xs: readonly T[], d: T): T {
  let r = d;
  for (const x of xs) {
    r = x;
  }
  return r;
}

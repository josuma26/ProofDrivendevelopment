// finance-dashboard core logic over its database, through the generated Queries port.
// Extracted by pdd-ts; with Queries.ofDB, PDD.SQL gives the queries their meaning.
import type { Queries } from "./queries";

/** Disconnect a connection: its accounts stop counting (closed), then the connection and
 *  everything that depends on it are deleted. */
export async function disconnect(q: Queries, item: string): Promise<void> {
  await q.closeItemAccounts(item);
  await q.deleteItem(item);
}

/** How many accounts are open. */
export async function openAccountCount(q: Queries): Promise<bigint> {
  const rows = await q.openAccounts();
  let n = 0n;
  for (const _ of rows) {
    n += 1n;
  }
  return n;
}

/** A categorisation rule's verdict for one transaction. */
export type RuleMatch = {
  txn: string;
  category: string;
  excluded: bigint;
};

/** Apply rule verdicts. Manual overrides win, and a rule never un-excludes a transaction. */
export async function applyRules(q: Queries, ms: RuleMatch[]): Promise<void> {
  for (const m of ms) {
    await q.ruleOverride(m.txn, m.category, m.excluded);
  }
}

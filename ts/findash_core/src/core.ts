// finance-dashboard core logic over its database, through the generated Queries port.
// Extracted by pdd-ts; with Queries.ofDB, PDD.SQL gives the queries their meaning.
import { Queries } from "./queries";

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

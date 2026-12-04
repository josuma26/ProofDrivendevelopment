// A paginated sync, shaped like finance-dashboard's syncTransactions: fetch every page from the
// cursor, then save everything together with the final cursor, at most 100 pages.
import { range } from "../../../../../lib/prelude/ts/prelude/src/eff";

export type Txn = { readonly id: string; readonly amountCents: bigint };
export type Page = { readonly added: readonly Txn[]; readonly nextCursor: string; readonly hasMore: boolean };

/** The outside world: the bank's sync endpoint and our storage. */
export interface SyncPort {
  page(cursor: string): Promise<Page>;
  save(txns: readonly Txn[], cursor: string): Promise<void>;
}

/** Collects every page, saves them with the final cursor in one call; returns how many. */
export async function syncAll(p: SyncPort, cursor: string): Promise<bigint> {
  let c = cursor;
  let all: Txn[] = [];
  let n = 0n;
  for (const _ of range(100n)) {
    const page = await p.page(c);
    for (const t of page.added) {
      all.push(t);
      n += 1n;
    }
    c = page.nextCursor;
    if (!page.hasMore) {
      await p.save(all, c);
      return n;
    }
  }
  throw new Error("too many pages");
}

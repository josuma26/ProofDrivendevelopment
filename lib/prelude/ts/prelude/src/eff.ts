// Effects helpers for provable code (see PDD.Eff).

/**
 * 0n, 1n, …, n−1n. The bound of a loop that would otherwise be unbounded:
 * `for (const _ of range(100n)) { …; if (!more) break; }` instead of `while (more)`.
 * @pddBuiltin PDD.Eff.range
 */
export function range(n: bigint): bigint[] {
  const out: bigint[] = [];
  for (let i = 0n; i < n; i++) out.push(i);
  return out;
}

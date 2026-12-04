// pdd-ts v2 features, each checked Node ≡ Lean by conformance.

export type Item = { readonly name: string; readonly cents: bigint; readonly tag: string | null };
export type Box = { readonly item: Item | undefined; readonly note: string | undefined };

/** push in a loop (imperative pure function) */
export function bigOnes(xs: readonly Item[], min: bigint): Item[] {
  const out: Item[] = [];
  for (const x of xs) {
    if (x.cents >= min) {
      out.push(x);
    }
  }
  return out;
}

/** break and a counter with ++ */
export function countUntilNegative(xs: readonly bigint[]): bigint {
  let n = 0n;
  for (const x of xs) {
    if (x < 0n) {
      break;
    }
    n++;
  }
  return n;
}

/** early return from inside a loop */
export function firstTagged(xs: readonly Item[]): string {
  for (const x of xs) {
    const t = x.tag;
    if (t !== null) {
      return t;
    }
  }
  return "";
}

/** continue, and two accumulators */
export function sumsSkippingTagged(xs: readonly Item[]): bigint {
  let pos = 0n;
  let neg = 0n;
  for (const x of xs) {
    if (x.tag !== null) {
      continue;
    }
    if (x.cents > 0n) {
      pos += x.cents;
    } else {
      neg += x.cents;
    }
  }
  return pos * 1000n + neg;
}

/** destructuring: declaration, parameter, callback */
export function describe(x: Item): string {
  const { name, cents: c, tag } = x;
  return tag === null ? `${name}:${c}` : `${name}:${c}:${tag}`;
}

export function label({ name, cents }: Item): string {
  return `${name}=${cents}`;
}

export function totalCents(xs: readonly Item[]): bigint {
  return xs.map(({ cents }) => cents).reduce((s, c) => s + c, 0n);
}

/** null: tests, ?? */
export function tagOr(x: Item, dflt: string): string {
  return x.tag ?? dflt;
}

export function hasTag(x: Item): boolean {
  const t = x.tag;
  return t !== null;
}

/** optional chaining, one level */
export function boxedName(b: Box): string | undefined {
  return b.item?.name;
}




/** sorting: a copy, toSorted, and in place on a local; comparators return -1 / 0 / 1 */
export function byCentsDesc(xs: readonly Item[]): Item[] {
  return [...xs].sort((a, b) => (a.cents === b.cents ? 0 : a.cents > b.cents ? -1 : 1));
}

export function byName(xs: readonly Item[]): Item[] {
  return xs.toSorted((a, b) => {
    if (a.name < b.name) {
      return -1;
    }
    return a.name > b.name ? 1 : 0;
  });
}

export function topTwo(xs: readonly Item[]): Item[] {
  const out: Item[] = [];
  for (const x of xs) {
    out.push(x);
  }
  out.sort((a, b) => (a.cents > b.cents ? -1 : a.cents < b.cents ? 1 : 0));
  const res: Item[] = [];
  for (const x of out) {
    if (BigInt(res.length) >= 2n) {
      break;
    }
    res.push(x);
  }
  return res;
}

/** lengths: emptiness and counting */
export function summary(xs: readonly Item[]): string {
  if (xs.length === 0) {
    return "empty";
  }
  return xs.length > 0 ? `n=${BigInt(xs.length)}` : "never";
}

/** Map: build, update in place, look up, iterate pairs; Set: dedupe in order */
export function totalsByName(xs: readonly Item[]): Map<string, bigint> {
  const m = new Map<string, bigint>();
  for (const x of xs) {
    m.set(x.name, (m.get(x.name) ?? 0n) + x.cents);
  }
  return m;
}

export function biggestName(m: ReadonlyMap<string, bigint>): string {
  let best = "";
  let top = 0n;
  for (const [k, v] of m) {
    if (v > top) {
      top = v;
      best = k;
    }
  }
  return best;
}

export function byNameIndex(xs: readonly Item[], k: string): bigint | undefined {
  const m = new Map(xs.map((x): [string, bigint] => [x.name, x.cents]));
  return m.has(k) ? m.get(k) : undefined;
}

export function distinctNames(xs: readonly Item[]): string[] {
  const s = new Set(xs.map((x) => x.name));
  s.add("zzz");
  s.delete("a");
  return [...s];
}

export function nameCount(xs: readonly Item[]): bigint {
  return BigInt(new Set(xs.map((x) => x.name)).size);
}

export function dropKey(m: ReadonlyMap<string, bigint>, k: string): string[] {
  const c = new Map(m);
  c.delete(k);
  return [...c.keys()];
}

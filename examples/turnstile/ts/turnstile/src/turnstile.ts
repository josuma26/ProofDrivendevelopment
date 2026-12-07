// A coin-operated turnstile, as an actor: it reacts to one message at a time.

export type Mode = "locked" | "unlocked";
export type Msg = "coin" | "push";
export type State = { mode: Mode; coins: bigint; passes: bigint };

export function init(): State {
  return { mode: "locked", coins: 0n, passes: 0n };
}

/** A coin unlocks it (a coin while unlocked is refused: returned to the customer); a push while
 * unlocked lets one person through and locks it again; a push while locked is refused. */
export function step(s: State, m: Msg): State | undefined {
  if (m === "coin") {
    if (s.mode === "unlocked") return undefined;
    return { mode: "unlocked", coins: s.coins + 1n, passes: s.passes };
  }
  if (s.mode === "locked") return undefined;
  return { mode: "locked", coins: s.coins, passes: s.passes + 1n };
}

# turnstile: one machine, two languages

A coin-operated turnstile, written twice as an actor: in TypeScript (`ts/turnstile`) and in Rust
(`rust/turnstile_rs`). Each is translated to Lean (pdd-ts; Aeneas) and its transition system is
built from the code by `#pdd_actor`, so the rules below are proven of each implementation.

The turnstile is locked or unlocked and counts the coins it accepted and the people it let
through. It starts locked with both counts at zero. A coin unlocks a locked turnstile and is
counted; a coin while unlocked is refused. A push while unlocked lets one person through, counts
them and locks the turnstile; a push while locked is refused. In Rust the counts are 64-bit: a
message that would count past the largest value is refused (the code panics).

**Nobody passes without paying.** In every state the turnstile can reach, it has let through at
most as many people as it accepted coins.

**It never gets stuck.** In every state the turnstile can reach, some message is accepted, as
long as its counts have room to grow.

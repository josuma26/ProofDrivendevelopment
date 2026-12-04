# Dining philosophers

`n` philosophers (numbered `0 … n−1`, at least two of them) sit around a round table. Between
each pair of neighbours lies one fork: fork `i` lies between philosopher `i` and philosopher
`i+1`, wrapping around: the last philosopher (`n−1`) and philosopher `0` share fork `n−1`. Philosopher `i`
therefore uses forks `i` and `(i+1) mod n`.

Each philosopher is always in one of three phases: **thinking**, **hungry** (holding one fork,
waiting for the other) or **eating** (holding both forks). Everybody starts out thinking.

```mermaid
stateDiagram-v2
  [*] --> thinking
  thinking --> hungry: pick up first fork (if free)
  hungry --> eating: pick up second fork (if free)
  eating --> thinking: put both forks down
```

## Protocol
To avoid the classic deadlock, philosophers don't all reach for the same side: each philosopher
picks up the **lower-numbered** of their two forks first, then the higher-numbered one. A fork
can only be picked up when no one is holding it. A philosopher who is eating eventually puts
both forks down and goes back to thinking.

## Scheduling
The scheduler is fair in two ways. A philosopher who is eating is never ignored forever: it
eventually gets to put its forks down. And a hungry philosopher whose second fork keeps becoming
free is not ignored forever either: it eventually gets to pick it up. Thinking philosophers may
think forever.

## Requirements
- A fork is never held by two philosophers at the same time.
- The system never gets stuck: in every situation, some philosopher can make a move.
- Every hungry philosopher eventually gets to eat.

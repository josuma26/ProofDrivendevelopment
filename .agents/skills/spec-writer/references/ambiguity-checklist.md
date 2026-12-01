# Ambiguity checklist

For each requirement, ask:
- **Domain / edge cases**: empty input, zero, negative, max value, duplicates, unreachable, self-loops?
- **Arithmetic**: overflow (panic / wrap / saturate / error)? integer vs real? rounding? floats & NaN?
- **Failure**: what happens on invalid input — panic, error value, unspecified?
- **Quantifiers**: "a"/"the"/"any" — exists vs forall? "never"/"always" — in all reachable states?
- **Uniqueness / ties**: "the shortest path" when several exist? stable ordering?
- **Equivalence**: "identical"/"same" — same result only, or same panics/effects/complexity too?
- **Termination**: must it terminate on all inputs?
- **Time / state**: "after", "eventually", "while" — temporal meaning? which state is observed?
- **Units & representation**: units, coordinate frames, indexing (0/1-based), row/column major?
- **Scope**: which component/function does the sentence constrain? normative or explanatory?
- **Vagueness**: "fast", "small", "reasonable", "safe" — needs a measurable definition or must be marked informative.
- **Coverage**: behavior visible in the Rust (panics, extra functions, side effects) that the doc never mentions.

## Security (for anything that takes input from outside its trust boundary)
Ask for, or derive, an explicit **threat model** first: who is trusted (code, config, hardware),
who is not, and what the attacker can do (send anything? replay? reorder? forge identities, or
does the transport authenticate?). Then check each property real systems care about:
- **Crash / DoS by input**: "no input can make it panic". State it as a no-panic triple over
  *all* inputs, and make sure the generators include edge values (`i64::MIN`, max, 0, huge
  lengths): `-x`, `abs`, `x + 1`, divisions and indexing are the usual suspects.
- **Resource bounds**: queues, buffers and allocations bounded; what happens when full (refuse? drop
  oldest? block?), and is the sender told?
- **Authentication / authority**: which actions need which principal? State it as "every
  accepted X came from Y" with a history (ghost) variable.
- **Replay / freshness**: can a captured message be re-sent? Sequence numbers or nonces; "never
  accepted twice".
- **Input validation**: ranges, kinds and lengths of every field; unknown kinds rejected
  (fail-safe default).
- **Fail-safe states**: what happens on error or emergency (latching stop?), who can leave it,
  and can an attacker block the safety path (priority channel)?
- **Availability**: can an attacker starve legitimate users (flooding a shared queue)? Often a
  conscious trade-off: ask, don't assume.
- **Trusted computing base of the proof**: unmodelled library calls (axioms in `gen/`), the
  runtime, debug vs release overflow semantics.
Model attackers in protocol specs as extra actors in the transition system (inject any message
they could, replay recorded ones); for infinite attacker alphabets register a finite
`@[pdd_explore_model]` sample with a `SubsystemOf` requirement. Validate with mutants (drop a
check, and exploration must produce an attack trace).

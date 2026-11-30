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

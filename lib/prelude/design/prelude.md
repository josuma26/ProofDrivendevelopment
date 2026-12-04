# Prelude: dates

Provable code never reads the clock or the machine's time zone. A **local date** is a number of
days since 1970-01-01 in the proleptic Gregorian calendar; an **instant** is a number of
milliseconds since 1970-01-01T00:00:00Z. The time zone is always passed in, as an offset in
minutes.

- Floor division rounds toward minus infinity: for a positive divisor b, b·q ≤ a < b·(q + 1). The
  matching remainder is between 0 and b − 1.
- Converting a day number to year, month and day and back gives the same day number; converting a
  valid year, month and day to a day number and back gives the same date.
- The weekday is a number from 0 (Sunday) to 6 (Saturday).
- Adding days to a date and then more days is the same as adding their sum at once.
- The local date of a later instant, at the same offset, is never earlier.

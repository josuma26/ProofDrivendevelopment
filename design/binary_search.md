# Binary search

We need a lookup routine for sorted data. Callers hand us a sorted list of 32-bit
unsigned numbers together with a target value, and we tell them where the target is.

- If the target is in the list, return its position.
- If it isn't, say so (return nothing).
- The search should be fast — logarithmic time, as you'd expect from binary search.
- The list is never modified.

```mermaid
flowchart LR
  A[lo = 0, hi = len] --> B{lo < hi?}
  B -- no --> N[not found]
  B -- yes --> M[mid = middle of lo..hi]
  M --> C{a[mid] vs target}
  C -- equal --> F[found mid]
  C -- less --> L[lo = mid + 1] --> B
  C -- greater --> H[hi = mid] --> B
```

Callers are responsible for passing a sorted list; we don't check it.

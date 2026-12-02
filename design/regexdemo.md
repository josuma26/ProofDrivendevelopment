# Regex demo: parsers

Small parsers in the style of the finance dashboard's input checks.

- A plain amount is digits, optionally followed by a dot and one or two digits, ignoring spaces
  around it. Anything accepted as a plain amount, once trimmed, contains only digits and dots.
- A colour is `#` followed by exactly six hexadecimal digits.

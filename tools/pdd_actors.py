#!/usr/bin/env python3
"""Actors in an Aeneas-extracted Lean file (used by `tools/pdd extract`).

An actor is a pair `def P.init` / `def P.step` (P empty: the crate root, or one module path).
Prints, per actor, the `#pdd_actor` line, preceded by `deriving instance BEq, Hashable, Repr` for
the crate's types that can have them (exploring states hashes them; Aeneas derives nothing):
a type built from vectors, slices or boxes, or from such a type, is left out.
"""
import re, sys

src = open(sys.argv[1]).read()
ns = re.search(r"^namespace (\S+)", src, re.M).group(1)
defs = set(re.findall(r"^def (\S+)", src, re.M))
prefixes = sorted({d[: -len("step")] for d in defs if d == "step" or d.endswith(".step")})
actors = [p for p in prefixes if (p + "init") in defs]
if not actors:
    sys.exit(0)

# type blocks, in file order
blocks = re.findall(r"^((?:structure|inductive) (\S+).*?)(?=^\S|\Z)", src, re.M | re.S)
bad, ok = {"Vec", "Slice", "Box", "Array"}, []
blocked = set()
for body, name in blocks:
    words = set(re.findall(r"[\w.]+", body.split("\n", 1)[1] if "\n" in body else ""))
    short = {w.split(".")[-1] for w in words}
    if short & bad or words & blocked or {ns + "." + w for w in words} & blocked:
        blocked |= {name, ns + "." + name}
    else:
        ok.append(f"{ns}.{name}")
if ok:  # inside the crate's namespace: instance names (`instHashableMsg`) differ between crates
    print(f"namespace {ns}\nderiving instance BEq, Hashable, Repr for {', '.join(ok)}\nend {ns}\n")
for p in actors:
    print(f"#pdd_actor {ns}.{p[:-1]}" if p else f"#pdd_actor {ns}")

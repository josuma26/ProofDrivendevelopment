#!/usr/bin/env python3
"""Panic-path coverage: every place the extracted code can fail vs. the requirements.

Scans gen/Gen/**/*.lean for fallible operations (checked arithmetic, indexing, explicit fail,
asserts, unwrap/expect, calls to other fallible functions) and reports, per function:
  * the panic sites (op, Lean line, Rust source span of the enclosing function)
  * which approved/formalized specs mention the function (their ⦃ ⦄ triple proves "no panic
    under the precondition")
  * UNCOVERED: fallible function with no spec at all → the design doc says nothing about it
  * PRECONDITION GAP: covered only under a precondition → behaviour outside it is unspecified;
    the spec-writer should ask (cf. factorial overflow).
"""
import json, pathlib, re, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
from pdd_paths import design_dir, gen_files  # noqa: E402
REPORT = ROOT / ".lake" / "pdd-report.json"

# Scalar arithmetic in Aeneas output is always checked (monadic), with or without `←`.
OPS = [
    (r"\S\s\+\s\S", "overflow (+)"), (r"\S\s-\s\S", "underflow (-)"),
    (r"\S\s\*\s\S", "overflow (*)"), (r"\S\s/\s\S", "div by zero (/)"),
    (r"\S\s%\s\S", "div by zero (%)"), (r"index_usize|index_mut_usize|\.index\b", "out of bounds"),
    (r"\bfail\b\s*\.", "explicit panic"), (r"massert", "assert"),
    (r"unwrap|expect", "unwrap/expect"),
]

def functions(path):
    """Yield (name, source_span, body_lines[(lineno, text)]) for each def."""
    lines = path.read_text().splitlines()
    cur = None
    for i, l in enumerate(lines, 1):
        m = re.match(r"(?:@\[.*\]\s*)?def\s+([\w.]+)", l)
        if m:
            if cur: yield cur
            src = ""
            for j in range(max(0, i - 6), i):
                s = re.search(r"Source: '([^']+)', lines ([\d:\-]+)", lines[j])
                if s: src = f"{s.group(1)}:{s.group(2)}"
            cur = (m.group(1), src, [])
        elif cur and l.strip().startswith(("end ", "/--")):
            yield cur; cur = None
        elif cur:
            cur[2].append((i, l))
    if cur: yield cur

def assumptions(docs):
    """Lean names of `kind: assumption` requirements in these docs."""
    from pdd_reqs import parse_reqs
    out = set()
    for d in docs:
        p = design_dir(d) / f"{d}.reqs.md"
        if p.exists():
            out |= {f["lean"].strip() for f in parse_reqs(p)[1].values()
                    if f.get("kind") == "assumption" and f.get("lean", "—").strip() not in ("—", "")}
    return out

def acknowledged(docs):
    """{lean predicate name: on-violation text} for assumption requirements that state what
    happens outside the precondition (e.g. "unspecified — caller's responsibility")."""
    from pdd_reqs import parse_reqs
    out = {}
    for d in docs:
        p = design_dir(d) / f"{d}.reqs.md"
        if not p.exists(): continue
        for rid, f in parse_reqs(p)[1].items():
            if f.get("on-violation") and f.get("lean", "—") not in ("—", ""):
                out[f["lean"].strip()] = f["on-violation"]
    return out

def main():
    report = json.loads(REPORT.read_text()) if REPORT.exists() else []
    from pdd_reqs import approval_state
    fns = {}
    for f in gen_files():
        ns = re.search(r"^namespace (\w+)", f.read_text(), re.M)
        ns = ns.group(1) if ns else ""
        for name, src, body in functions(f):
            code = [(ln, l.split("--")[0]) for ln, l in body]
            sites = [(ln, what) for ln, l in code for pat, what in OPS if re.search(pat, l)]
            idents = {c for _, l in code for c in re.findall(r"[A-Za-z_][\w.]*", l)}
            fns[f"{ns}.{name}"] = dict(file=f.name, src=src, sites=sites, idents=idents)
    for k, info in fns.items():   # calls = other extracted functions mentioned in the body
        info["calls"] = {o for o in fns if o != k and
                         (o in info["idents"] or o.split(".", 1)[1] in info["idents"])}
    # propagate fallibility through calls (callee may panic → caller may panic)
    def fallible(k, seen=()):
        if fns[k]["sites"]: return True
        return any(fallible(c, seen + (k,)) for c in fns[k]["calls"] if c not in seen)
    gaps = 0
    for k, info in fns.items():
        if not fallible(k): continue
        # loop helpers are covered through their public wrapper
        public = re.sub(r"(_loop\d*)+(\.body)?$", "", k)
        specs = [r for r in report if r.get("kind") != "predicate" and
                 re.search(rf"\b{re.escape(public)}\b", r["statement"])]
        if k != public: continue
        print(f"\n{k}  ({info['src']})")
        for ln, what in sorted(set(info["sites"])):
            print(f"    L{ln:<4} {what}")
        sub = [s for s in fns if re.match(re.escape(k) + r"(_loop\d*)+(\.body)?$", s)]
        for s in sub:
            for ln, what in sorted(set(fns[s]["sites"])):
                print(f"    L{ln:<4} {what}   (in {s.split('.', 1)[1]})")
        if not specs:
            print("  ✖ UNCOVERED: can panic, but no requirement mentions this function"); gaps += 1
            continue
        for r in specs:
            st = approval_state(r)
            has_pre = "→" in r["statement"] or "Implements" in r["statement"]
            print(f"  ✔ no-panic claimed by {r['req']} ({st}{', proven' if r['proven'] else ''})"
                  + ("  — only under its precondition" if has_pre else ""))
        # Per-precondition acknowledgement: every assumption predicate used by the covering specs
        # must carry `on-violation:` in reqs.md; otherwise the gap stays open.
        has_pre = all("→" in r["statement"] or "Implements" in r["statement"] for r in specs)
        flagged_any = False
        for doc in sorted({r["req"].split("#")[0] for r in specs}):
            dspecs = [r for r in specs if r["req"].startswith(doc + "#")]
            assum = assumptions({doc})
            used = sorted({a for r in dspecs for a in assum
                           if re.search(rf"\b{re.escape(a.rsplit('.', 1)[1])}\b", r["statement"])})
            acks = acknowledged({doc})
            for a in used:
                if a in acks: print(f"  ✔ [{doc}] {a.rsplit('.', 1)[1]}: on violation → {acks[a]}")
            unacked = [a for a in used if a not in acks]
            if unacked:
                print(f"  ⚠ [{doc}] PRECONDITION GAP: behaviour when {', '.join(a.rsplit('.', 1)[1] for a in unacked)} "
                      "is violated is unspecified → add `on-violation:` (if the doc says) or ask")
                flagged_any = True
            elif not used and has_pre:
                print(f"  ⚠ [{doc}] PRECONDITION GAP: specs have preconditions not tagged as assumptions "
                      "→ behaviour outside them is unspecified; ask"); flagged_any = True
        gaps += flagged_any
    return 2 if gaps else 0

if __name__ == "__main__":
    sys.path.insert(0, str(ROOT / "tools"))
    sys.exit(main())

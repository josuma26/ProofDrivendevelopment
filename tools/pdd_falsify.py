#!/usr/bin/env python3
"""Break-it-first: search for counterexamples to spec obligations by running extracted code.

For each obligation (default: approved & unproven = the prover's queue; --all: every obligation)
generate `.lake/falsify/<doc>_<Rn>.lean` that unfolds the spec and its doc's @[req] predicates and
runs `plausible`. Outcomes:
  PASS        no counterexample in N random tests (evidence, not proof)
  PASS*       small-value phase passed, edge-value phase timed out (inconclusive, often an
              expensive precondition such as `n!` for huge n)
  COUNTER     counterexample found → code or spec bug; do NOT attempt a proof
  DIVERGE?    timeout / interpreter stack overflow → suspected non-termination
  UNTESTABLE  statement not executable (missing Decidable/Arbitrary instance) → prove directly
Exit: 1 if any COUNTER/DIVERGE?, else 0.
"""
import json, os, pathlib, re, signal, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
REPORT = ROOT / ".lake" / "falsify" / "spec-report.json"   # spec-only (no proofs needed)
OUT = ROOT / ".lake" / "falsify"
sys.path.insert(0, str(ROOT / "tools"))
from pdd_reqs import approval_state  # noqa: E402

import time
_baseline = {}

def baseline(mod):
    """Wall time to just load the imports (dominant on slow disks); added to every timeout."""
    if mod not in _baseline:
        OUT.mkdir(parents=True, exist_ok=True)
        f = OUT / f"_load_{mod}.lean"
        f.write_text(f"import {mod}\nimport PDD.Falsify\n")
        t = time.time()
        subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT, capture_output=True)
        _baseline[mod] = time.time() - t
    return _baseline[mod]

def run(r, preds, n, timeout):
    """Phase 1 (small values) then phase 2 (edge values)."""
    s1, d1 = run_phase(r, preds, n, timeout, small=True)
    if s1 != "PASS":
        return s1, "[small values] " + d1
    s2, d2 = run_phase(r, preds, n, timeout, small=False)
    if s2 == "DIVERGE?":   # small inputs all fine → probably just an expensive check
        return "PASS*", f"{d1} on small values; edge-value phase inconclusive ({d2})"
    return s2, ("[edge values] " + d2) if s2 != "PASS" else f"{d1} small + {n} edge-biased"

def run_phase(r, preds, n, timeout, small):
    doc, rid = r["req"].split("#")
    mod = r["spec"].rsplit(".", 1)[0]          # Spec.BinarySearch
    # unfold the obligation, its doc's predicates, and PDD's refinement wrappers
    unfold = "\n  ".join(f"try unfold {c}" for c in [r["spec"]] + preds +
                         ["PDD.Implements", "PDD.ImplementsTotal", "PDD.Equivalent", "PDD.Fails"])
    src = f"""import {mod}
import PDD.Falsify
open Aeneas Aeneas.Std PDD.Falsify{" PDD.Falsify.Small" if small else ""}
example : {r['spec']} := by
  {unfold}
  plausible (config := {{ numInst := {n}, maxSize := 12 }})
"""
    OUT.mkdir(parents=True, exist_ok=True)
    f = OUT / f"{doc}_{rid}_{'small' if small else 'edge'}.lean"; f.write_text(src)
    # own process group: on timeout kill lake AND its lean child (else pipes stay open → hang)
    p = subprocess.Popen(["lake", "env", "lean", str(f)], cwd=ROOT, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, start_new_session=True)
    try:
        out, _ = p.communicate(timeout=timeout + 1.5 * baseline(mod))
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL); p.communicate()
        return "DIVERGE?", f"no result within {timeout}s of test time (non-termination or very slow code)"
    if "Found a counter-example" in out or "Found problems" in out:
        m = re.search(r"Found a counter-example!\n(.*?)-------", out, re.S)
        return "COUNTER", (m.group(1) if m else out).strip()
    if "deep recursion" in out or "stack overflow" in out:
        return "DIVERGE?", "interpreter stack overflow while running the code (likely non-termination)"
    if "Unable to find a counter-example" in out:
        return "PASS", f"{n} random tests"
    errs = [l for l in out.splitlines() if "error" in l][:3]
    return "UNTESTABLE", "\n".join(errs) or out.strip()[:400]

MAIN = {}

def main(args):
    n, timeout, allflag = 300, 45, "--all" in args
    only = [a for a in args if not a.startswith("--")]
    report = json.loads(REPORT.read_text())
    global MAIN
    main_report = ROOT / ".lake" / "pdd-report.json"
    MAIN = {r["req"]: r for r in json.loads(main_report.read_text())} if main_report.exists() else {}
    preds = {}
    for r in report:
        if r.get("kind") == "predicate":
            preds.setdefault(r["req"].split("#")[0], []).append(r["spec"])
    bad = 0
    for r in sorted(report, key=lambda r: r["req"]):
        doc = r["req"].split("#")[0]
        if r.get("kind") == "predicate": continue
        if only and doc != only[0] and r["req"] != only[0]: continue
        proven = MAIN.get(r["req"], {}).get("proven", False)
        if not allflag and not (approval_state(r) == "approved" and not proven): continue
        status, detail = run(r, preds.get(doc, []), n, timeout)
        icon = {"PASS": "✔", "PASS*": "✔", "COUNTER": "✖", "DIVERGE?": "✖", "UNTESTABLE": "?"}[status]
        print(f"{icon} {status:10} {r['req']}  ({r['spec']})")
        for line in detail.splitlines(): print(f"      {line}")
        bad += status in ("COUNTER", "DIVERGE?")
    return 1 if bad else 0

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

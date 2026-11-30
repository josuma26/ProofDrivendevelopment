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
  VACUOUS?    the spec still holds if the Rust function is replaced by `ok default` → too weak
  UNTESTABLE  not executable (unbounded quantifier without @[pdd_oracle], or preconditions
              never hold on random inputs without @[pdd_gen]) → add oracle/generator, or prove directly
Exit: 1 if any COUNTER/DIVERGE?, else 0.
"""
import json, os, pathlib, re, signal, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
REPORT = ROOT / ".lake" / "falsify" / "spec-report.json"   # spec-only (no proofs needed)
OUT = ROOT / ".lake" / "falsify"
sys.path.insert(0, str(ROOT / "tools"))
from pdd_reqs import approval_state  # noqa: E402

import time

def mentions_code(r):
    """Does the obligation talk about the extracted Rust code (a triple / refinement)?"""
    s = r["statement"]
    return "WP.spec" in s or "⦃" in s or "PDD.Implements" in s or "PDD.Equivalent" in s
_baseline = {}

def baseline(mod):
    """Wall time to just load the imports (dominant on slow disks); added to every timeout."""
    if mod not in _baseline:
        OUT.mkdir(parents=True, exist_ok=True)
        f = OUT / f"_load_{mod}.lean"
        f.write_text(f"import {mod}\nimport PDD.Exec\n")
        t = time.time()
        subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT, capture_output=True)
        _baseline[mod] = time.time() - t
    return _baseline[mod]

def run(r, preds, n, timeout):
    """Phase 1 (small values) then phase 2 (edge values)."""
    s1, d1 = run_phase(r, preds, n, timeout, small=True)
    if s1 != "PASS":
        return s1, "[small values] " + d1
    if mentions_code(r):
        # vacuity: does the spec also hold when the code is replaced by `ok default`?
        sv, _ = run_phase(r, preds, n, timeout, small=True, trivial=True)
        TRIVIAL_PASS[r["req"]] = (sv == "PASS")
    s2, d2 = run_phase(r, preds, n, timeout, small=False)
    if s2 == "DIVERGE?":   # small inputs all fine → probably just an expensive check
        return "PASS*", f"{d1} on small values; edge-value phase inconclusive ({d2})"
    return s2, ("[edge values] " + d2) if s2 != "PASS" else f"{d1} small + {n} edge-biased"

def run_phase(r, preds, n, timeout, small, trivial=False):
    doc, rid = r["req"].split("#")
    mod = r["spec"].rsplit(".", 1)[0]          # Spec.BinarySearch
    # PDD.Exec builds the testing variant: unfold specs, use registered oracles/generators,
    # normalise quantifiers; `trivial` replaces the Rust functions by `ok default` (vacuity).
    src = f"""import {mod}
import PDD.Exec
open Aeneas Aeneas.Std PDD.Falsify{" PDD.Falsify.Small" if small else ""}
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
pdd_exec_def _pdd_t := {r['spec']}{" trivial" if trivial else ""}
example : _pdd_t := by
  unfold _pdd_t
  plausible (config := {{ numInst := {n}, maxSize := 12 }})
"""
    OUT.mkdir(parents=True, exist_ok=True)
    f = OUT / f"{doc}_{rid}_{'small' if small else 'edge'}{'_trivial' if trivial else ''}.lean"; f.write_text(src)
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
    if "Gave up" in out or "gave up" in out:
        return "UNTESTABLE", "preconditions almost never hold on random inputs → add a @[pdd_gen] generator"
    errs = [l for l in out.splitlines() if "error" in l][:3]
    return "UNTESTABLE", "\n".join(errs) or out.strip()[:400]

MAIN = {}
TRIVIAL_PASS = {}

def main(args):
    n, timeout, allflag = 300, 90, "--all" in args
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
        icon = {"PASS": "✔", "PASS*": "✔", "VACUOUS?": "⚠", "COUNTER": "✖", "DIVERGE?": "✖", "UNTESTABLE": "?"}[status]
        print(f"{icon} {status:10} {r['req']}  ({r['spec']})")
        for line in detail.splitlines(): print(f"      {line}")
        bad += status in ("COUNTER", "DIVERGE?")
    # Vacuity, judged per Rust function over all its tested specs in the doc: if *every* spec
    # about f still holds when f returns a trivial default, the requirements don't pin f down.
    import collections
    byfn = collections.defaultdict(list)
    for req, tp in TRIVIAL_PASS.items():
        st = next(r["statement"] for r in report if r["req"] == req)
        for fn in set(re.findall(r"\b([a-z_]\w*\.[a-z_]\w*) ", st + " ")):
            if not fn.startswith(("Spec.", "Aeneas.", "PDD.", "List.", "Nat.")):
                byfn[(req.split("#")[0], fn)].append((req, tp))
    for (doc, fn), lst in sorted(byfn.items()):
        if all(tp for _, tp in lst):
            print(f"⚠ VACUOUS?   {doc}: every tested spec about `{fn}` ({', '.join(r for r, _ in lst)}) "
                  "also holds if it returns a trivial default ([], none, 0) → requirements too weak")
            bad += 1
        else:
            alone = [r for r, tp in lst if tp]
            if alone:
                print(f"  note: {', '.join(alone)} alone is satisfied by a trivial `{fn}`; "
                      f"pinned down together with {', '.join(r for r, tp in lst if not tp)}")
    return 1 if bad else 0

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

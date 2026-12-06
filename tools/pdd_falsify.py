#!/usr/bin/env python3
"""Break-it-first: search for counterexamples to spec obligations by running extracted code.

For each obligation (default: approved & unproven = the prover's queue; --all: every obligation)
build its testing variant (PDD.Exec: unfold @[req] defs, oracles, generators, `decide`) and run
`plausible`. All obligations of a doc share one Lean file per phase (.lake/falsify/<doc>_<phase>.lean;
phases small/trivial/edge run in parallel). Outcomes:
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
import json, os, pathlib, re, signal, subprocess, sys, time

ROOT = pathlib.Path(__file__).resolve().parent.parent
REPORT = ROOT / ".lake" / "falsify" / "spec-report.json"   # spec-only (no proofs needed)
OUT = ROOT / ".lake" / "falsify"
sys.path.insert(0, str(ROOT / "tools"))
from pdd_paths import module_file  # noqa: E402
from pdd_reqs import approval_state, spec_hash  # noqa: E402

import time

def mentions_code(r):
    """Does the obligation talk about the extracted Rust code (a triple / refinement)?"""
    s = r["statement"]
    return "WP.spec" in s or "⦃" in s or "PDD.Implements" in s or "PDD.Equivalent" in s

# ---------------------------------------------------------------------------------------------
# Batched runner (TF.1): one Lean process per (doc, phase) instead of per (spec, phase); the
# three phases run in parallel. Imports (~60 s with Mathlib) are paid once per phase, not per spec.
# Each case is wrapped in `pdd_case` (PDD.Exec), which streams START/result lines to a progress
# file; a watchdog kills the process when one case exceeds `timeout`, records DIVERGE? for it and
# restarts the batch with the remaining cases.
# ---------------------------------------------------------------------------------------------
PHASES = ("small", "trivial", "edge")
VERBOSE = "--verbose" in sys.argv
_T0 = time.time()
def vlog(msg):
    if VERBOSE: print(f"  [{time.time() - _T0:6.1f}s] {msg}", file=sys.stderr, flush=True)
_lean_path = None

def lean_path():
    global _lean_path
    if _lean_path is None:
        _lean_path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT,
                                    capture_output=True, text=True).stdout.strip()
    return _lean_path

def is_lts(r):
    """Protocol-level obligation (PDD.LTS): explored exhaustively/boundedly instead of sampled."""
    st = r["statement"]
    return "PDD.LTS.Invariant" in st or "PDD.LTS.DeadlockFree" in st or "PDD.LTS.LeadsTo" in st

def case_src(r, phase, n, prog, idx):
    rid = r["req"].split("#")[1]
    if is_lts(r):
        # state-space search (PDD.LTSExec); `∀ n : ℕ` instantiated with small values
        return f'pdd_case "{prog}" "{r["req"]}"\n#pdd_explore {r["spec"]}\n'
    t = f"_pdd_{rid}_{phase}"
    opens = "open PDD.Falsify.Small in\n" if phase in ("small", "trivial") else ""
    return (f'pdd_case "{prog}" "def:{r["req"]}"\n'
            f'pdd_exec_def {t} := {r["spec"]}{" trivial" if phase == "trivial" else ""}\n'
            f'pdd_case "{prog}" "{r["req"]}"\n{opens}'
            f'example : {t} := by\n  unfold {t}\n'
            f'  plausible (config := {{ numInst := {n}, maxSize := 12 }})\n')

def classify(msgs):
    out = "\n".join(m["text"] for m in msgs)
    if "Found a counter-example" in out or "Found problems" in out:
        m = re.search(r"Found a counter-example!\n(.*?)-------", out, re.S)
        return "COUNTER", (m.group(1) if m else out).strip()
    if "deep recursion" in out or "stack overflow" in out:
        return "DIVERGE?", "interpreter stack overflow while running the code (likely non-termination)"
    if "Unable to find a counter-example" in out:
        return "PASS", (out.strip() if "states" in out else "")   # LTS: exploration summary
    if "Gave up" in out or "gave up" in out:
        return "UNTESTABLE", "preconditions almost never hold on random inputs → add a @[pdd_gen] generator"
    errs = [m["text"] for m in msgs if m["severity"] == "error"][:3]
    return "UNTESTABLE", "\n".join(errs)[:400] or out.strip()[:400] or "no result"

def matrix_header(mod):
    """Specs over Mathlib `Matrix`: instance search can't see that a matrix *variable* applied to
    indices (`A i j`) is a function, so `∀ i j, A i j ≤ …` / `A = B` aren't found `Decidable`.
    Making `Matrix` reducible in the (testing-only) batch file fixes it; proofs are unaffected."""
    src = module_file(mod)
    if src is not None and "Matrix" in src.read_text():
        return "set_option allowUnsafeReducibility true\nattribute [local reducible] Matrix\n"
    return ""

def run_batch(doc, mod, reqs, phase, n, timeout, startup=900):
    """Run all `reqs` of one doc in one phase; returns {req: (status, detail)}."""
    OUT.mkdir(parents=True, exist_ok=True)
    results, todo, defs_failed = {}, list(reqs), {}
    while todo:
        prog = OUT / f"{doc}_{phase}.progress.jsonl"
        prog.write_text("")
        f = OUT / f"{doc}_{phase}.lean"
        f.write_text(f"import {mod}\nimport PDD.Exec\nimport PDD.LTSExec\nopen Aeneas Aeneas.Std PDD.Falsify\n"
                     + ts_header(mod) +
                     "set_option synthInstance.maxSize 4096\n"
                     "set_option synthInstance.maxHeartbeats 400000\n"
                     + matrix_header(mod)
                     + "".join(case_src(r, phase, n, prog, i) for i, r in enumerate(todo)))
        vlog(f"{doc}/{phase}: start batch of {len(todo)}")
        p = subprocess.Popen(["lean", str(f)], cwd=ROOT, stdout=subprocess.DEVNULL,
                             stderr=subprocess.DEVNULL, start_new_session=True,
                             env=dict(os.environ, LEAN_PATH=lean_path()))
        t0 = time.time(); current = None; hung = None
        first_seen = {}   # tag -> wall time its START line was first observed (file is re-read)
        while True:
            done = p.poll() is not None
            for line in prog.read_text().splitlines():
                if line.startswith("START\t"):
                    tag = line[6:]
                    first_seen.setdefault(tag, time.time())
                    current = None if (tag.startswith("def:") or tag in results) else tag
                    continue
                j = json.loads(line)
                if j["tag"].startswith("def:"):
                    if any(m["severity"] == "error" for m in j["messages"]):
                        defs_failed[j["tag"][4:]] = "\n".join(m["text"] for m in j["messages"])[:400]
                elif j["tag"] not in results:
                    results[j["tag"]] = classify(j["messages"])
                    if j["tag"] == current: current = None
            if done: break
            now = time.time()
            if current and now - first_seen[current] > timeout:
                hung = current
            elif not current and not results and now - t0 > startup:
                hung = "__startup__"
            if hung:
                vlog(f"{doc}/{phase}: {hung} exceeded the time limit → kill")
                os.killpg(p.pid, signal.SIGKILL); p.wait(); vlog(f"{doc}/{phase}: killed"); break
            time.sleep(0.5)
        vlog(f"{doc}/{phase}: batch ended, {len(results)} results")
        if hung == "__startup__":
            for r in todo: results.setdefault(r["req"], ("UNTESTABLE", "batch did not start (import/elaboration too slow)"))
        elif hung:
            results[hung] = ("DIVERGE?", f"no result within {timeout}s of test time (non-termination or very slow code)")
        elif current:   # process died mid-case (e.g. native stack overflow)
            results[current] = ("DIVERGE?", "Lean process crashed while running this case (likely non-termination)")
        for k, v in defs_failed.items():
            if results.get(k, ("UNTESTABLE",))[0] == "UNTESTABLE":
                results[k] = ("UNTESTABLE", v)
        rest = [r for r in todo if r["req"] not in results]
        if len(rest) == len(todo):     # no progress at all → give up on the rest
            for r in rest: results[r["req"]] = ("UNTESTABLE", "no result (batch failed)")
            rest = []
        todo = rest
    return results

def run_doc(doc, mod, reqs, n, timeout):
    """All phases in parallel; combine as before: small → (vacuity) → edge."""
    from concurrent.futures import ThreadPoolExecutor
    code = [r for r in reqs if mentions_code(r) and not is_lts(r)]
    with ThreadPoolExecutor(3) as ex:
        sampled = [r for r in reqs if not is_lts(r)]   # LTS obligations: one exploration suffices
        futs = {ph: ex.submit(run_batch, doc, mod, rs, ph, n, timeout if ph != "edge" else max(20, timeout // 3))
                # edge phase: a timeout there only ever means PASS* (inconclusive), so wait less
                for ph, rs in (("small", reqs), ("trivial", code), ("edge", sampled)) if rs}
        res = {ph: f.result() for ph, f in futs.items()}
    out = {}
    for r in reqs:
        k = r["req"]
        s1, d1 = res["small"][k]
        if s1 != "PASS":
            out[k] = (s1, "[small values] " + d1); continue
        if is_lts(r):
            out[k] = ("PASS", d1.strip() or "explored"); continue
        if k in res.get("trivial", {}):
            TRIVIAL_PASS[k] = res["trivial"][k][0] == "PASS"
        s2, d2 = res["edge"][k]
        if s2 == "DIVERGE?":
            out[k] = ("PASS*", f"{n} random tests on small values; edge-value phase inconclusive ({d2})")
        elif s2 == "PASS":
            out[k] = ("PASS", f"{n} random tests small + {n} edge-biased")
        else:
            out[k] = (s2, "[edge values] " + d2)
    return out

MAIN = {}
TRIVIAL_PASS = {}

FZ = ROOT / ".lake" / "falsify" / "results.json"

def ts_header(mod):
    """Specs about pdd-ts code: small-biased Int and a small String pool (ids collide)."""
    src = module_file(mod)
    if src is None:
        return ""
    text = src.read_text()
    return "open PDD.Falsify.Data\n" if ("import Gen.TS." in text or "import Gen.ML." in text) else ""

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
    sel = []
    for r in sorted(report, key=lambda r: r["req"]):
        doc = r["req"].split("#")[0]
        if r.get("kind") == "predicate": continue
        if only and doc != only[0] and r["req"] != only[0]: continue
        proven = MAIN.get(r["req"], {}).get("proven", False)
        if not allflag and not (approval_state(r) == "approved" and not proven): continue
        sel.append(r)
    docs = {}
    for r in sel: docs.setdefault(r["req"].split("#")[0], []).append(r)
    for doc, reqs in docs.items():
        mod = reqs[0]["spec"].rsplit(".", 1)[0]
        t = time.time()
        res = run_doc(doc, mod, reqs, n, timeout)
        print(f"── {doc}: {len(reqs)} obligations, {time.time() - t:.0f}s")
        store = json.loads(FZ.read_text()) if FZ.exists() else {}
        for r in reqs:
            store[r["req"]] = {"status": res[r["req"]][0], "hash": spec_hash(r),
                               "at": time.strftime("%Y-%m-%dT%H:%M:%S")}
        FZ.parent.mkdir(parents=True, exist_ok=True)
        FZ.write_text(json.dumps(store, indent=1, sort_keys=True))
        for r in reqs:
            status, detail = res[r["req"]]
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

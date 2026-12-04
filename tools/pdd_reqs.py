#!/usr/bin/env python3
"""Validate design/*.reqs.md against their source docs and the Lean coverage report.

Checks:
  * every requirement's `source` quote still occurs in the design doc   (else: STALE → re-extract)
  * design doc changed since last extraction (hash mismatch)            (else: OUTDATED)
  * every `formalized` requirement has a @[req] spec in Lean, and it is proven
  * every @[req] in Lean refers to an existing requirement
  * `ambiguous` requirements are listed as open questions
  * every formalized spec is APPROVED by the user (design/<x>.approvals.json), and its
    statement/back-translation hasn't changed since approval
Exit code: 0 all good · 1 errors · 2 only open items (ambiguous / unapproved / unproven)

Subcommands:
  pdd_reqs.py                      validate + coverage (default)
  pdd_reqs.py review [doc] [--list] show specs awaiting approval; interactive approve/reject
  pdd_reqs.py approve doc[#Rn] [--by WHO] [--note TEXT]
  pdd_reqs.py reject doc#Rn "what's wrong" [--by WHO]
  pdd_reqs.py approve <doc#Rn|doc> approve non-interactively (all pending in doc if no #Rn)
  pdd_reqs.py pending [doc]        machine-readable list of approved-but-unproven reqs (for lean-prover)
  pdd_reqs.py hash <file>          design-doc hash for reqs.md
"""
import datetime, getpass, hashlib, json, re, sys, pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
from pdd_paths import design_dir, design_files, source_of  # noqa: E402  (units: lib/*, examples/*)
REPORT = ROOT / ".lake" / "pdd-report.json"

def norm(s: str) -> str:
    return re.sub(r"\s+", " ", s).strip()

def parse_reqs(path: pathlib.Path):
    text = path.read_text()
    meta = dict(re.findall(r"^(source|source-hash):\s*(.+)$", text, re.M))
    reqs = {}
    for block in re.split(r"^## ", text, flags=re.M)[1:]:
        rid, _, body = block.partition("\n")
        fields = dict(re.findall(r"^- (\w[\w-]*):\s*(.*)$", body, re.M))
        reqs[rid.strip()] = fields
    return meta, reqs

def doc_hash(p: pathlib.Path) -> str:
    return hashlib.sha256(norm(p.read_text()).encode()).hexdigest()[:16]

def load_report():
    if not REPORT.exists():
        return {}
    return {r["req"]: r for r in json.loads(REPORT.read_text())}

def dep_names(r):
    """Names of the spec definitions a statement depends on (first line of each entry)."""
    return [l.split(" := ")[0] for l in r.get("deps", "").splitlines()
            if l.startswith("Spec.") and " := " in l]

def spec_hash_v1(r) -> str:
    """Legacy: statement + docstring only (dependencies not covered)."""
    return hashlib.sha256((norm(r["statement"]) + "\n" + norm(r["doc"])).encode()).hexdigest()[:16]

def spec_hash(r) -> str:
    """Statement + docstring + the spec definitions it depends on (TR.1)."""
    return hashlib.sha256((norm(r["statement"]) + "\n" + norm(r["doc"]) + "\n" +
                           norm(r.get("deps", ""))).encode()).hexdigest()[:16]

def approvals_path(doc): return design_dir(doc) / f"{doc}.approvals.json"

def load_approvals(doc):
    p = approvals_path(doc)
    return json.loads(p.read_text()) if p.exists() else {}

def save_approvals(doc, a):
    approvals_path(doc).write_text(json.dumps(a, indent=2, sort_keys=True) + "\n")

def _current_hash(a, r):
    """Hash under the scheme the approval was recorded with (v1 = legacy, no dependencies)."""
    return spec_hash(r) if a.get("scheme") == 2 else spec_hash_v1(r)

def approval_state(r):
    """'approved' | 'changed' | 'unapproved' | 'rejected' for a report entry."""
    doc, rid = r["req"].split("#")
    a = load_approvals(doc).get(rid)
    if a is None: return "unapproved"
    if a.get("decision") == "rejected" and a["hash"] == _current_hash(a, r): return "rejected"
    return "approved" if a["hash"] == _current_hash(a, r) else "changed"

def is_legacy(r):
    doc, rid = r["req"].split("#")
    a = load_approvals(doc).get(rid)
    return a is not None and a.get("scheme") != 2

def migrate(args) -> int:
    """Upgrade legacy approvals (v1 hash: statement + docstring) whose v1 hash still matches to the
    v2 scheme (also covering dependencies), accepting the dependencies as they are *now*. Prints
    every upgraded approval; review them if a dependency changed after the original approval."""
    n = 0
    for k, r in sorted(load_report().items()):
        doc, rid = k.split("#")
        a = load_approvals(doc)
        e = a.get(rid)
        if e and e.get("scheme") != 2 and e["hash"] == spec_hash_v1(r):
            e["hash"], e["scheme"] = spec_hash(r), 2
            e["note"] = (e.get("note", "") + " [migrated to v2 hash: dependencies as of " +
                         datetime.datetime.now().isoformat(timespec="seconds") + "]").strip()
            save_approvals(doc, a); n += 1
            print(f"↑ {k}  ({len(dep_names(r))} dependencies)")
    print(f"{n} approvals migrated")
    return 0

def reqs_index():
    out = {}
    for rf in design_files("*.reqs.md"):
        doc = rf.name.removesuffix(".reqs.md")
        for rid, f in parse_reqs(rf)[1].items():
            out[f"{doc}#{rid}"] = f
    return out

FALSIFY_RESULTS = ROOT / ".lake" / "falsify" / "results.json"

def falsify_results():
    """Last falsify verdict per requirement: {req: {status, hash, at}} (written by pdd_falsify)."""
    return json.loads(FALSIFY_RESULTS.read_text()) if FALSIFY_RESULTS.exists() else {}

def show(r, req):
    kind = "definition" if r.get("kind") == "predicate" else "obligation"
    print(f"\n━━ {r['req']}  [{kind}] ({approval_state(r)})  {r['spec']}")
    if req:
        print(f"  design says : \"{req.get('source','').strip(chr(34))}\"")
        print(f"  requirement : {req.get('statement','')}")
    print(f"  spec says   : {r['doc']}")
    print("  Lean        : " + r["statement"].replace("\n", "\n                "))
    fz = falsify_results().get(r["req"])
    is_assumption = (req or {}).get("kind") == "assumption"
    if fz is None and r.get("kind") != "predicate":
        print("  falsify     : ⚠ never run → tools/pdd falsify " + r["req"].split("#")[0] + " --all")
    elif fz:
        st, stale = fz["status"], fz["hash"] != spec_hash(r)
        icon = {"PASS": "✔", "PASS*": "✔", "COUNTER": "✖", "DIVERGE?": "✖", "VACUOUS?": "⚠"}.get(st, "?")
        line = f"  falsify     : {icon} {st}" + ("  (spec changed since; re-run)" if stale else "")
        if st == "UNTESTABLE":
            line += ("  — expected for an assumption" if is_assumption else
                     "  ⚠ NOT TESTED: nothing checked this statement; review it extra carefully "
                     "(cmdlink/rover C1 slipped through like this)")
        print(line)
    names = [n.split(".")[-1] for n in dep_names(r) if not n.split(".")[-1].startswith(("match_", "inst", "casesOn", "rec", "ctorIdx", "_"))]
    if names:
        print("  depends on  : " + ", ".join(names) + "  (covered by the approval)")

def record(r, decision, note="", by=None):
    doc, rid = r["req"].split("#")
    a = load_approvals(doc)
    a[rid] = {"hash": spec_hash(r), "scheme": 2, "decision": decision, "by": by or getpass.getuser(),
              "at": datetime.datetime.now().isoformat(timespec="seconds"), "note": note}
    save_approvals(doc, a)

def review(args) -> int:
    report, reqs = load_report(), reqs_index()
    only = [a for a in args if not a.startswith("--")]
    pend = [r for k, r in sorted(report.items())
            if approval_state(r) in ("unapproved", "changed")
            and (not only or k.split("#")[0] == only[0] or k == only[0])]
    if not pend:
        print("nothing awaiting approval"); return 0
    for r in pend:
        show(r, reqs.get(r["req"]))
        if "--list" in args or not sys.stdin.isatty():
            continue
        ans = input("  approve? [y]es / [n]o (reject, with note) / [s]kip: ").strip().lower()
        if ans.startswith("y"): record(r, "approved"); print("  ✔ approved")
        elif ans.startswith("n"):
            record(r, "rejected", input("  what's wrong? ")); print("  ✖ rejected — spec-writer will revise")
    return 0

def _opt(args, name):
    """Value of `--name VALUE` in args (None if absent)."""
    return args[args.index(name) + 1] if name in args and args.index(name) + 1 < len(args) else None

def approve(args) -> int:
    """approve doc[#Rn] [doc#Rm …] [--by WHO] [--note TEXT]. `--by` records a delegated reviewer
    (e.g. "claude (delegated by <user>)") instead of the OS user."""
    report = load_report()
    vals = {_opt(args, "--note"), _opt(args, "--by")} - {None}
    tgts = [a for a in args if not a.startswith("--") and a not in vals]
    hits = [r for k, r in report.items() if any(k == t or k.split("#")[0] == t for t in tgts)]
    hits = [r for r in hits if approval_state(r) != "approved"]
    unknown = [t for t in tgts if not any(k == t or k.split("#")[0] == t for k in report)]
    for t in unknown: print(f"✖ no such spec or doc: {t}")
    for r in hits:
        record(r, "approved", _opt(args, "--note") or "", _opt(args, "--by")); print(f"✔ approved {r['req']}")
    if not hits: print("nothing to approve")
    return 0

def reject(args) -> int:
    """reject doc#Rn "what's wrong" [--by WHO]: the spec-writer must revise it."""
    report = load_report()
    tgt, note = args[0], args[1] if len(args) > 1 else ""
    hits = [r for k, r in report.items() if k == tgt]
    for r in hits:
        record(r, "rejected", note, _opt(args, "--by")); print(f"✖ rejected {r['req']}: {note}")
    if not hits: print("no such spec")
    return 0

def pending(args) -> int:
    """Approved specs that still need a proof — the lean-prover's work queue."""
    for k, r in sorted(load_report().items()):
        if args and k.split("#")[0] != args[0]: continue
        if approval_state(r) == "approved" and not r["proven"] and r.get("kind") != "predicate":
            print(f"{k}\t{r['spec']}")
    return 0

def main() -> int:
    report = load_report()
    errors, open_items, ok = [], [], []
    seen = set()
    for rf in design_files("*.reqs.md"):
        doc = rf.name.removesuffix(".reqs.md")
        meta, reqs = parse_reqs(rf)
        src = source_of(doc, meta)
        if not src.exists():
            errors.append(f"{rf.name}: source {src} missing"); continue
        src_text = norm(src.read_text())
        h = doc_hash(src)
        if meta.get("source-hash") and meta["source-hash"] != h:
            open_items.append(f"{doc}: design doc changed since extraction → re-run spec-writer")
        for rid, f in reqs.items():
            key = f"{doc}#{rid}"; seen.add(key)
            quote = f.get("source", "").strip().strip('"')
            if quote and norm(quote) not in src_text:
                errors.append(f"{key}: STALE source quote not found in {src.name}: \"{quote[:60]}…\"")
            st = f.get("status", "")
            if st == "formalized":
                r = report.get(key)
                if r is None:
                    errors.append(f"{key}: formalized but no @[req \"{key}\"] spec in Lean"); continue
                st_a = approval_state(r)
                if st_a == "unapproved": open_items.append(f"{key}: spec awaiting your approval → tools/pdd review")
                elif st_a == "changed": open_items.append(f"{key}: spec CHANGED since approval → tools/pdd review")
                elif st_a == "rejected": open_items.append(f"{key}: spec rejected → spec-writer must revise")
                elif r.get("kind") == "predicate": ok.append(f"{key}: approved definition {r['spec']}")
                elif not r["proven"]: open_items.append(f"{key}: approved, not proven yet")
                else: ok.append(f"{key}: approved & proven by {', '.join(r['proofs'])}")
            elif st == "ambiguous":
                open_items.append(f"{key}: ambiguous — see design/{doc}.ambiguities.md")
            elif st in ("informative", "rejected", "deferred", "deleted"):
                pass
            else:
                errors.append(f"{key}: unknown status '{st}'")
    for key in report:
        if key not in seen:
            errors.append(f"{key}: Lean @[req] refers to a requirement not in any reqs.md")
    for s in ok: print("✔", s)
    for s in open_items: print("⚠", s)
    for s in errors: print("✖", s)
    fz, idx = falsify_results(), reqs_index()
    untested = [k for k, r in report.items() if approval_state(r) == "approved" and r.get("kind") != "predicate"
                and fz.get(k, {}).get("status") == "UNTESTABLE" and idx.get(k, {}).get("kind") != "assumption"]
    if untested:
        print(f"ℹ {len(untested)} approved obligations were never tested by falsify (UNTESTABLE): "
              + ", ".join(untested[:8]) + (" …" if len(untested) > 8 else ""))
    legacy = [k for k, r in report.items() if is_legacy(r) and approval_state(r) == "approved"]
    if legacy:
        print(f"ℹ {len(legacy)} legacy approvals do not cover their dependencies → tools/pdd migrate")
    print(f"\n{len(ok)} proven · {len(open_items)} open · {len(errors)} errors")
    return 1 if errors else (2 if open_items else 0)

if __name__ == "__main__":
    cmd, rest = (sys.argv[1], sys.argv[2:]) if len(sys.argv) > 1 else ("check", [])
    if cmd == "hash": print(doc_hash(pathlib.Path(rest[0]))); sys.exit(0)
    sys.exit({"review": review, "approve": approve, "reject": reject, "pending": pending, "migrate": migrate}.get(cmd, lambda _: main())(rest))

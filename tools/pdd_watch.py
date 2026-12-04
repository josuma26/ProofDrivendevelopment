#!/usr/bin/env python3
"""T6.4 change propagation: design edit → clause diff → affected requirements → work order →
(spec-writer re-derives) → containment check → falsify → re-prove.

  pdd_watch.py impact <doc>            diff the doc against its last extracted version, print the
                                       impact and write design/<doc>.changes.md (the work order)
  pdd_watch.py check <doc>             after re-derivation: what actually changed vs. predicted
                                       (containment), falsify changed specs, list review/prove work
  pdd_watch.py done <doc>              close the work order (source-hash must be current)
  pdd_watch.py watch [doc…] [--agent CMD] [--interval S]
                                       poll design docs; on an edit run `impact`; with --agent,
                                       run CMD (env PDD_DOC, PDD_CHANGES) and then `check`

The baseline is the committed version of design/<doc>.md whose hash equals the `source-hash` in
design/<doc>.reqs.md (the version the requirements were extracted from), so no extra state is kept.
"""
import difflib, json, os, re, subprocess, sys, pathlib, time

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from pdd_paths import design_dir, design_files, source_of  # noqa: E402
from pdd_reqs import ROOT, norm, parse_reqs, doc_hash, dep_names, approval_state, load_approvals  # noqa: E402

GENERATED = (".reqs.md", ".ambiguities.md", ".changes.md")

# ── clauses ────────────────────────────────────────────────────────────────────────────────────

def split_sentences(t):
    return [s for s in re.split(r"(?<=[.!?:])\s+(?=[A-Z*`(\[])", t) if s.strip()]

def clauses(text):
    """(section, clause) pairs: sentences of paragraphs and list items; a diagram is one clause."""
    out, section, para = [], "", []
    lines = text.splitlines()

    def flush():
        if para:
            for s in split_sentences(norm(" ".join(para))):
                out.append((section, s))
            para.clear()

    i = 0
    while i < len(lines):
        l = lines[i]
        if l.startswith("```"):
            flush()
            j = i + 1
            while j < len(lines) and not lines[j].startswith("```"):
                j += 1
            out.append((section, "[diagram] " + norm(" ".join(lines[i + 1:j]))))
            i = j + 1
            continue
        if l.startswith("#"):
            flush(); section = l.lstrip("#").strip()
        elif not l.strip():
            flush()
        elif re.match(r"\s*([-*]|\d+\.) ", l):
            flush(); para.append(re.sub(r"^\s*([-*]|\d+\.) ", "", l))
        else:
            para.append(l)
        i += 1
    flush()
    return out

def ratio(a, b):
    return difflib.SequenceMatcher(None, a, b, autojunk=False).ratio()

def diff_clauses(old, new):
    """[(kind, old_clause|None, new_clause|None)] with kind in equal/modified/deleted/added."""
    a, b = [c for _, c in old], [c for _, c in new]
    out = []
    for op, i1, i2, j1, j2 in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes():
        if op == "equal":
            out += [("equal", a[i], b[j]) for i, j in zip(range(i1, i2), range(j1, j2))]
            continue
        olds, news = list(range(i1, i2)), list(range(j1, j2))
        used = set()
        for i in olds:
            best = max(((ratio(a[i], b[j]), j) for j in news if j not in used), default=(0, None))
            if best[0] >= 0.5:
                used.add(best[1]); out.append(("modified", a[i], b[best[1]]))
            else:
                out.append(("deleted", a[i], None))
        out += [("added", None, b[j]) for j in news if j not in used]
    return out

def overlaps(quote, clause):
    q, c = norm(quote), norm(clause)
    if not q or not c: return False
    return q in c or c in q or (len(c) > 30 and c[:-1] in q)

# ── baseline ───────────────────────────────────────────────────────────────────────────────────

def git(*args):
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True).stdout

SNAP = ROOT / ".lake" / "pdd-baseline"

def snapshot(doc):
    """Remember the doc text whenever it matches the extracted version (cheap, local)."""
    meta, _ = parse_reqs(design_dir(doc) / f"{doc}.reqs.md")
    src = source_of(doc, meta)
    if meta.get("source-hash") == doc_hash(src):
        SNAP.mkdir(parents=True, exist_ok=True)
        (SNAP / f"{doc}.md").write_text(src.read_text())

def baseline(doc):
    """(text, label) of the version the requirements were extracted from: the current file if it
    still matches source-hash, else the local snapshot, else the committed history."""
    meta, _ = parse_reqs(design_dir(doc) / f"{doc}.reqs.md")
    want, src = meta.get("source-hash"), source_of(doc, meta)
    path = src.relative_to(ROOT).as_posix()
    cur = src.read_text()
    if hashlib16(cur) == want:
        snapshot(doc)
        return cur, "current (no semantic edit)"
    snap = SNAP / f"{doc}.md"
    if snap.exists() and hashlib16(snap.read_text()) == want:
        return snap.read_text(), "snapshot"
    # follow renames: each commit is read at the path the doc had then
    hist, rev = [("HEAD", path)], None
    for line in git("log", "--follow", "--name-only", "--format=@%H", "--", path).splitlines():
        if line.startswith("@"): rev = line[1:]
        elif line.strip() and rev: hist.append((rev, line.strip()))
    for rev, p in hist:
        txt = git("show", f"{rev}:{p}")
        if txt and hashlib16(txt) == want:
            return txt, rev[:8]
    txt = git("show", f"HEAD:{path}")
    return txt, "HEAD (⚠ no version matches source-hash; impact is relative to HEAD)"

def hashlib16(txt):
    import hashlib
    return hashlib.sha256(norm(txt).encode()).hexdigest()[:16]

# ── impact ─────────────────────────────────────────────────────────────────────────────────────

def spec_report():
    """Spec-only coverage report (works even when proofs are broken)."""
    d = ROOT / ".lake" / "falsify"; d.mkdir(parents=True, exist_ok=True)
    (d / "SpecReport.lean").write_text('import Spec\n#pdd_report ".lake/falsify/spec-report.json"\n')
    b = subprocess.run(["lake", "build", "PDD", "Gen", "Spec"], cwd=ROOT, capture_output=True, text=True)
    if b.returncode != 0:
        errs = [l for l in b.stdout.splitlines() if l.startswith("error")]
        raise SystemExit("✖ spec build failed:\n" + "\n".join(errs[:20]))
    subprocess.run(["lake", "env", "lean", str(d / "SpecReport.lean")], cwd=ROOT, capture_output=True)
    return {r["req"]: r for r in json.loads((d / "spec-report.json").read_text())}

def changed_semantically(doc):
    meta, _ = parse_reqs(design_dir(doc) / f"{doc}.reqs.md")
    return meta.get("source-hash") != doc_hash(design_dir(doc) / f"{doc}.md")

def compute_impact(doc, report=None):
    src = design_dir(doc) / f"{doc}.md"
    meta, reqs = parse_reqs(design_dir(doc) / f"{doc}.reqs.md")
    old_text, base = baseline(doc)
    new_text = src.read_text()
    changes = [c for c in diff_clauses(clauses(old_text), clauses(new_text)) if c[0] != "equal"]
    new_norm = norm(new_text)
    direct = {}      # rid -> reason
    for rid, f in reqs.items():
        if f.get("status") in ("deleted",): continue
        q = f.get("source", "").strip().strip('"')
        hits = [c for c in changes if c[1] and overlaps(q, c[1])]
        if q and norm(q) not in new_norm:
            direct[rid] = "source quote gone"
        elif hits:
            direct[rid] = "quote present, but its sentence changed"
    for kind, o, n in changes:
        if kind != "added": continue
        for rid, f in reqs.items():
            q = f.get("source", "").strip().strip('"')
            if q and overlaps(q, n) and rid not in direct:
                direct[rid] = "a new sentence contains its quote"
    # Lean dependency closure, across all docs
    indirect = {}
    if report is None: report = spec_report() if direct else {}
    names = {reqs[r].get("lean", "").strip() for r in direct} - {"", "—"}
    names = {n.split()[0] for n in names}
    for key, r in report.items():
        d, rid = key.split("#")
        if d == doc and rid in direct: continue
        hit = sorted(set(dep_names(r)) & names)
        if hit: indirect[key] = hit
    covered = lambda c: any(overlaps(f.get("source", "").strip().strip('"'), c) for f in reqs.values())
    added = [n for k, o, n in changes if k == "added" and not covered(n)]
    return dict(doc=doc, base=base, changes=changes, direct=direct, indirect=indirect, added=added,
                reqs=reqs, doc_changed=meta.get("source-hash") != doc_hash(src))

def word_diff(o, n):
    """Changed words only: `[-old-]{+new+}`, with a little context."""
    a, b = o.split(), n.split()
    parts = []
    for op, i1, i2, j1, j2 in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes():
        if op == "equal":
            seg = a[i1:i2]
            parts.append(" ".join(seg) if len(seg) <= 6 else " ".join(seg[:3]) + " … " + " ".join(seg[-3:]))
        else:
            if i2 > i1: parts.append("[-" + " ".join(a[i1:i2]) + "-]")
            if j2 > j1: parts.append("{+" + " ".join(b[j1:j2]) + "+}")
    return " ".join(parts)

def render_impact(im):
    L = [f"── {im['doc']}: edit vs. extracted version {im['base']}"]
    if not im["changes"]:
        L.append("  no clause changed" + (" (whitespace/format only)" if im["doc_changed"] else ""))
        return "\n".join(L)
    for kind, o, n in im["changes"]:
        sym = {"modified": "~", "deleted": "-", "added": "+"}[kind]
        body = word_diff(o, n) if o and n else (o or n)
        L.append(f"  {sym} {kind}: {body[:160]}")
    if im["direct"]:
        L.append("  re-derive (spec-writer):")
        for rid, why in sorted(im["direct"].items(), key=lambda x: int(re.sub(r"\D", "", x[0]) or 0)):
            f = im["reqs"][rid]
            L.append(f"    {im['doc']}#{rid}  [{f.get('kind','?')}, {f.get('lean','—')}]  {why}")
    if im["indirect"]:
        L.append("  re-check (depend on a re-derived definition; approval resets if it changes):")
        for k, hit in sorted(im["indirect"].items()):
            L.append(f"    {k}  via {', '.join(hit)}")
    if im["added"]:
        L.append("  extract (new sentences no requirement covers):")
        for n in im["added"]: L.append(f"    + \"{n[:110]}\"")
    untouched = len([r for r in im["reqs"] if r not in im["direct"]])
    L.append(f"  untouched: {untouched} requirements of {im['doc']} keep their approval and proof")
    return "\n".join(L)

def write_work_order(im):
    p = design_dir(im['doc']) / f"{im['doc']}.changes.md"
    L = [f"<!-- GENERATED by tools/pdd impact. Work order for the spec-writer; closed by `tools/pdd propagate {im['doc']} --done`. -->",
         f"# Changes: {im['doc']} (since extracted version {im['base']})", "",
         "Process exactly these items (spec-writer, *Change propagation*); leave every other requirement,",
         "Lean statement and docstring byte-for-byte unchanged so their approvals survive.", ""]
    L.append("## Edited sentences")
    for kind, o, n in im["changes"]:
        L.append(f"- **{kind}**")
        if o: L.append(f"  - was: \"{o}\"")
        if n: L.append(f"  - now: \"{n}\"")
    L += ["", "## Re-derive"]
    for rid, why in im["direct"].items():
        f = im["reqs"][rid]
        L.append(f"- {rid} ({why}): lean `{f.get('lean','—')}`. If the meaning is unchanged, only update the "
                 "`source` quote; otherwise revise statement + Lean (approval resets) or mark it `deleted`.")
    if not im["direct"]: L.append("- (none)")
    L += ["", "## Re-check (Lean dependents)"]
    L += [f"- {k} via {', '.join(h)}" for k, h in im["indirect"].items()] or ["- (none)"]
    L += ["", "## Extract (new requirements, next free IDs)"]
    L += [f"- \"{n}\"" for n in im["added"]] or ["- (none)"]
    L += ["", "Finally: update `source-hash` (`tools/pdd hash design/<doc>.md`), then run `tools/pdd propagate "
          f"{im['doc']}` to check containment, falsify and list what needs review / proof.", "",
          "<!-- predicted: " + json.dumps({"direct": sorted(im["direct"]), "indirect": sorted(im["indirect"])}) + " -->"]
    p.write_text("\n".join(L) + "\n")
    return p

def impact(args):
    doc = args[0]
    im = compute_impact(doc)
    print(render_impact(im))
    if im["changes"]:
        print(f"  work order → {write_work_order(im).relative_to(ROOT)}")
    return 0

# ── check (after re-derivation) ────────────────────────────────────────────────────────────────

def predicted(doc):
    p = design_dir(doc) / f"{doc}.changes.md"
    if not p.exists(): return None
    m = re.search(r"<!-- predicted: (.*) -->", p.read_text())
    return json.loads(m.group(1)) if m else None

def failing_proofs():
    """Theorems whose proofs fail to build: {spec name of the proof's statement}."""
    b = subprocess.run(["lake", "build", "Proofs"], cwd=ROOT, capture_output=True, text=True)
    bad = set()
    for m in re.finditer(r"error: (?:\./)?(\S+?/Proofs/\S+?\.lean):(\d+):", b.stdout):
        lines = (ROOT / m.group(1)).read_text().splitlines()[: int(m.group(2))]
        for l in reversed(lines):
            t = re.match(r"theorem (\S+)", l)
            if t: bad.add(t.group(1).removeprefix("_root_.")); break
    return b.returncode == 0, bad

def check(args):
    doc = args[0]
    meta, reqs = parse_reqs(design_dir(doc) / f"{doc}.reqs.md")
    if meta.get("source-hash") != doc_hash(design_dir(doc) / f"{doc}.md"):
        print(f"✖ {doc}: not re-derived yet (source-hash is stale) → spec-writer on design/{doc}.changes.md")
        return 1
    snapshot(doc)
    pred = predicted(doc) or {"direct": [], "indirect": []}
    allowed = {f"{doc}#{r}" for r in pred["direct"]} | set(pred["indirect"])
    report = spec_report()
    ok_build, broken = failing_proofs()
    changed, unapproved = [], []
    for key, r in sorted(report.items()):
        st = approval_state(r)
        # containment is checked everywhere: an approved spec in ANY doc must not change
        if st == "changed": changed.append(key)
        # never-approved specs of other docs predate this edit: not part of the propagation
        elif st in ("unapproved", "rejected") and key.split("#")[0] == doc: unapproved.append(key)
    appr = load_approvals(doc)
    new_ids = {f"{doc}#{rid}" for rid in reqs if rid not in appr}
    rc = 0
    print(f"── propagate {doc}")
    escaped = [k for k in changed if k not in allowed]
    for k in changed:
        print(f"  {'✔' if k in allowed else '✖'} spec changed: {k}" + ("" if k in allowed else "   ← OUTSIDE the change set"))
    if escaped:
        print("  ✖ containment violated: these approved specs changed although the doc edit did not touch them")
        rc = 1
    for k in unapproved:
        print(f"  {'+' if k in new_ids else '⚠'} awaiting approval: {k}")
    # falsify every spec that needs review
    for k in changed + unapproved:
        if report[k].get("kind") == "predicate": continue
        out = subprocess.run([sys.executable, str(ROOT / "tools/pdd_falsify.py"), k, "--all"], cwd=ROOT,
                             capture_output=True, text=True).stdout
        line = next((l for l in out.splitlines() if k in l and l[:1] in "✔✖?⚠"), f"? no result for {k}")
        print("    falsify:", line.strip())
        if line.startswith("✖"): rc = 1
    broken_reqs = sorted(k for k, r in report.items() if r["spec"] + "_proof" in broken)
    for k in broken_reqs:
        print(f"  ✖ proof broken: {k} → lean-prover")
    if ok_build:
        print("  ✔ all proofs build")
    print(f"  next: review {len(changed) + len(unapproved)} spec(s) (tools/pdd review {doc}), then "
          f"lean-prover on tools/pdd pending {doc}; close with tools/pdd propagate {doc} --done")
    return rc

def done(args):
    doc = args[0]
    meta, _ = parse_reqs(design_dir(doc) / f"{doc}.reqs.md")
    if meta.get("source-hash") != doc_hash(design_dir(doc) / f"{doc}.md"):
        print(f"✖ {doc}: source-hash stale; re-derive first"); return 1
    p = design_dir(doc) / f"{doc}.changes.md"
    if p.exists(): p.unlink()
    print(f"✔ {doc}: work order closed"); return 0

# ── watch ──────────────────────────────────────────────────────────────────────────────────────

def watched(docs):
    if docs: return [design_dir(d) / f"{d}.md" for d in docs]
    return [p for p in design_files("*.md") if not p.name.endswith(GENERATED)
            and (p.parent / (p.stem + ".reqs.md")).exists()]

def watch(args):
    agent, interval, docs, it = None, 2.0, [], iter(args)
    for a in it:
        if a == "--agent": agent = next(it)
        elif a == "--interval": interval = float(next(it))
        else: docs.append(a)
    files = watched(docs)
    for p in files: snapshot(p.stem)
    seen = {p: p.stat().st_mtime for p in files}
    print(f"watching {', '.join(p.name for p in files)} (Ctrl-C to stop)")
    while True:
        time.sleep(interval)
        for p in files:
            m = p.stat().st_mtime
            if m == seen[p]: continue
            time.sleep(1.0)                       # debounce editors that write twice
            seen[p] = p.stat().st_mtime
            doc = p.stem
            im = compute_impact(doc, report={} if not changed_semantically(doc) else None)
            print(render_impact(im), flush=True)
            if not im["changes"]: continue
            wo = write_work_order(im)
            print(f"  work order → {wo.relative_to(ROOT)}", flush=True)
            if agent:
                print(f"  ▶ agent: {agent}", flush=True)
                subprocess.run(agent, shell=True, cwd=ROOT,
                               env={**os.environ, "PDD_DOC": doc, "PDD_CHANGES": str(wo)})
                check([doc])
            for q in files: seen[q] = q.stat().st_mtime   # ignore the agent's own edits

if __name__ == "__main__":
    cmd, rest = sys.argv[1], sys.argv[2:]
    sys.exit({"impact": impact, "check": check, "done": done, "watch": watch}[cmd](rest))

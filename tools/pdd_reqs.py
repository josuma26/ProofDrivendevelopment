#!/usr/bin/env python3
"""Validate design/*.reqs.md against their source docs and the Lean coverage report.

Checks:
  * every requirement's `source` quote still occurs in the design doc   (else: STALE → re-extract)
  * design doc changed since last extraction (hash mismatch)            (else: OUTDATED)
  * every `formalized` requirement has a @[req] spec in Lean, and it is proven
  * every @[req] in Lean refers to an existing requirement
  * `ambiguous` requirements are listed as open questions
Exit code: 0 all good · 1 errors · 2 only open items (ambiguous / unproven)
"""
import hashlib, json, re, sys, pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
DESIGN = ROOT / "design"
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

def main() -> int:
    report = {}
    if REPORT.exists():
        report = {r["req"]: r for r in json.loads(REPORT.read_text())}
    errors, open_items, ok = [], [], []
    seen = set()
    for rf in sorted(DESIGN.glob("*.reqs.md")):
        doc = rf.name.removesuffix(".reqs.md")
        meta, reqs = parse_reqs(rf)
        src = ROOT / meta.get("source", f"design/{doc}.md")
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
                if r is None: errors.append(f"{key}: formalized but no @[req \"{key}\"] spec in Lean")
                elif not r["proven"]: open_items.append(f"{key}: spec {r['spec']} not proven yet")
                else: ok.append(f"{key}: proven by {', '.join(r['proofs'])}")
            elif st == "ambiguous":
                open_items.append(f"{key}: ambiguous — see design/{doc}.ambiguities.md")
            elif st in ("informative", "rejected", "deferred"):
                pass
            else:
                errors.append(f"{key}: unknown status '{st}'")
    for key in report:
        if key not in seen:
            errors.append(f"{key}: Lean @[req] refers to a requirement not in any reqs.md")
    for s in ok: print("✔", s)
    for s in open_items: print("⚠", s)
    for s in errors: print("✖", s)
    print(f"\n{len(ok)} proven · {len(open_items)} open · {len(errors)} errors")
    return 1 if errors else (2 if open_items else 0)

if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "hash":
        print(doc_hash(pathlib.Path(sys.argv[2]))); sys.exit(0)
    sys.exit(main())

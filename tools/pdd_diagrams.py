#!/usr/bin/env python3
"""Diagrams as spec (TD.1–TD.3): extract Mermaid diagrams from design docs and check them.

  pdd_diagrams.py [doc]            extract → design/<doc>.diagrams.json, run checks
  pdd_diagrams.py <doc> --code     also check architecture conformance against the crate's call
                                   graph (rust/<doc>/<doc>.llbc from Charon; run `tools/pdd extract`)

Checks (see .agents/skills/spec-writer/references/diagrams.md):
  UNDEFINED    a component/state in a diagram that the prose never defines or mentions
  UNDIAGRAMMED a component the prose defines ("- **Name**: …") that no diagram shows
  UNLABELED    an edge between two components that does not say what it carries
  CONFLICT     the same component has different neighbours in two flowcharts, or a prose rule
               "Only X may <verb> the Y" contradicts the diagram's edges into Y
  CLOSED?      a flowchart without a stated closed-world reading (do non-edges mean "must not
               interact"?) — a question for the author, asked once per diagram
  ARCH         (--code) a call between two components' modules that the flowchart has no edge for
Exit status 1 if any CONFLICT or ARCH violation.
"""
import json, pathlib, re, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
from pdd_paths import design_dir, design_files, package_dir  # noqa: E402

NODE_RE = re.compile(r'([A-Za-z_][\w]*)\s*(\[\(|\(\(|\[\[|\[|\(|\{|>)\s*"?([^\]\)\}"]*)"?\s*(\)\]|\)\)|\]\]|\]|\)|\})')
EDGE_RE = re.compile(r'^\s*(.+?)\s*(-->|---|-.->|==>|--x|--o)\s*(?:\|([^|]*)\|)?\s*(.+?)\s*$')
EDGE_TEXT_RE = re.compile(r'^\s*(.+?)\s*--\s*([^->][^>]*?)\s*-->\s*(.+?)\s*$')
STATE_EDGE_RE = re.compile(r'^\s*(\[\*\]|[\w]+)\s*-->\s*(\[\*\]|[\w]+)\s*(?::\s*(.*))?$')
SEQ_RE = re.compile(r'^\s*([\w]+)\s*(-?->>|-->>|->|-->|-x|--x|-\)|--\))\s*([\w]+)\s*:\s*(.*)$')

def norm(s: str) -> str:
    return re.sub(r"[^a-z0-9]+", " ", s.lower()).strip()

def blocks(text: str):
    """(start line, kind, lines) for each ```mermaid block."""
    out, lines = [], text.splitlines()
    i = 0
    while i < len(lines):
        if lines[i].strip().startswith("```mermaid"):
            j = i + 1
            body = []
            while j < len(lines) and not lines[j].strip().startswith("```"):
                body.append((j + 1, lines[j])); j += 1
            first = next((l for _, l in body if l.strip()), "")
            kind = first.strip().split()[0] if first.strip() else "unknown"
            out.append((i + 1, kind, body[1:] if body else []))
            i = j
        i += 1
    return out

def parse_node(tok, nodes, shapes=None):
    m = NODE_RE.match(tok.strip())
    if m:
        nid, label = m.group(1), m.group(3).strip()
        if nodes.get(nid, nid) == nid:      # a later occurrence may carry the real label
            nodes[nid] = label or nid
        if shapes is not None: shapes[nid] = m.group(2)
        return nid
    nid = tok.strip().split()[0] if tok.strip() else tok
    nodes.setdefault(nid, nid)
    return nid

def parse(kind, body):
    nodes, edges, members, shapes = {}, [], [], {}
    if kind in ("flowchart", "graph"):
        for ln, raw in body:
            line = raw.split("%%")[0]
            if not line.strip() or line.strip().startswith(("subgraph", "end", "style", "classDef", "class ", "linkStyle", "click")):
                continue
            m = EDGE_TEXT_RE.match(line)
            if m and "-->" in line and "|" not in line:
                a, lab, b = m.groups()
                edges.append({"src": parse_node(a, nodes, shapes), "dst": parse_node(b, nodes, shapes), "label": lab.strip(), "line": ln}); continue
            m = EDGE_RE.match(line)
            if m:
                a, _, lab, b = m.groups()
                edges.append({"src": parse_node(a, nodes, shapes), "dst": parse_node(b, nodes, shapes), "label": (lab or "").strip(), "line": ln}); continue
            parse_node(line, nodes, shapes)
    elif kind.startswith("stateDiagram"):
        for ln, raw in body:
            m = STATE_EDGE_RE.match(raw)
            if m:
                a, b, lab = m.groups()
                for s in (a, b):
                    if s != "[*]": nodes.setdefault(s, s)
                edges.append({"src": a, "dst": b, "label": (lab or "").strip(), "line": ln})
    elif kind == "sequenceDiagram":
        for ln, raw in body:
            m = re.match(r'^\s*(participant|actor)\s+(\w+)(?:\s+as\s+(.*))?$', raw)
            if m: nodes.setdefault(m.group(2), (m.group(3) or m.group(2)).strip()); continue
            m = SEQ_RE.match(raw)
            if m:
                a, _, b, lab = m.groups()
                nodes.setdefault(a, a); nodes.setdefault(b, b)
                edges.append({"src": a, "dst": b, "label": lab.strip(), "line": ln})
    elif kind == "classDiagram":
        inside = False
        for ln, raw in body:
            m = re.match(r'^\s*class\s+(\w+)', raw)
            if m:
                nodes.setdefault(m.group(1), m.group(1)); inside = "{" in raw; continue
            if inside:
                if "}" in raw: inside = False
                elif raw.strip(): members.append(re.split(r"[:(\s]", raw.strip())[0])
                continue
            m = re.match(r'^\s*(\w+)\s*:\s*([\w$]+)', raw)
            if m:
                nodes.setdefault(m.group(1), m.group(1)); members.append(m.group(2))
    return nodes, edges, members, shapes

def prose_of(text):
    return re.sub(r"```mermaid.*?```", " ", text, flags=re.S)

def defined_components(prose):
    """Components defined in prose as list items `- **Name**: …`."""
    return [m.group(1).strip() for m in re.finditer(r"^\s*[-*]\s+\*\*([^*]+)\*\*\s*:", prose, re.M)]

def mentioned(label, prose_n):
    l = norm(label)
    if not l: return True
    if l in prose_n: return True
    # tolerate plural / simple variations: every word (≥4 chars) appears
    words = [w for w in l.split() if len(w) >= 4]
    return bool(words) and all(w in prose_n for w in words)

def check(doc, with_code=False):
    path = design_dir(doc) / f"{doc}.md"
    text = path.read_text()
    prose = prose_of(text)
    prose_n = " " + norm(prose) + " "
    diagrams, findings = [], []
    for start, kind, body in blocks(text):
        nodes, edges, members, shapes = parse(kind, body)
        # a flowchart with decision nodes describes an algorithm, not components
        if kind in ("flowchart", "graph") and any(
                re.search(r"\?|[<>=]", nodes[n]) for n, sh in shapes.items() if sh == "{") :
            kind = "flowchart-algorithm"
        diagrams.append({"line": start, "kind": kind, "nodes": nodes, "edges": edges, "members": members})
    if diagrams:
        (design_dir(doc) / f"{doc}.diagrams.json").write_text(json.dumps(diagrams, indent=2, ensure_ascii=False) + "\n")

    defs = defined_components(prose)
    all_labels = {norm(lbl) for d in diagrams for lbl in d["nodes"].values()} | \
                 {norm(m) for d in diagrams for m in d.get("members", [])}
    for d in diagrams:
        if d["kind"] == "flowchart-algorithm":
            findings.append(("ROLE?", f"line {d['line']}: algorithm flowchart: normative (the code must follow these "
                             "steps) or illustrative? Labels such as comparison directions are extracted as requirements either way"))
            continue
        for nid, label in d["nodes"].items():
            if label == "[*]": continue
            if not mentioned(label, prose_n):
                what = "state" if d["kind"].startswith("state") else "component"
                findings.append(("UNDEFINED", f"line {d['line']}: {what} '{label}' is never defined or mentioned in the prose"))
        if d["kind"] in ("flowchart", "graph", "sequenceDiagram"):
            for e in d["edges"]:
                if not e["label"]:
                    a, b = d["nodes"].get(e["src"], e["src"]), d["nodes"].get(e["dst"], e["dst"])
                    findings.append(("UNLABELED", f"line {e['line']}: edge {a} → {b} does not say what it carries (call? message? data? signal?)"))
    for name in defs:
        n = norm(re.sub(r"\(.*\)", "", name))
        if n not in all_labels and not any(n in l or l in n for l in all_labels if l):
            findings.append(("UNDIAGRAMMED", f"component '{name}' is defined in the prose but appears in no diagram"))

    # diagram ↔ diagram: neighbours of the same component in different flowcharts
    flows = [d for d in diagrams if d["kind"] in ("flowchart", "graph")]
    nb = {}
    for i, d in enumerate(flows):
        for e in d["edges"]:
            for x, y in ((e["src"], e["dst"]), (e["dst"], e["src"])):
                nb.setdefault(norm(d["nodes"][x]), {}).setdefault(i, set()).add(norm(d["nodes"][y]))
    for comp, per in nb.items():
        if len(per) > 1 and len({frozenset(v) for v in per.values()}) > 1:
            findings.append(("CONFLICT", f"component '{comp}' has different neighbours in different flowcharts: {per}"))

    # prose rule "Only X may <verb> the Y" vs edges into Y
    for m in re.finditer(r"Only (?:the )?([\w ]+?) (?:may|can) [\w]+ (?:the )?([\w ]+?)[.,]", prose):
        who, target = norm(m.group(1)), norm(m.group(2))
        for d in flows:
            ids = {nid for nid, l in d["nodes"].items() if norm(l) == target}
            for e in d["edges"]:
                if e["dst"] in ids and norm(d["nodes"][e["src"]]) != who:
                    findings.append(("CONFLICT", f"prose: \"{m.group(0).strip()}\" but line {e['line']} has an edge "
                                     f"{d['nodes'][e['src']]} → {d['nodes'][e['dst']]}"))
    # closed world
    for d in flows:
        if not re.search(r"closed[- ]world|no other (?:interactions|connections|calls)|only (?:these|the shown) (?:connections|interactions)", prose, re.I):
            n = len(d["nodes"])
            findings.append(("CLOSED?", f"line {d['line']}: do the {n * (n - 1) - len(d['edges'])} non-edges of this flowchart mean "
                             "\"must not interact\" (closed world)? State it in the doc"))

    if with_code:
        findings += arch_check(doc, flows)
    return diagrams, findings

def call_graph(crate):
    """{caller path: set of callee paths} for the crate's own functions, from Charon's LLBC."""
    llbc = package_dir("rust", crate) / f"{crate}.llbc"
    d = json.loads(llbc.read_text())["translated"]
    fns = {f["def_id"]: f for f in d["fun_decls"] if f}
    def path(f):
        return "::".join(p["Ident"][0] if "Ident" in p else "{impl}" for p in f["item_meta"]["name"])
    g = {}
    for fid, f in fns.items():
        callees = set()
        for m in re.finditer(r'"Fun": (\d+)', json.dumps(f.get("body"))):
            c = fns.get(int(m.group(1)))
            if c: callees.add(path(c))
        g[path(f)] = callees
    return g

def crate_aliases(doc):
    """Components defined as another doc's system (`- **Name**: … design/x.md …`) map to crate x."""
    prose = prose_of((design_dir(doc) / f"{doc}.md").read_text())
    out = {}
    for m in re.finditer(r"^\s*[-*]\s+\*\*([^*]+)\*\*\s*:(.*)$", prose, re.M):
        ref = re.search(r"design/([\w]+)\.md", m.group(2))
        if ref: out[norm(m.group(1))] = ref.group(1)
    return out

def arch_check(doc, flows):
    """Closed-world conformance: a call from component A's module to component B's module needs
    an edge A → B. Components map to modules by name (`Safety supervisor` ↔ `supervisor` or
    `safety_supervisor`)."""
    out = []
    try:
        g = call_graph(doc)
    except FileNotFoundError:
        return [("ARCH", f"no rust/{doc}/{doc}.llbc — run tools/pdd extract {doc}")]
    mods = {seg for p in g for seg in p.split("::")[1:-1]}
    crates = {p.split("::")[0] for p in g}
    aliases = crate_aliases(doc)
    for d in flows:
        comp_of_mod = {}
        for nid, label in d["nodes"].items():
            cands = {norm(label).replace(" ", "_")} | set(norm(label).split())
            for mname in mods:
                if mname in cands: comp_of_mod[mname] = nid
            if norm(label) in aliases and aliases[norm(label)] in crates:
                comp_of_mod["crate:" + aliases[norm(label)]] = nid
        allowed = {(e["src"], e["dst"]) for e in d["edges"]}
        def comp(p):
            parts = p.split("::")
            if parts[0] != doc:                     # a dependency crate's function
                return comp_of_mod.get("crate:" + parts[0])
            return next((comp_of_mod[s] for s in parts[1:-1] if s in comp_of_mod), None)
        for caller, callees in g.items():
            a = comp(caller)
            for callee in callees:
                b = comp(callee)
                if a and b and a != b and (a, b) not in allowed:
                    out.append(("ARCH", f"{caller} calls {callee}: no edge {d['nodes'][a]} → {d['nodes'][b]} "
                                f"in the flowchart at line {d['line']} (closed world)"))
        unmapped = [d["nodes"][n] for n in d["nodes"] if n not in comp_of_mod.values()]
        if unmapped:
            out.append(("ARCH?", f"flowchart line {d['line']}: components without a Rust module: {', '.join(unmapped)} "
                        "(external actors, or name the module after the component)"))
    return out

def main(args):
    docs = [a for a in args if not a.startswith("--")] or sorted(p.stem for p in design_files("*.md")
                                                               if "." not in p.stem)
    bad = 0
    for doc in docs:
        diagrams, findings = check(doc, "--code" in args)
        if not diagrams: continue
        print(f"── {doc}: {len(diagrams)} diagram(s) → design/{doc}.diagrams.json")
        for kind, msg in findings:
            icon = {"CONFLICT": "✖", "ARCH": "✖"}.get(kind, "⚠" if kind in ("UNDEFINED", "UNDIAGRAMMED", "UNLABELED") else "?")
            print(f"  {icon} {kind:12} {msg}")
            bad += kind in ("CONFLICT", "ARCH")
        if not findings: print("  ✔ no findings")
    return 1 if bad else 0

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

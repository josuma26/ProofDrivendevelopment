#!/usr/bin/env python3
"""Tier C (conformance) for JVM modules: the executable Lean model generates test vectors, the
module's JUnit test replays them.

  pdd_conform.py <module> [--mutant]

Reads kotlin/<module>/pdd-conform.json:
  lean_import  module providing the model and its random generators (e.g. Gen.TS.LedgerTesting)
  open         namespace of the model functions
  json_types   types needing a ToJson instance (derived here)
  functions    [{name, args: [Lean types]}]: each gets `cases` random vectors
               {"fn", "args": [...], "expected": model(args)}
Writes kotlin/<module>/target/vectors.jsonl and runs `mvn -q test`.
"""
import json, pathlib, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
from pdd_paths import package_dir  # noqa: E402

def main(args):
    mod = args[0]
    d = package_dir("kotlin", mod)
    cfg = json.loads((d / "pdd-conform.json").read_text())
    out = d / "target" / "vectors.jsonl"
    out.parent.mkdir(parents=True, exist_ok=True)
    n = cfg.get("cases", 200)
    L = [f"import {cfg['lean_import']}", "import PDD.Falsify",
         f"open Lean Plausible PDD.Falsify.Data {cfg['open']}"]
    L += [f"deriving instance ToJson for {t}" for t in cfg.get("json_types", [])]
    L += ["", "def pddVectors : IO Unit := do",
          f"  let h ← IO.FS.Handle.mk \"{out}\" .write"]
    for f in cfg["functions"]:
        L.append(f"  for i in [0:{n}] do")
        names = [f"a{k}" for k in range(len(f["args"]))]
        for v, ty in zip(names, f["args"]):
            L.append(f"    let {v} ← Gen.run (Arbitrary.arbitrary : Gen ({ty})) (2 + i % 6)")
        call = f"{f['name']} {' '.join(names)}"
        L.append(f"    h.putStrLn (Json.compress (Json.mkObj [(\"fn\", \"{f['name']}\"), "
                 f"(\"args\", Json.arr #[{', '.join(f'toJson {v}' for v in names)}]), (\"expected\", toJson ({call}))]))")
    L += ["  h.flush", "", "#eval pddVectors"]
    gen = ROOT / ".lake" / f"conform_{mod}.lean"
    gen.write_text("\n".join(L) + "\n")
    r = subprocess.run(["lake", "env", "lean", str(gen)], cwd=ROOT, capture_output=True, text=True)
    errs = [l for l in (r.stdout + r.stderr).splitlines() if "error" in l]
    if errs:
        print("✖ vector generation failed:\n" + "\n".join(errs[:10])); return 1
    count = sum(1 for _ in out.open())
    print(f"▶ {mod}: {count} vectors from the Lean model → {out.relative_to(ROOT)}")
    t = subprocess.run(["mvn", "-q", "test", f"-Dpdd.vectors={out}"], cwd=d, capture_output=True, text=True)
    summary = [l for l in t.stdout.splitlines() if l.startswith("conformance:")]
    if t.returncode == 0:
        print(f"  ✔ kotlin/{mod} conforms ({summary[0] if summary else 'ok'})"); return 0
    detail = [l for l in t.stdout.splitlines() if "Kotlin" in l and "Lean model" in l][:3]
    print(f"  ✖ kotlin/{mod} does NOT conform ({summary[0] if summary else 'build/test error'})")
    for l in detail or t.stdout.splitlines()[-15:]: print("    " + l.strip()[:220])
    return 1

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

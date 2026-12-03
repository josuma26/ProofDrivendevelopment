#!/usr/bin/env node
// Provability report for a TypeScript project: how much of its logic can be extracted to Lean and
// proven as the code that runs (pdd-ts), what blocks the rest, and how much refactoring it takes.
//
//   node provability.mjs <projectDir> [--src <dir,dir>] [--md out.md] [--json out.json] [--assume-planned]
//                        [--assume kind,kind]   (what-if: treat these blockers as removed by a recipe)
//
// For every function (declarations, const arrows, methods) it finds BLOCKERS (constructs outside
// the pdd-ts subset: `number`, SQL, I/O, time, regex, mutation, …), each mapped by features.json to
// a framework feature (supported / planned / none) and a refactoring recipe. Then it classifies:
//   provable     no blockers, and every function it calls is provable (transitively)
//   framework    blocked only by planned framework features (provable once they land)
//   refactor     blocked by things a mechanical recipe removes (Cents, inject time, errors as values…)
//   mixed        logic tangled with I/O/UI/libraries: candidate for "extract the decision" (R3)
//   shell        glue/UI with little logic: stays trusted (keep it thin)
// `--assume-planned` treats planned features as supported (the "after the framework work" view).
import ts from "typescript";
import fs from "node:fs";
import path from "node:path";
import { parseRegex } from "./regex.mjs";

const args = process.argv.slice(2);
const opt = (k) => (args.includes(k) ? args[args.indexOf(k) + 1] : undefined);
const root = path.resolve(args[0] ?? ".");
const srcDirs = (opt("--src") ?? "src").split(",").map((d) => path.join(root, d));
const assumePlanned = args.includes("--assume-planned");
const registry = JSON.parse(fs.readFileSync(new URL("./features.json", import.meta.url), "utf8"));
// "available" means the framework has a replacement but the code must switch to it (a recipe)
// --assume a,b: treat these blocker kinds as removed (what-if: "after recipe R1", …)
const assumed = new Set((opt("--assume") ?? "").split(",").filter(Boolean));
const supported = (k) => {
  const s = registry.blockers[k]?.status;
  return assumed.has(k) || s === "supported" || (assumePlanned && s === "planned");
};
const SHELL = new Set(registry.shell);

// ── program (the project's own tsconfig: path aliases, jsx) ───────────────────────────────────
const cfgPath = ts.findConfigFile(root, ts.sys.fileExists, "tsconfig.json");
const cfg = cfgPath
  ? ts.parseJsonConfigFileContent(ts.readConfigFile(cfgPath, ts.sys.readFile).config, ts.sys, path.dirname(cfgPath))
  : { options: { allowJs: false, jsx: ts.JsxEmit.Preserve }, fileNames: [] };
const inSrc = (f) => srcDirs.some((d) => path.resolve(f).startsWith(d + path.sep)) && !/\.(test|spec)\.tsx?$/.test(f) && !f.endsWith(".d.ts");
const walk = (d) => fs.existsSync(d) ? fs.readdirSync(d, { withFileTypes: true }).flatMap((e) =>
  e.isDirectory() ? (e.name === "node_modules" ? [] : walk(path.join(d, e.name))) : /\.tsx?$/.test(e.name) ? [path.join(d, e.name)] : []) : [];
const files = (cfg.fileNames.length ? cfg.fileNames : srcDirs.flatMap(walk)).filter(inSrc);
const program = ts.createProgram(files, { strict: true, ...cfg.options, noEmit: true });
const checker = program.getTypeChecker();
const rel = (f) => path.relative(root, f);

// ── functions ─────────────────────────────────────────────────────────────────────────────────
const fns = [];          // { id, name, file, node, loc, blockers: Map kind -> [where], calls: Set id, logic }
const byDecl = new Map(); // declaration node -> fn
function addFn(node, name) {
  const sf = node.getSourceFile();
  const text = node.getText(sf);
  const loc = text.split("\n").filter((l) => l.trim() && !/^\s*(\/\/|\*|\/\*)/.test(l)).length;
  const f = { id: `${rel(sf.fileName)}#${name}`, name, file: rel(sf.fileName), node, loc, blockers: new Map(), calls: new Set(), logic: 0 };
  fns.push(f); byDecl.set(node, f);
}
for (const sf of program.getSourceFiles().filter((s) => inSrc(s.fileName))) {
  const visit = (n, owner) => {
    if (ts.isFunctionDeclaration(n) && n.name && n.body) { addFn(n, n.name.text); }
    else if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer && (ts.isArrowFunction(n.initializer) || ts.isFunctionExpression(n.initializer)) && !owner) { addFn(n.initializer, n.name.text); byDecl.set(n, byDecl.get(n.initializer)); }
    else if ((ts.isMethodDeclaration(n) || ts.isGetAccessor(n)) && n.body && n.name) { addFn(n, n.name.getText()); }
    const isFn = ts.isFunctionLike(n) && byDecl.has(n);
    ts.forEachChild(n, (c) => visit(c, owner || isFn));
  };
  visit(sf, false);
}

// lines of a function exclude named functions nested in it (they are counted on their own)
for (const f of fns) {
  const sub = (n) => { ts.forEachChild(n, (c) => { const g = byDecl.get(c); if (g && g !== f && g.node === c) f.loc -= g.loc; else sub(c); }); };
  sub(f.node);
}

// ── blockers ──────────────────────────────────────────────────────────────────────────────────
const SQL_RE = /^\s*(SELECT|INSERT|UPDATE|DELETE|WITH|CREATE|DROP|ALTER|PRAGMA)\b/i;
const IO_MODULES = new Set(["fs", "node:fs", "fs/promises", "node:fs/promises", "child_process", "node:child_process", "node:crypto", "crypto", "net", "http", "https", "node:http", "node:https", "path", "node:path", "os", "node:os"]);
const MUTATING = new Set(["push", "pop", "shift", "unshift", "splice", "sort", "reverse", "fill", "copyWithin", "set", "delete", "add", "clear"]);
const STRING_METHODS = new Set(["toLowerCase", "toUpperCase", "trim", "trimStart", "trimEnd", "split", "slice", "substring", "substr", "padStart", "padEnd", "startsWith", "endsWith", "localeCompare", "normalize", "charAt", "charCodeAt", "indexOf", "lastIndexOf", "repeat", "concat", "at"]);
// what PDD.Str implements (anything else on a string is "strings-other")
const STRING_SUPPORTED = new Set(["toLowerCase", "toUpperCase", "trim", "split", "slice", "padStart", "startsWith", "endsWith", "includes", "toString"]);
const FLOAT_MATH = new Set(["round", "floor", "ceil", "sqrt", "pow", "log", "exp", "trunc", "sign", "max", "min", "abs", "hypot"]);
const DATE_METHODS = /^(get|set)(UTC)?(FullYear|Month|Date|Day|Hours|Minutes|Seconds|Milliseconds|Time|TimezoneOffset)$|^to(ISO|LocaleDate|LocaleTime|Locale|UTC|Date|Time)String$|^valueOf$/;

const typeStr = (n) => { try { return checker.typeToString(checker.getTypeAtLocation(n)); } catch { return ""; } };
const isNumberType = (t) => !!t && ((t.flags & ts.TypeFlags.NumberLike) !== 0 || (t.isUnion?.() && t.types.some((u) => u.flags & ts.TypeFlags.NumberLike)));
const isStringType = (t) => !!t && ((t.flags & ts.TypeFlags.StringLike) !== 0 || (t.isUnion?.() && t.types.every((u) => u.flags & ts.TypeFlags.StringLike)));
const declFile = (n) => {
  let s = checker.getSymbolAtLocation(n);
  if (s && s.flags & ts.SymbolFlags.Alias) s = checker.getAliasedSymbol(s);
  const d = s?.declarations?.[0];
  return d ? { file: d.getSourceFile().fileName, decl: d, sym: s } : undefined;
};
const pkgOf = (file) => { const m = file.match(/node_modules\/((?:@[^/]+\/)?[^/]+)/); return m ? m[1] : undefined; };
const importModuleOf = (decl) => {
  // the module an imported binding comes from
  let n = decl; while (n && !ts.isImportDeclaration(n)) n = n.parent;
  return n ? n.moduleSpecifier.text : undefined;
};

/** Map/Set with primitive keys (what pdd-ts models). */
function primitiveKeys(t) {
  const k = (t.aliasTypeArguments ?? checker.getTypeArguments(t) ?? [])[0];
  if (!k) return false;
  const prim = (u) => !!(u.flags & (ts.TypeFlags.StringLike | ts.TypeFlags.BigIntLike | ts.TypeFlags.BooleanLike));
  return k.isUnion() ? k.types.every(prim) : prim(k);
}

for (const f of fns) {
  const add = (k, at) => { if (!f.blockers.has(k)) f.blockers.set(k, []); const a = f.blockers.get(k); if (a.length < 3) a.push(at.getText().split("\n")[0].slice(0, 60)); };
  const n0 = f.node;
  if (n0.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)) add("async-io", n0);
  const sig = checker.getSignatureFromDeclaration(n0);
  if (sig && isNumberType(checker.getReturnTypeOfSignature(sig))) add("number", n0.type ?? n0);
  for (const p of n0.parameters ?? []) {
    if (isNumberType(checker.getTypeAtLocation(p))) add("number", p);
    if (p.dotDotDotToken || p.initializer || ts.isArrayBindingPattern(p.name)) add("destructuring-other", p);
    else if (!ts.isIdentifier(p.name)) add("destructuring", p);
    if (p.type && /\b(any|unknown)\b/.test(p.type.getText())) add("untyped", p);
  }
  const visit = (n) => {
    if (n !== n0 && ts.isFunctionLike(n) && byDecl.has(n) && byDecl.get(n) !== f) return; // nested named fn: its own entry
    switch (n.kind) {
      case ts.SyntaxKind.AwaitExpression: add("async-io", n); break;
      case ts.SyntaxKind.ThrowStatement: case ts.SyntaxKind.TryStatement: add("exceptions", n); break;
      case ts.SyntaxKind.WhileStatement: case ts.SyntaxKind.DoStatement: case ts.SyntaxKind.ForStatement: case ts.SyntaxKind.ForInStatement:
        add("loops-other", n); break;
      case ts.SyntaxKind.LabeledStatement: add("loops-other", n); break;
      case ts.SyntaxKind.BreakStatement: case ts.SyntaxKind.ContinueStatement: add(n.label ? "loops-other" : "loops", n); break;
      case ts.SyntaxKind.RegularExpressionLiteral: {
        let inSubset = true;
        try { parseRegex(n.text); } catch { inSubset = false; }
        add(inSubset ? "regex" : "regex-other", n);
        break;
      }
      case ts.SyntaxKind.NullKeyword: add("nullable", n); break;
      case ts.SyntaxKind.NonNullExpression: add("nullable-other", n); break;
      case ts.SyntaxKind.ThisKeyword: case ts.SyntaxKind.ClassDeclaration: case ts.SyntaxKind.ClassExpression: add("oop", n); break;
      case ts.SyntaxKind.JsxElement: case ts.SyntaxKind.JsxSelfClosingElement: case ts.SyntaxKind.JsxFragment: add("ui", n); break;
      case ts.SyntaxKind.AnyKeyword: case ts.SyntaxKind.UnknownKeyword: add("untyped", n); break;
      case ts.SyntaxKind.ObjectBindingPattern:
        add(n.elements.some((el) => el.dotDotDotToken || el.initializer || !ts.isIdentifier(el.name)) ? "destructuring-other" : "destructuring", n); break;
      case ts.SyntaxKind.ArrayBindingPattern: add("destructuring-other", n); break;
      case ts.SyntaxKind.TemplateExpression: if (!SQL_RE.test(n.getText().slice(1))) add("strings", n); break;
      case ts.SyntaxKind.IfStatement: case ts.SyntaxKind.ConditionalExpression: f.logic++; break;
    }
    if (ts.isAsExpression(n) && n.type.getText() !== "const") add("untyped", n);
    if (ts.isPropertyAccessExpression(n) && n.questionDotToken)
      add(ts.isPropertyAccessExpression(n.parent) && n.parent.expression === n ? "nullable-other" : "nullable", n);
    if ((ts.isElementAccessExpression(n) || ts.isCallExpression(n)) && n.questionDotToken) add("nullable-other", n);
    if (ts.isBinaryExpression(n)) {
      const k = n.operatorToken.kind;
      if ([ts.SyntaxKind.PlusToken, ts.SyntaxKind.MinusToken, ts.SyntaxKind.AsteriskToken, ts.SyntaxKind.SlashToken, ts.SyntaxKind.PercentToken,
           ts.SyntaxKind.LessThanToken, ts.SyntaxKind.GreaterThanToken, ts.SyntaxKind.LessThanEqualsToken, ts.SyntaxKind.GreaterThanEqualsToken,
           ts.SyntaxKind.EqualsEqualsEqualsToken, ts.SyntaxKind.AmpersandAmpersandToken, ts.SyntaxKind.BarBarToken].includes(k)) f.logic++;
      if ((k === ts.SyntaxKind.SlashToken || k === ts.SyntaxKind.AsteriskAsteriskToken) && isNumberType(checker.getTypeAtLocation(n.left))) add("float-math", n);
      if ([ts.SyntaxKind.PlusToken, ts.SyntaxKind.MinusToken, ts.SyntaxKind.AsteriskToken].includes(k) && isNumberType(checker.getTypeAtLocation(n.left))) add("number", n);
      if (k === ts.SyntaxKind.EqualsToken || (k >= ts.SyntaxKind.FirstCompoundAssignment && k <= ts.SyntaxKind.LastCompoundAssignment)) {
        if (!ts.isIdentifier(n.left)) add("mutation-other", n);
      }
    }
    if (ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) {
      if (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken) add("mutation", n);
    }
    // integer literals as string indices (s.slice(0, 4), padStart(2, "0")) are in the subset
    const idxArg = (x) => ts.isCallExpression(x.parent) && x.parent.arguments.includes(x) && ts.isPropertyAccessExpression(x.parent.expression)
      && ["slice", "padStart"].includes(x.parent.expression.name.text) && isStringType(checker.getTypeAtLocation(x.parent.expression.expression));
    // literals pdd-ts accepts: comparator results (-1/0/1 inside a sort/toSorted callback) and
    // `xs.length === 0` / `> 0` on arrays
    const inComparator = (x) => { for (let p = x.parent; p; p = p.parent) { if (ts.isCallExpression(p) && ts.isPropertyAccessExpression(p.expression) && ["sort", "toSorted"].includes(p.expression.name.text)) return true; if (ts.isFunctionDeclaration(p)) return false; } return false; };
    const lenZero = (x) => x.text === "0" && ts.isBinaryExpression(x.parent) && x.parent.right === x && ts.isPropertyAccessExpression(x.parent.left) && x.parent.left.name.text === "length" && checker.isArrayType(checker.getTypeAtLocation(x.parent.left.expression));
    if (ts.isNumericLiteral(n) && !(idxArg(n) && /^\d+$/.test(n.text)) && !(inComparator(n) && ["0", "1"].includes(n.text)) && !lenZero(n)) add("number", n);
    if (ts.isNewExpression(n)) {
      const c = n.expression.getText();
      if (c === "Date") add("time", n);
      else if (c === "Map" || c === "Set") add(primitiveKeys(checker.getTypeAtLocation(n)) ? "collections" : "collections-other", n);
      else if (c === "WeakMap" || c === "WeakSet") add("collections-other", n);
      else if (c === "RegExp") add("regex", n);
      else if (c === "URL" || c === "Response" || c === "Request") add("library", n);
      else if (/^[A-Z]/.test(c) && !/Error$/.test(c)) add("oop", n);
    }
    if (ts.isCallExpression(n)) {
      f.logic += 0;
      const callee = n.expression;
      const text = callee.getText();
      if (/^Math\.random$/.test(text) || /randomUUID|randomBytes/.test(text)) add("random", n);
      else if (/^Math\./.test(text) && FLOAT_MATH.has(text.slice(5))) add("float-math", n);
      if (/^(Date)\.(now|parse|UTC)$/.test(text)) add("time", n);
      if (/^console\./.test(text) || text === "fetch" || text === "require") add("io", n);
      if (text === "JSON.parse" || text === "JSON.stringify") add("strings-other", n);
      if (text === "Number" || text === "parseInt" || text === "parseFloat") add("strings-other", n);
      if (text === "String") add("strings", n);
      for (const a of n.arguments) if ((ts.isStringLiteral(a) || ts.isNoSubstitutionTemplateLiteral(a) || ts.isTemplateExpression(a)) && SQL_RE.test(a.getText().slice(1))) add("sql", n);
      if (ts.isPropertyAccessExpression(callee)) {
        const m = callee.name.text, rt = checker.getTypeAtLocation(callee.expression), rts = typeStr(callee.expression);
        if (["prepare", "exec", "pragma", "transaction"].includes(m) && /Database|Statement/.test(rts)) add("sql", n);
        if (["run", "all", "get", "iterate"].includes(m) && /Statement/.test(rts)) add("sql", n);
        if (MUTATING.has(m) && (checker.isArrayType(rt) || /^(Map|Set)</.test(rts))) {
          const local = ts.isIdentifier(callee.expression) && ts.isExpressionStatement(n.parent);
          const ok = checker.isArrayType(rt) ? (m === "push" || m === "sort") && (local || ts.isArrayLiteralExpression(callee.expression))
            : ["set", "add", "delete"].includes(m) && local;
          add(ok ? "mutation" : "mutation-other", n);
        }
        if (/^(Map|Set|ReadonlyMap|ReadonlySet)</.test(rts))
          add(primitiveKeys(rt) && ["get", "has", "keys", "values", "entries", "set", "add", "delete"].includes(m) ? "collections" : "collections-other", n);
        if (isStringType(rt) && (STRING_METHODS.has(m) || ["replace", "replaceAll", "match", "matchAll", "search", "includes"].includes(m))) {
          add(STRING_SUPPORTED.has(m) ? "strings" : "strings-other", n);
          if (n.arguments.some((a) => ts.isRegularExpressionLiteral(a))) add("regex", n);
        }
        if (m === "test" || m === "exec") { if (ts.isRegularExpressionLiteral(callee.expression) || /RegExp/.test(rts)) add("regex", n); }
        if (["toFixed", "toLocaleString", "toPrecision"].includes(m)) add("format", n);
        if (DATE_METHODS.test(m) && /Date/.test(rts)) add("time", n);
        if (/^Intl\./.test(text)) add("format", n);
        if (/^process\.env/.test(text)) add("env", n);
      }
      // where the callee is defined: project function (call edge) or library / node module
      const target = ts.isPropertyAccessExpression(callee) ? callee.name : callee;
      const d = declFile(target);
      if (d) {
        const p = pkgOf(d.file);
        const mod = importModuleOf(d.decl) ?? "";
        if (IO_MODULES.has(mod)) add("io", n);
        else if (p && !p.startsWith("@types/") && p !== "typescript") {
          if (p === "better-sqlite3") add("sql", n);
          else if (p === "react" || p === "react-dom" || p.startsWith("next")) add(p === "react" ? "ui" : "library", n);
          else add("library", n);
        } else if (p === "@types/node" && /\b(fs|child_process|crypto|net|http|os)\b/.test(d.file)) add("io", n);
        else if (!p) {
          const g = byDecl.get(d.decl) ?? byDecl.get(d.decl.initializer);
          if (g && g !== f) f.calls.add(g);
          if (g === f) add("recursion", n);
        }
      }
    }
    if (ts.isPropertyAccessExpression(n) && /^process\.env\b/.test(n.getText())) add("env", n);
    ts.forEachChild(n, visit);
  };
  if (n0.body) visit(n0.body);
  if (f.file.endsWith(".tsx") && [...f.blockers.keys()].includes("ui")) add("ui", n0);
}

// ── classification (transitive over the call graph) ─────────────────────────────────────────
const own = (f) => [...f.blockers.keys()];
const hasShell = (f) => own(f).some((k) => SHELL.has(k));
const classOf = new Map();
const LOGIC_MIXED = 6;
function classify(f, stack = new Set()) {
  if (classOf.has(f)) return classOf.get(f);
  if (stack.has(f)) return "refactor"; // mutual recursion
  stack.add(f);
  let c;
  const ks = own(f);
  if (ks.includes("ui")) c = "ui";
  else if (hasShell(f)) c = f.logic >= LOGIC_MIXED ? "mixed" : "shell";
  else if (ks.every(supported)) c = "provable";
  else if (ks.every((k) => supported(k) || registry.blockers[k]?.status === "planned")) c = "framework";
  else if (ks.every((k) => supported(k) || registry.blockers[k]?.status === "planned" || registry.blockers[k]?.mechanical)) c = "refactor";
  else c = "refactor";
  // a function is no better than what it calls (ignoring shell callees for shell/mixed)
  if (c !== "shell" && c !== "mixed" && c !== "ui") {
    const rank = { provable: 0, framework: 1, refactor: 2 };
    for (const g of f.calls) {
      const gc = classify(g, stack);
      const eff = gc === "shell" || gc === "mixed" || gc === "ui" ? "refactor" : gc;
      if (rank[eff] > rank[c]) c = eff;
    }
  }
  stack.delete(f);
  classOf.set(f, c);
  return c;
}
fns.forEach((f) => classify(f));

// ── report ────────────────────────────────────────────────────────────────────────────────────
const CLASSES = ["provable", "framework", "refactor", "mixed", "shell", "ui"];
const sum = (xs) => xs.reduce((s, f) => s + f.loc, 0);
const total = sum(fns);
const pct = (n) => (total ? `${Math.round((100 * n) / total)}%` : "0%");
const byClass = Object.fromEntries(CLASSES.map((c) => [c, fns.filter((f) => classOf.get(f) === c)]));
const blockerStats = new Map();
for (const f of fns) for (const k of own(f)) {
  const s = blockerStats.get(k) ?? { fns: 0, loc: 0 };
  s.fns++; s.loc += f.loc; blockerStats.set(k, s);
}
const mods = new Map();
for (const f of fns) {
  const m = mods.get(f.file) ?? Object.fromEntries(CLASSES.map((c) => [c, 0]));
  m[classOf.get(f)] += f.loc; mods.set(f.file, m);
}
const L = [];
L.push(`# Provability report: ${path.basename(root)}`, "");
L.push(`Functions in ${srcDirs.map(rel).join(", ")}: **${fns.length}**, ${total} lines of code. View: ${assumePlanned ? "**after the planned framework features**" : "**current framework**"} (features.json).`, "");
L.push("| Class | Meaning | Functions | Lines | Share |", "|---|---|---|---|---|");
const MEAN = {
  provable: "in the pdd-ts subset, and so is everything it calls: extract and prove as is",
  framework: "blocked only by planned framework features",
  refactor: "needs a refactoring recipe (Cents, inject time, errors as values, …)",
  mixed: "logic tangled with I/O, UI or libraries: extract the decision (R3)",
  shell: "glue with little logic (routes, I/O wrappers): stays trusted, keep thin",
  ui: "presentation (React/JSX): trusted; move money logic out of it",
};
for (const c of CLASSES) L.push(`| **${c}** | ${MEAN[c]} | ${byClass[c].length} | ${sum(byClass[c])} | ${pct(sum(byClass[c]))} |`);
L.push("", "## Blockers", "", "| Blocker | Framework feature | Status | Recipe | Functions | Lines |", "|---|---|---|---|---|---|");
for (const [k, s] of [...blockerStats].sort((a, b) => b[1].loc - a[1].loc)) {
  const r = registry.blockers[k] ?? {};
  L.push(`| ${k} | ${r.feature ?? "?"} | ${r.status ?? "?"} | ${r.recipe ?? "?"} | ${s.fns} | ${s.loc} |`);
}
L.push("", "## Modules", "", `| Module | ${CLASSES.join(" | ")} |`, `|---|${CLASSES.map(() => "---").join("|")}|`);
for (const [m, c] of [...mods].sort((a, b) => CLASSES.reduce((t, k) => t + b[1][k], 0) - CLASSES.reduce((t, k) => t + a[1][k], 0)))
  L.push(`| ${m} | ${CLASSES.map((k) => c[k] || "").join(" | ")} |`);
L.push("", "## Candidates to extract the decision from the effect (mixed, by logic)", "");
for (const f of byClass.mixed.sort((a, b) => b.logic - a.logic).slice(0, 20))
  L.push(`- \`${f.id}\` (${f.loc} lines, ${f.logic} decisions): ${own(f).join(", ")}`);
// what each recipe would touch (refactor + mixed, business logic only)
L.push("", "## Refactoring work by recipe (refactor + mixed functions)", "", "| Recipe | Blockers | Functions | Lines |", "|---|---|---|---|");
const work = new Map();
for (const f of [...byClass.refactor, ...byClass.mixed]) {
  const seen = new Set();
  for (const k of own(f)) {
    if (supported(k)) continue;
    const r = registry.blockers[k]?.recipe ?? "?";
    if (seen.has(r)) continue; seen.add(r);
    const w = work.get(r) ?? { ks: new Set(), fns: 0, loc: 0 };
    w.ks.add(k); w.fns++; w.loc += f.loc; work.set(r, w);
  }
  for (const k of own(f)) if (!supported(k)) work.get(registry.blockers[k]?.recipe ?? "?")?.ks.add(k);
}
for (const [r, w] of [...work].sort((a, b) => b[1].loc - a[1].loc)) L.push(`| ${r} | ${[...w.ks].join(", ")} | ${w.fns} | ${w.loc} |`);
L.push("", "## Provable now", "");
L.push(byClass.provable.length ? byClass.provable.map((f) => `\`${f.id}\``).join(", ") : "(none)");
const out = L.join("\n") + "\n";
if (opt("--md")) fs.writeFileSync(opt("--md"), out); else process.stdout.write(out);
if (opt("--json")) fs.writeFileSync(opt("--json"), JSON.stringify(fns.map((f) => ({
  id: f.id, loc: f.loc, class: classOf.get(f), logic: f.logic,
  blockers: Object.fromEntries([...f.blockers].map(([k, v]) => [k, v])), calls: [...f.calls].map((g) => g.id),
})), null, 1));

#!/usr/bin/env node
// pdd-ts: translate a strict, pure TypeScript subset to Lean 4 (shallow embedding).
//
//   node ts2lean.mjs <pkgDir> <LeanModule> [--conform N] [--callgraph]
//
// Writes the Lean module to stdout-specified path conventions (see tools/pdd):
//   gen/Gen/TS/<Pkg>.lean          the extracted definitions (namespace ts.<pkg>)
//   .lake/ts-conform/<Pkg>.lean    with --conform N: N random cases per exported function, run in
//                                  Node and checked in Lean with #guard (differential test of
//                                  this translator: any mismatch is a translator bug)
//
// The subset (v0) — everything else is REJECTED with a reason, never guessed:
//   types     bigint ↦ Int (exact: JS bigint is unbounded), boolean ↦ Bool, string ↦ String,
//             T[] / readonly T[] / ReadonlyArray<T> ↦ List T, object type aliases ↦ structure,
//             string-literal unions ↦ inductive. `number` (IEEE double) is not in the subset.
//   functions `function f(x: T, …): R { … }` with explicit types; bodies are `const` bindings,
//             `if (c) { … return … }` and `return e`; no loops, mutation, classes, throw, recursion.
//   exprs     bigint + - * and unary -, comparisons, === !== on primitives/enums, && || !,
//             c ? a : b, field access, object literals (incl. {...o, f: v}), array literals
//             (incl. spread), calls to subset functions, xs.map/filter/some/every/reduce(…, init),
//             xs.includes(x) on primitives, string + string.
// Every subset function is total: no operation in the subset can throw.
import ts from "typescript";
import fs from "node:fs";
import path from "node:path";
import { pathToFileURL } from "node:url";

const [pkgDir, leanModule, ...rest] = process.argv.slice(2);
const conformN = rest.includes("--conform") ? +rest[rest.indexOf("--conform") + 1] : 0;
const pkg = path.basename(path.resolve(pkgDir));
const ns = `ts.${pkg}`;

class Reject extends Error {}
const errors = [];
const where = (n) => {
  const sf = n.getSourceFile();
  const { line, character } = sf.getLineAndCharacterOfPosition(n.getStart());
  return `${path.relative(process.cwd(), sf.fileName)}:${line + 1}:${character + 1}`;
};
const reject = (n, msg) => { throw new Reject(`${where(n)}: ${msg}`); };

// ── program ──────────────────────────────────────────────────────────────────────────────────
const srcDir = path.join(pkgDir, "src");
const files = fs.readdirSync(srcDir).filter((f) => f.endsWith(".ts") && !f.endsWith(".test.ts")).sort()
  .map((f) => path.join(srcDir, f));
const program = ts.createProgram(files, {
  strict: true, noImplicitAny: true, target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext,
  noEmit: true, skipLibCheck: true,
});
const diags = ts.getPreEmitDiagnostics(program);
if (diags.length) {
  for (const d of diags) console.error("tsc:", ts.flattenDiagnosticMessageText(d.messageText, "\n"));
  process.exit(2);
}
const checker = program.getTypeChecker();

const LEAN_KW = new Set(("fun let in if then else match with do end at by have show from where def theorem " +
  "structure inductive open namespace section variable universe import return for unless mut true false " +
  "Type Prop Sort deriving instance class extends calc partial private protected public noncomputable " +
  "macro syntax notation local attribute abbrev example axiom opaque mutual termination_by decreasing_by").split(" "));
const id = (s) => (/^[A-Za-z_][A-Za-z0-9_']*$/.test(s) && !LEAN_KW.has(s) ? s : `«${s}»`);

// ── types ────────────────────────────────────────────────────────────────────────────────────
const enums = new Map();    // alias name -> [members]
const structs = new Map();  // alias name -> [[field, typeNode]]
const funcs = new Map();    // name -> FunctionDeclaration
const out = [];             // emitted Lean declarations, in order

function leanType(t) {
  switch (t.kind) {
    case ts.SyntaxKind.BigIntKeyword: return "Int";
    case ts.SyntaxKind.BooleanKeyword: return "Bool";
    case ts.SyntaxKind.StringKeyword: return "String";
    case ts.SyntaxKind.NumberKeyword:
      reject(t, "`number` is IEEE double and outside the verified subset; use `bigint` (exact integers, e.g. cents)");
    case ts.SyntaxKind.ArrayType: return `(List ${leanType(t.elementType)})`;
    case ts.SyntaxKind.TypeOperator:
      if (t.operator === ts.SyntaxKind.ReadonlyKeyword) return leanType(t.type);
      break;
    case ts.SyntaxKind.TypeReference: {
      const n = t.typeName.getText();
      if ((n === "ReadonlyArray" || n === "Array") && t.typeArguments?.length === 1)
        return `(List ${leanType(t.typeArguments[0])})`;
      if (enums.has(n) || structs.has(n)) return id(n);
      reject(t, `unknown type \`${n}\` (declare it before use as a type alias in the package)`);
    }
  }
  reject(t, `type \`${t.getText()}\` is outside the subset`);
}

function declareAlias(d) {
  const name = d.name.text, t = d.type;
  if (ts.isUnionTypeNode(t) && t.types.every((m) => ts.isLiteralTypeNode(m) && ts.isStringLiteral(m.literal))) {
    const ms = t.types.map((m) => m.literal.text);
    enums.set(name, ms);
    out.push(`/-- ${where(d)} -/\ninductive ${id(name)} where\n` + ms.map((m) => `  | ${id(m)}`).join("\n") +
      `\n  deriving DecidableEq, Repr, Inhabited, Hashable`);
    return;
  }
  if (ts.isTypeLiteralNode(t)) {
    const fields = t.members.map((m) => {
      if (!ts.isPropertySignature(m) || !m.type || m.questionToken) reject(m, "only required, typed properties are in the subset");
      return [m.name.getText(), m.type];
    });
    structs.set(name, fields);
    out.push(`/-- ${where(d)} -/\nstructure ${id(name)} where\n` +
      fields.map(([f, ty]) => `  ${id(f)} : ${leanType(ty)}`).join("\n") +
      `\n  deriving DecidableEq, Repr, Inhabited, Hashable`);
    return;
  }
  reject(d, "type aliases must be object types or unions of string literals");
}

// ── expressions ──────────────────────────────────────────────────────────────────────────────
const tyOf = (e) => checker.getTypeAtLocation(e);
const aliasOf = (t) => {
  const a = t.aliasSymbol?.name ?? (t.isUnion() && t.types[0]?.aliasSymbol?.name);
  if (a) return a;
  // anonymous object type (e.g. `{...row, f: v}` inferred through map): structural match
  if (t.flags & ts.TypeFlags.Object && !checker.isArrayType(t)) {
    const keys = checker.getPropertiesOfType(t).map((p) => p.name).sort().join(",");
    const hits = [...structs].filter(([, fs]) => fs.map(([f]) => f).sort().join(",") === keys);
    if (hits.length === 1) return hits[0][0];
  }
  return undefined;
};
const isBig = (t) => (t.flags & ts.TypeFlags.BigIntLike) !== 0;
const isStr = (t) => (t.flags & ts.TypeFlags.StringLike) !== 0 || (t.isUnion() && t.types.every((u) => u.flags & ts.TypeFlags.StringLike));
const isBool = (t) => (t.flags & ts.TypeFlags.BooleanLike) !== 0;
const isPrimitive = (t) => isBig(t) || isStr(t) || isBool(t);

function enumFor(lit) {
  // which literal-union alias does this string literal belong to (contextual type or comparison partner)?
  const cands = [checker.getContextualType(lit)];
  const p = lit.parent;
  if (ts.isBinaryExpression(p)) cands.push(tyOf(p.left === lit ? p.right : p.left));
  if (ts.isCallExpression(p) && ts.isPropertyAccessExpression(p.expression) && p.expression.name.text === "includes") {
    const arr = tyOf(p.expression.expression); cands.push(checker.getTypeArguments?.(arr)?.[0]);
  }
  for (const c of cands) { const a = c && aliasOf(c); if (a && enums.has(a)) return a; }
  // narrowing drops the alias (after `t === "a" ||`, t : "b" | "c"): match by membership instead
  for (const c of cands) {
    if (!c) continue;
    const parts = c.isUnion() ? c.types : [c];
    if (!parts.every((u) => u.isStringLiteral())) continue;
    const vals = parts.map((u) => u.value);
    const hits = [...enums].filter(([, ms]) => vals.every((v) => ms.includes(v)));
    if (hits.length === 1) return hits[0][0];
    if (hits.length > 1) reject(lit, `"${lit.text}" could belong to ${hits.map((h) => h[0]).join(" or ")}; annotate`);
  }
  return undefined;
}

function expr(e, env) {
  switch (e.kind) {
    case ts.SyntaxKind.BigIntLiteral: return `(${e.text.slice(0, -1)} : Int)`;
    case ts.SyntaxKind.NumericLiteral: reject(e, "number literals are not in the subset; write a bigint literal like `0n`");
    case ts.SyntaxKind.TrueKeyword: return "true";
    case ts.SyntaxKind.FalseKeyword: return "false";
    case ts.SyntaxKind.StringLiteral:
    case ts.SyntaxKind.NoSubstitutionTemplateLiteral: {
      const a = enumFor(e);
      if (a) { if (!enums.get(a).includes(e.text)) reject(e, `"${e.text}" is not a member of ${a}`); return `${id(a)}.${id(e.text)}`; }
      if (!/^[\x20-\x7e]*$/.test(e.text)) reject(e, "v0: string literals must be printable ASCII");
      return JSON.stringify(e.text);
    }
    case ts.SyntaxKind.Identifier: {
      if (env.has(e.text)) return id(e.text);
      if (funcs.has(e.text)) return id(e.text);
      reject(e, `unknown identifier \`${e.text}\``);
    }
    case ts.SyntaxKind.ParenthesizedExpression: return expr(e.expression, env);
    case ts.SyntaxKind.PrefixUnaryExpression: {
      const a = expr(e.operand, env);
      if (e.operator === ts.SyntaxKind.ExclamationToken) return `(!${a})`;
      if (e.operator === ts.SyntaxKind.MinusToken && isBig(tyOf(e.operand))) return `(-${a})`;
      reject(e, "unsupported prefix operator");
    }
    case ts.SyntaxKind.BinaryExpression: return binary(e, env);
    case ts.SyntaxKind.ConditionalExpression:
      return `(if ${expr(e.condition, env)} then ${expr(e.whenTrue, env)} else ${expr(e.whenFalse, env)})`;
    case ts.SyntaxKind.PropertyAccessExpression: {
      if (e.questionDotToken) reject(e, "optional chaining is not in the subset");
      const t = tyOf(e.expression);
      if (e.name.text === "length") reject(e, "`.length` is a number; v0 has no numbers (compare with `xs.some(…)`, or count with reduce over bigint)");
      const a = aliasOf(t);
      if (!a || !structs.has(a)) reject(e, "field access on a non-struct value");
      return `${expr(e.expression, env)}.${id(e.name.text)}`;
    }
    case ts.SyntaxKind.CallExpression: return call(e, env);
    case ts.SyntaxKind.ObjectLiteralExpression: return objectLit(e, env);
    case ts.SyntaxKind.ArrayLiteralExpression: {
      const parts = []; let cur = [];
      for (const el of e.elements) {
        if (ts.isSpreadElement(el)) { if (cur.length) parts.push(`[${cur.join(", ")}]`); cur = []; parts.push(expr(el.expression, env)); }
        else cur.push(expr(el, env));
      }
      if (cur.length || !parts.length) parts.push(`[${cur.join(", ")}]`);
      const lt = listElemLean(tyOf(e), e);
      return `(${parts.join(" ++ ")} : List ${lt})`;
    }
  }
  reject(e, `expression \`${e.getText().slice(0, 40)}\` is outside the subset`);
}

function listElemLean(t, at) {
  const args = checker.getTypeArguments(t);
  return typeToLean(args[0], at);
}
function typeToLean(t, at) {
  if (isBig(t)) return "Int";
  if (isBool(t)) return "Bool";
  const a = aliasOf(t);
  if (a && (enums.has(a) || structs.has(a))) return id(a);
  if (isStr(t)) return "String";
  if (checker.isArrayType(t)) return `(List ${listElemLean(t, at)})`;
  reject(at, `cannot express type \`${checker.typeToString(t)}\` in the subset`);
}

function binary(e, env) {
  const op = e.operatorToken.kind, L = () => expr(e.left, env), R = () => expr(e.right, env);
  const lt = tyOf(e.left);
  switch (op) {
    case ts.SyntaxKind.PlusToken:
      if (isBig(lt)) return `(${L()} + ${R()})`;
      if (isStr(lt) && isStr(tyOf(e.right))) return `(${L()} ++ ${R()})`;
      reject(e, "`+` only on bigint or string");
    case ts.SyntaxKind.MinusToken: if (isBig(lt)) return `(${L()} - ${R()})`; break;
    case ts.SyntaxKind.AsteriskToken: if (isBig(lt)) return `(${L()} * ${R()})`; break;
    case ts.SyntaxKind.SlashToken: case ts.SyntaxKind.PercentToken:
      reject(e, "`/` and `%` throw on 0n and truncate toward zero; not in v0");
    case ts.SyntaxKind.LessThanToken: return `(decide (${L()} < ${R()}))`;
    case ts.SyntaxKind.LessThanEqualsToken: return `(decide (${L()} ≤ ${R()}))`;
    case ts.SyntaxKind.GreaterThanToken: return `(decide (${L()} > ${R()}))`;
    case ts.SyntaxKind.GreaterThanEqualsToken: return `(decide (${L()} ≥ ${R()}))`;
    case ts.SyntaxKind.EqualsEqualsEqualsToken: case ts.SyntaxKind.ExclamationEqualsEqualsToken: {
      const a = aliasOf(lt);
      if (!(isPrimitive(lt) || (a && enums.has(a)))) reject(e, "`===` on objects/arrays compares references in JS; compare fields instead");
      return op === ts.SyntaxKind.EqualsEqualsEqualsToken ? `(${L()} == ${R()})` : `(${L()} != ${R()})`;
    }
    case ts.SyntaxKind.AmpersandAmpersandToken: return `(${L()} && ${R()})`;
    case ts.SyntaxKind.BarBarToken: return `(${L()} || ${R()})`;
    case ts.SyntaxKind.EqualsEqualsToken: case ts.SyntaxKind.ExclamationEqualsToken:
      reject(e, "loose equality (==) is not in the subset; use ===");
  }
  reject(e, `operator \`${e.operatorToken.getText()}\` is outside the subset`);
}

function lambda(f, arity, env) {
  if (!ts.isArrowFunction(f) && !ts.isFunctionExpression(f)) reject(f, "callback must be an arrow function");
  if (f.parameters.length !== arity) reject(f, `callback must take exactly ${arity} parameter(s)`);
  const ps = f.parameters.map((p) => { if (!ts.isIdentifier(p.name)) reject(p, "destructuring is not in the subset"); return p.name.text; });
  const env2 = new Set([...env, ...ps]);
  const body = ts.isBlock(f.body) ? block(f.body.statements, 0, env2) : expr(f.body, env2);
  return `(fun ${ps.map(id).join(" ")} => ${body})`;
}

function call(e, env) {
  if (ts.isPropertyAccessExpression(e.expression)) {
    const recv = e.expression.expression, m = e.expression.name.text, rt = tyOf(recv);
    if (!checker.isArrayType(rt)) reject(e, `method \`${m}\` on a non-array value`);
    const xs = expr(recv, env), a = e.arguments;
    switch (m) {
      case "map": if (a.length === 1) return `(List.map ${lambda(a[0], 1, env)} ${xs})`; break;
      case "filter": if (a.length === 1) return `(List.filter ${lambda(a[0], 1, env)} ${xs})`; break;
      case "some": if (a.length === 1) return `(List.any ${xs} ${lambda(a[0], 1, env)})`; break;
      case "every": if (a.length === 1) return `(List.all ${xs} ${lambda(a[0], 1, env)})`; break;
      case "reduce":
        if (a.length === 2) return `(List.foldl ${lambda(a[0], 2, env)} ${expr(a[1], env)} ${xs})`;
        reject(e, "reduce without an initial value throws on []; pass one");
      case "includes": {
        const el = checker.getTypeArguments(rt)[0], al = aliasOf(el);
        if (a.length === 1 && (isPrimitive(el) || (al && enums.has(al)))) return `(List.contains ${xs} ${expr(a[0], env)})`;
        break;
      }
    }
    reject(e, `array method \`${m}\` (with these arguments) is outside the subset`);
  }
  if (ts.isIdentifier(e.expression) && funcs.has(e.expression.text)) {
    const f = funcs.get(e.expression.text);
    if (f.parameters.length !== e.arguments.length) reject(e, "optional/rest arguments are not in the subset");
    return `(${id(e.expression.text)} ${e.arguments.map((x) => expr(x, env)).join(" ")})`;
  }
  reject(e, "only calls to functions of this package and array methods are in the subset");
}

function objectLit(e, env) {
  const t = checker.getContextualType(e) ?? tyOf(e);
  let a = aliasOf(t);
  if (!a || !structs.has(a)) {
    // TS types are structural: `{...o, f: v}` has o's type; otherwise the unique declared struct
    // with exactly these fields (Lean then checks the field types)
    const sp = e.properties[0];
    if (sp && ts.isSpreadAssignment(sp)) a = aliasOf(tyOf(sp.expression));
    else {
      const keys = e.properties.map((p) => p.name?.getText()).sort().join(",");
      const hits = [...structs].filter(([, fs]) => fs.map(([f]) => f).sort().join(",") === keys);
      if (hits.length > 1) reject(e, `object literal matches several structs (${hits.map((h) => h[0]).join(", ")}); annotate`);
      a = hits[0]?.[0];
    }
  }
  if (!a || !structs.has(a)) reject(e, "object literals need a declared struct type (annotate the return type / const)");
  const fields = structs.get(a).map(([f]) => f);
  let base = null; const given = new Map();
  e.properties.forEach((p, i) => {
    if (ts.isSpreadAssignment(p)) { if (i !== 0) reject(p, "spread must come first: {...o, f: v}"); base = expr(p.expression, env); }
    else if (ts.isPropertyAssignment(p)) given.set(p.name.getText(), expr(p.initializer, env));
    else if (ts.isShorthandPropertyAssignment(p)) given.set(p.name.text, expr(p.name, env));
    else reject(p, "only plain properties and a leading spread");
  });
  for (const k of given.keys()) if (!fields.includes(k)) reject(e, `${a} has no field ${k}`);
  if (!base) for (const f of fields) if (!given.has(f)) reject(e, `missing field ${f} of ${a}`);
  const body = [...given].map(([k, v]) => `${id(k)} := ${v}`).join(", ");
  return base ? `({ ${base} with ${body} } : ${id(a)})` : `({ ${body} } : ${id(a)})`;
}

// ── statements ───────────────────────────────────────────────────────────────────────────────
const returns = (s) => ts.isReturnStatement(s) || (ts.isBlock(s) && s.statements.length && returns(s.statements.at(-1))) ||
  (ts.isIfStatement(s) && s.elseStatement && returns(s.thenStatement) && returns(s.elseStatement));
const stmts = (s) => (ts.isBlock(s) ? [...s.statements] : [s]);

function block(ss, i, env) {
  if (i >= ss.length) reject(ss[ss.length - 1] ?? ss, "function can fall off the end without returning");
  const s = ss[i];
  if (ts.isReturnStatement(s)) {
    if (!s.expression) reject(s, "return needs a value");
    if (i !== ss.length - 1) reject(ss[i + 1], "unreachable code after return");
    return expr(s.expression, env);
  }
  if (ts.isVariableStatement(s)) {
    if (!(s.declarationList.flags & ts.NodeFlags.Const)) reject(s, "only `const` (no mutation)");
    let acc = "", env2 = new Set(env);
    for (const d of s.declarationList.declarations) {
      if (!ts.isIdentifier(d.name) || !d.initializer) reject(d, "const needs a name and an initializer");
      const ty = d.type ? ` : ${leanType(d.type)}` : "";
      acc += `let ${id(d.name.text)}${ty} := ${expr(d.initializer, env2)}; `;
      env2.add(d.name.text);
    }
    return `(${acc}${block(ss, i + 1, env2)})`;
  }
  if (ts.isIfStatement(s)) {
    const c = expr(s.expression, env);
    if (!returns(s.thenStatement)) reject(s, "v0: the then-branch of an if must return");
    const th = block(stmts(s.thenStatement), 0, env);
    if (s.elseStatement) {
      if (!returns(s.elseStatement)) reject(s.elseStatement, "v0: the else-branch must return");
      if (i !== ss.length - 1) reject(ss[i + 1], "unreachable code after if/else that returns");
      return `(if ${c} then ${th} else ${block(stmts(s.elseStatement), 0, env)})`;
    }
    return `(if ${c} then ${th} else ${block(ss, i + 1, env)})`;
  }
  reject(s, `statement kind ${ts.SyntaxKind[s.kind]} is outside the subset (no loops, mutation or throw in v0)`);
}

// ── module ───────────────────────────────────────────────────────────────────────────────────
const calls = new Map(); // call graph: f -> Set(g)
for (const sf of program.getSourceFiles().filter((s) => files.includes(path.resolve(s.fileName)) || files.includes(s.fileName))) {
  for (const st of sf.statements) {
    try {
      if (ts.isTypeAliasDeclaration(st)) declareAlias(st);
      else if (ts.isFunctionDeclaration(st)) {
        if (!st.name || !st.body) reject(st, "functions need a name and a body");
        funcs.set(st.name.text, st);
      } else if (ts.isImportDeclaration(st)) reject(st, "v0: one self-contained package (no imports)");
      else if (!ts.isEmptyStatement(st)) reject(st, `top-level ${ts.SyntaxKind[st.kind]} is outside the subset`);
    } catch (err) { if (err instanceof Reject) errors.push(err.message); else throw err; }
  }
}
const defs = [];
for (const [name, f] of funcs) {
  try {
    if (f.typeParameters?.length) reject(f, "generic functions are not in v0");
    if (f.asteriskToken || f.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)) reject(f, "async/generator functions are not in the subset");
    if (!f.type) reject(f, "explicit return type required");
    const ps = f.parameters.map((p) => {
      if (!ts.isIdentifier(p.name) || !p.type || p.questionToken || p.initializer || p.dotDotDotToken) reject(p, "parameters need a name and a type (no optional/default/rest)");
      return [p.name.text, p.type];
    });
    const sig = ps.map(([n, t]) => `(${id(n)} : ${leanType(t)})`).join(" ") + ` : ${leanType(f.type)}`;  // signature first: clearer errors
    const env = new Set(ps.map(([n]) => n));
    const body = block([...f.body.statements], 0, env);
    // recursion check (call graph)
    const cs = new Set();
    const visit = (n) => { if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && funcs.has(n.expression.text)) cs.add(n.expression.text); ts.forEachChild(n, visit); };
    visit(f.body); calls.set(name, cs);
    if (cs.has(name)) reject(f, "recursion is not in v0 (use map/filter/reduce)");
    defs.push({ name, text: `/-- ${where(f)} -/\ndef ${id(name)} ${sig} :=\n  ${body}`,
      exported: !!f.modifiers?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword), params: ps, ret: f.type, decl: f });
  } catch (err) { if (err instanceof Reject) errors.push(err.message); else throw err; }
}
if (errors.length) {
  for (const e of errors) console.error("✖ outside the pdd-ts subset:", e);
  process.exit(1);
}
// order defs so callees come first (no recursion, so a topological order exists)
const ordered = [], seen = new Set();
const place = (n, stack = new Set()) => {
  if (seen.has(n)) return; if (stack.has(n)) { console.error(`✖ mutual recursion through ${n}`); process.exit(1); }
  stack.add(n); for (const g of calls.get(n) ?? []) place(g, stack); seen.add(n); ordered.push(defs.find((d) => d.name === n));
};
for (const d of defs) place(d.name);

const lean = `-- GENERATED by tools/pdd-ts (ts2lean) from ${path.relative(process.cwd(), pkgDir)}/src. Do not edit.
-- Semantics: bigint ↦ Int (exact), boolean ↦ Bool, string ↦ String, arrays ↦ List.
-- Every definition is total: the subset contains no operation that can throw.
namespace ${ns}

${out.join("\n\n")}

${ordered.map((d) => d.text).join("\n\n")}

end ${ns}
`;
const genPath = path.join(process.cwd(), "gen", ...leanModule.split(".")) + ".lean";
fs.mkdirSync(path.dirname(genPath), { recursive: true });
fs.writeFileSync(genPath, lean);
console.log(`▶ ${pkg}: ${structs.size + enums.size} types, ${defs.length} functions → ${path.relative(process.cwd(), genPath)}`);
// testing companion: random generators for falsify (small-biased Int, small String pool)
const tnames = [...enums.keys(), ...structs.keys()];
const testing = `-- GENERATED by tools/pdd-ts: generators for falsifying specs about ${ns}. Do not edit.
import ${leanModule}
import PDD.Falsify
open Plausible PDD.Falsify.Data
namespace ${ns}
${tnames.map((n) => `deriving instance Arbitrary for ${id(n)}\ninstance : Shrinkable ${id(n)} := ⟨fun _ => []⟩`).join("\n")}
end ${ns}
`;
fs.writeFileSync(genPath.replace(/\.lean$/, "Testing.lean"), testing);
fs.writeFileSync(path.join(process.cwd(), ".lake", `ts-callgraph-${pkg}.json`),
  JSON.stringify(Object.fromEntries([...calls].map(([k, v]) => [k, [...v]])), null, 1));

// ── differential conformance (translator validation) ──────────────────────────────────────────
if (conformN > 0) {
  let seed = 12345;
  const rnd = () => ((seed = (seed * 1103515245 + 12345) & 0x7fffffff) / 0x7fffffff);
  const pick = (xs) => xs[Math.floor(rnd() * xs.length)];
  const STR = ["", "a", "food", "rent", "Salary", "x y", "acc-1", "acc-2"];
  const gen = (t) => {
    switch (t.kind) {
      case ts.SyntaxKind.BigIntKeyword: return rnd() < 0.1 ? BigInt(pick([-1, 1])) * 2n ** 70n + BigInt(Math.floor(rnd() * 100)) : BigInt(Math.floor(rnd() * 2001) - 1000);
      case ts.SyntaxKind.BooleanKeyword: return rnd() < 0.5;
      case ts.SyntaxKind.StringKeyword: return pick(STR);
      case ts.SyntaxKind.TypeOperator: return gen(t.type);
      case ts.SyntaxKind.ArrayType: return Array.from({ length: Math.floor(rnd() * 6) }, () => gen(t.elementType));
      case ts.SyntaxKind.TypeReference: {
        const n = t.typeName.getText();
        if (n === "ReadonlyArray" || n === "Array") return Array.from({ length: Math.floor(rnd() * 6) }, () => gen(t.typeArguments[0]));
        if (enums.has(n)) return pick(enums.get(n));
        return Object.fromEntries(structs.get(n).map(([f, ft]) => [f, gen(ft)]));
      }
    }
  };
  const show = (v, t) => {
    switch (t.kind) {
      case ts.SyntaxKind.BigIntKeyword: return `(${v} : Int)`;
      case ts.SyntaxKind.BooleanKeyword: return String(v);
      case ts.SyntaxKind.StringKeyword: return JSON.stringify(v);
      case ts.SyntaxKind.TypeOperator: return show(v, t.type);
      case ts.SyntaxKind.ArrayType: return `([${v.map((x) => show(x, t.elementType)).join(", ")}] : List ${leanType(t.elementType)})`;
      case ts.SyntaxKind.TypeReference: {
        const n = t.typeName.getText();
        if (n === "ReadonlyArray" || n === "Array") return `([${v.map((x) => show(x, t.typeArguments[0])).join(", ")}] : List ${leanType(t.typeArguments[0])})`;
        if (enums.has(n)) return `${id(n)}.${id(v)}`;
        return `({ ${structs.get(n).map(([f, ft]) => `${id(f)} := ${show(v[f], ft)}`).join(", ")} } : ${id(n)})`;
      }
    }
  };
  // run the real TypeScript (transpiled as-is) in Node
  const tmp = fs.mkdtempSync(path.join(process.cwd(), ".lake", "pdd-ts-"));
  let js = "";
  for (const f of files) js += ts.transpileModule(fs.readFileSync(f, "utf8"), { compilerOptions: { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext } }).outputText + "\n";
  fs.writeFileSync(path.join(tmp, "m.mjs"), js);
  const mod = await import(pathToFileURL(path.join(tmp, "m.mjs")).href);
  const lines = [`import ${leanModule}`, `open ${ns}`, ""];
  let cases = 0;
  for (const d of ordered.filter((d) => d.exported)) {
    for (let k = 0; k < conformN; k++) {
      const args = d.params.map(([, t]) => gen(t));
      const res = mod[d.name](...args);
      lines.push(`#guard ${id(d.name)} ${d.params.map(([, t], i) => show(args[i], t)).join(" ")} == ${show(res, d.ret)}`);
      cases++;
    }
  }
  fs.rmSync(tmp, { recursive: true });
  const cp = path.join(process.cwd(), ".lake", "ts-conform", `${leanModule.split(".").at(-1)}.lean`);
  fs.mkdirSync(path.dirname(cp), { recursive: true });
  fs.writeFileSync(cp, lines.join("\n") + "\n");
  console.log(`▶ conformance: ${cases} Node-evaluated cases → ${path.relative(process.cwd(), cp)}`);
}

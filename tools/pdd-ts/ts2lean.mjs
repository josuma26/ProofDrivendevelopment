#!/usr/bin/env node
// pdd-ts: translate a strict, pure TypeScript subset to Lean 4 (shallow embedding).
//
//   node ts2lean.mjs <pkgDir> <LeanModule> [--conform N]
//
// Run from the repository root. Writes
//   <unit>/Gen/TS/<Pkg>.lean        the extracted definitions (namespace ts.<pkg>)
//   <unit>/Gen/TS/<Pkg>Testing.lean random generators (derived Arbitrary) for falsify
//   .lake/ts-conform/<Pkg>.lean    with --conform N: N random cases per exported function, run in
//                                  Node and checked in Lean with #guard (differential test of
//                                  this translator: any mismatch is a translator bug)
//   .lake/ts-deps-<pkg>.json       the other ts/ packages this one imports
//
// The subset (v1) — everything else is REJECTED with a reason, never guessed:
//   types     bigint ↦ Int (exact), boolean ↦ Bool, string ↦ String, T[] / readonly T[] ↦ List T,
//             object type aliases ↦ structure, string-literal unions ↦ inductive,
//             T | undefined ↦ Option T, type parameters ↦ implicit {T : Type}.
//             `number` (IEEE double) and `null` are not in the subset.
//   modules   named imports between files of the package and from other ts/<pkg>/src packages
//             (↦ `import Gen.TS.<Pkg>`, qualified names).
//   functions `function f<T>(x: T, …): R { … }` with explicit types; bodies: `const` bindings,
//             `let` accumulators updated by assignments (=, +=, -=, *=), `if` (returning, or only
//             assigning), `for (const x of xs)` loops that update accumulators (↦ List.foldl),
//             `return e`. No while/break/continue/throw/classes/recursion.
//   exprs     bigint + - * and unary -, `/` `%` (↦ Int.tdiv/tmod, JS truncation) only where the
//             divisor is visibly nonzero (literal, or guarded by if/?:/&&/early return),
//             comparisons, === !== on primitives/enums/optional primitives, && || !, c ? a : b,
//             `x === undefined` narrowing (↦ match), `x ?? d`, `undefined`, field access, object
//             and array literals (with spread), calls, xs.map/filter/some/every/find/includes,
//             xs.reduce(f, init), string + string, `${…}` templates of strings/bigints, String(n),
//             s.trim/toLowerCase/toUpperCase/startsWith/endsWith/includes/split(lit)/slice(k,k)/
//             padStart(k, s) with integer-literal indices (PDD.Str: JavaScript semantics; case
//             conversion ASCII-only), string comparisons.
// Every subset function is total: no operation in the subset can throw.
import ts from "typescript";
import fs from "node:fs";
import path from "node:path";
import { pathToFileURL } from "node:url";
import { parseRegex, reToLean, RegexReject } from "./regex.mjs";

const [pkgDir, leanModule, ...rest] = process.argv.slice(2);
const conformN = rest.includes("--conform") ? +rest[rest.indexOf("--conform") + 1] : 0;
const pkg = path.basename(path.resolve(pkgDir));
const ns = `ts.${pkg}`;
// the unit (lib/<name> or examples/<name>) whose ts/<pkg> this is: generated Lean goes to <unit>/Gen
const UNIT = path.resolve(pkgDir, "..", "..");
const camel = (s) => s.split("_").map((w) => w[0].toUpperCase() + w.slice(1)).join("");

class Reject extends Error {}
const errors = [];
const where = (n) => {
  const sf = n.getSourceFile();
  const { line, character } = sf.getLineAndCharacterOfPosition(n.getStart());
  return `${path.relative(process.cwd(), sf.fileName)}:${line + 1}:${character + 1}`;
};
const reject = (n, msg) => { throw new Reject(`${where(n)}: ${msg}`); };
const attempt = (f) => { try { return f(); } catch (err) { if (err instanceof Reject) errors.push(err.message); else throw err; } };

// ── program ──────────────────────────────────────────────────────────────────────────────────
const srcDir = path.resolve(pkgDir, "src");
const files = fs.readdirSync(srcDir).filter((f) => f.endsWith(".ts") && !f.endsWith(".test.ts")).sort()
  .map((f) => path.join(srcDir, f));
const program = ts.createProgram(files, {
  strict: true, noImplicitAny: true, target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext, lib: ["lib.es2023.d.ts"],
  moduleResolution: ts.ModuleResolutionKind.Bundler, noEmit: true, skipLibCheck: true,
});
const diags = ts.getPreEmitDiagnostics(program);
if (diags.length) {
  for (const d of diags) console.error("tsc:", d.file ? where({ getSourceFile: () => d.file, getStart: () => d.start }) : "",
    ts.flattenDiagnosticMessageText(d.messageText, "\n"));
  process.exit(2);
}
const checker = program.getTypeChecker();
/** ts package a source file belongs to (undefined for lib files). */
const pkgOf = (sf) => {
  const rel = path.relative(process.cwd(), path.resolve(sf.fileName));
  const m = rel.match(/(?:^|\/)ts\/([A-Za-z0-9_]+)\/src\/[^/]+$/);
  return m && !rel.startsWith("..") ? m[1] : undefined;
};
const sources = program.getSourceFiles().filter((s) => pkgOf(s));
const own = (n) => pkgOf(n.getSourceFile()) === pkg;

const LEAN_KW = new Set(("fun let in if then else match with do end at by have show from where def theorem " +
  "structure inductive open namespace section variable universe import return for unless mut true false " +
  "Type Prop Sort deriving instance class extends calc partial private protected public noncomputable " +
  "macro syntax notation local attribute abbrev example axiom opaque mutual termination_by decreasing_by some none to try catch finally break continue nomatch nofun at suffices obtain using " +
  // the rest of Lean 4's reserved command words (an identifier spelled like one breaks the parse)
  "prefix infix infixl infixr postfix macro_rules elab elab_rules declare_syntax_cat binder_predicate scoped " +
  "omit include export renaming hiding begin end_ instantiate set_option attribute unif_hint initialize " +
  "builtin_initialize theorem lemma inductive coinductive universe variable omit nonrec unsafe deriving " +
  "this fun λ Π Σ ∀ ∃ show from have suffices calc").split(" "));
const id = (s) => (/^[A-Za-z_][A-Za-z0-9_']*$/.test(s) && !LEAN_KW.has(s) ? s : `«${s}»`);

// ── declarations (keyed by their TS declaration node: names may repeat across packages) ─────
const types = new Map();   // TypeAliasDeclaration -> {lean, kind: "enum"|"struct", members|fields, pkg}
const regexConsts = new Map(); // VariableDeclaration of `const X = /…/` at top level -> literal
const ports = new Map();   // InterfaceDeclaration -> {lean, name, methods: [{name, params, ret, async}]}
const promiseArg = (t) => (t && ts.isTypeReferenceNode(t) && t.typeName.getText() === "Promise" && t.typeArguments?.length === 1 ? t.typeArguments[0] : undefined);
const builtinOf = (d) => ts.getJSDocTags(d).find((t) => t.tagName.text === "pddBuiltin")?.comment;
/** `@pddType <LeanName> <LeanModule>` / `@pddPort …`: an existing Lean definition (e.g. generated by
 *  pdd-sql) this declaration maps onto; it is not re-declared, its module is imported. */
const externalOf = (d, tagName) => {
  const c = ts.getJSDocTags(d).find((t) => t.tagName.text === tagName)?.comment;
  if (typeof c !== "string") return undefined;
  const [lean, module] = c.trim().split(/\s+/);
  if (!lean || !module) reject(d, `@${tagName} needs a Lean name and a Lean module`);
  return { lean, module };
};
const externalModules = new Set();
const funcs = new Map();   // FunctionDeclaration -> {lean, name, pkg}
const usedPkgs = new Set();
const leanName = (decl, name) => {
  const p = pkgOf(decl.getSourceFile());
  if (p === pkg) return id(name);
  usedPkgs.add(p);
  return `ts.${p}.${id(name)}`;
};
const resolve = (sym) => (sym && sym.flags & ts.SymbolFlags.Alias ? checker.getAliasedSymbol(sym) : sym);
const declOfNode = (n) => resolve(checker.getSymbolAtLocation(n))?.declarations?.[0];
const typeInfoOfSym = (sym) => { const d = resolve(sym)?.declarations?.[0]; return d && types.get(d); };

for (const sf of sources) for (const st of sf.statements) attempt(() => {
  if (ts.isTypeAliasDeclaration(st)) {
    const name = st.name.text, t = st.type;
    if (st.typeParameters?.length) reject(st, "generic type aliases are not in v1");
    if (ts.isUnionTypeNode(t) && t.types.every((m) => ts.isLiteralTypeNode(m) && ts.isStringLiteral(m.literal)))
      types.set(st, { lean: leanName(st, name), kind: "enum", members: t.types.map((m) => m.literal.text), decl: st });
    else if (ts.isTypeLiteralNode(t))
      types.set(st, { lean: leanName(st, name), kind: "struct", decl: st, fields: t.members.map((m) => {
        if (!ts.isPropertySignature(m) || !m.type || m.questionToken) reject(m, "only required, typed properties (use `T | undefined` for optional values)");
        return [m.name.getText(), m.type];
      }) });
    else reject(st, "type aliases must be object types or unions of string literals");
    const ext = externalOf(st, "pddType");
    if (ext) Object.assign(types.get(st), { lean: ext.lean, external: true, module: ext.module });
  } else if (ts.isInterfaceDeclaration(st)) {
    // a port: methods the code calls on the outside world (async or not)
    if (st.typeParameters?.length || st.heritageClauses?.length) reject(st, "ports are plain interfaces (no generics/extends)");
    const methods = st.members.map((m) => {
      if (!ts.isMethodSignature(m) || !m.type || m.questionToken) reject(m, "port members are methods with explicit return types");
      const params = m.parameters.map((p) => { if (!ts.isIdentifier(p.name) || !p.type || p.questionToken) reject(p, "port method parameters need a name and a type"); return [p.name.text, p.type]; });
      const inner = promiseArg(m.type);
      return { name: m.name.getText(), params, ret: inner ?? m.type, async: !!inner };
    });
    const ext = externalOf(st, "pddPort");
    ports.set(st, { lean: ext ? ext.lean : leanName(st, st.name.text), name: st.name.text, methods, decl: st, external: !!ext, module: ext?.module });
  } else if (ts.isFunctionDeclaration(st)) {
    if (!st.name || !st.body) reject(st, "functions need a name and a body");
    const b = builtinOf(st);
    funcs.set(st, { lean: b ? b.trim() : leanName(st, st.name.text), name: st.name.text, pkg: pkgOf(sf), decl: st, builtin: !!b });
  } else if (ts.isImportDeclaration(st)) {
    const spec = st.moduleSpecifier.text, c = st.importClause;
    if (!spec.startsWith(".")) reject(st, "only relative imports of ts/ packages are in the subset");
    if (!c || c.name || !c.namedBindings || !ts.isNamedImports(c.namedBindings)) reject(st, "only named imports: import { a, b } from \"…\"");
  } else if (ts.isVariableStatement(st) && st.declarationList.flags & ts.NodeFlags.Const &&
      st.declarationList.declarations.every((d) => d.initializer && ts.isRegularExpressionLiteral(d.initializer))) {
    for (const d of st.declarationList.declarations) regexConsts.set(d, d.initializer);
  } else if (!ts.isEmptyStatement(st)) reject(st, `top-level ${ts.SyntaxKind[st.kind]} is outside the subset`);
});
usedPkgs.clear();   // registration touched every foreign name; only count real uses from here on

// ── types ────────────────────────────────────────────────────────────────────────────────────
const typeParams = new Set();   // in scope while translating a generic function
const isUndefNode = (t) => t.kind === ts.SyntaxKind.UndefinedKeyword ||
  (ts.isLiteralTypeNode(t) && t.literal.kind === ts.SyntaxKind.NullKeyword);
const isNullNode = (t) => ts.isLiteralTypeNode(t) && t.literal.kind === ts.SyntaxKind.NullKeyword;

/** Map/Set keys: primitives and enums (JS compares object keys by identity, which values can't model). */
function keyCheck(node) {
  const kt = checker.getTypeFromTypeNode(node);
  if (!(isPrimitive(kt) || isEnum(kt)) || hasUndef(kt)) reject(node, "Map/Set keys must be bigint, string, boolean or a string-literal union");
}
const isMapT = (t) => /^(Readonly)?Map$/.test(t?.symbol?.name ?? "") || /^(Readonly)?Map$/.test(t?.aliasSymbol?.name ?? "");
const isSetT = (t) => /^(Readonly)?Set$/.test(t?.symbol?.name ?? "") || /^(Readonly)?Set$/.test(t?.aliasSymbol?.name ?? "");
const typeArgs = (t) => t.aliasTypeArguments ?? checker.getTypeArguments(t);

function leanType(t) {
  switch (t.kind) {
    case ts.SyntaxKind.BigIntKeyword: return "Int";
    case ts.SyntaxKind.BooleanKeyword: return "Bool";
    case ts.SyntaxKind.StringKeyword: return "String";
    case ts.SyntaxKind.NumberKeyword:
      reject(t, "`number` is IEEE double and outside the verified subset; use `bigint` (exact integers, e.g. cents)");
    case ts.SyntaxKind.ArrayType: return `(List ${leanType(t.elementType)})`;
    case ts.SyntaxKind.ParenthesizedType: return leanType(t.type);
    case ts.SyntaxKind.TypeOperator:
      if (t.operator === ts.SyntaxKind.ReadonlyKeyword) return leanType(t.type);
      break;
    case ts.SyntaxKind.UnionType: {
      const rest = t.types.filter((m) => !isUndefNode(m));
      if (t.types.some(isNullNode) && t.types.some((m) => m.kind === ts.SyntaxKind.UndefinedKeyword))
        reject(t, "`T | null | undefined`: null and undefined are different values in JS; use one of them");
      if (rest.length === 1 && t.types.length === 2) return `(Option ${leanType(rest[0])})`;
      reject(t, "inline unions: only `T | undefined` or `T | null` (declare string-literal unions as a type alias)");
    }
    case ts.SyntaxKind.VoidKeyword: return "Unit";
    case ts.SyntaxKind.TupleType:
      if (t.elements.length === 2 && t.elements.every((x) => !ts.isNamedTupleMember(x) && !ts.isOptionalTypeNode(x) && !ts.isRestTypeNode(x)))
        return `(${leanType(t.elements[0])} × ${leanType(t.elements[1])})`;
      reject(t, "tuples: pairs [A, B] only");
    case ts.SyntaxKind.TypeReference: {
      const n = t.typeName.getText();
      if ((n === "ReadonlyArray" || n === "Array") && t.typeArguments?.length === 1) return `(List ${leanType(t.typeArguments[0])})`;
      if ((n === "Map" || n === "ReadonlyMap") && t.typeArguments?.length === 2) {
        keyCheck(t.typeArguments[0]);
        return `(PDD.JsMap ${leanType(t.typeArguments[0])} ${leanType(t.typeArguments[1])})`;
      }
      if ((n === "Set" || n === "ReadonlySet") && t.typeArguments?.length === 1) {
        keyCheck(t.typeArguments[0]);
        return `(PDD.JsSet ${leanType(t.typeArguments[0])})`;
      }
      const port = ports.get(declOfNode(t.typeName));
      if (port) { if (port.external) externalModules.add(port.module); return `(${port.lean} σ)`; }
      if (n === "Promise") reject(t, "Promise only as the return type of an async function or port method");
      if (typeParams.has(n)) return id(n);
      const info = typeInfoOfSym(checker.getSymbolAtLocation(t.typeName));
      if (info) return useInfo(info);
      reject(t, `unknown type \`${n}\` (declare it as a type alias, or import it from a ts/ package)`);
    }
  }
  reject(t, `type \`${t.getText()}\` is outside the subset`);
}

const tyOf = (e) => checker.getTypeAtLocation(e);
const ABSENT = ts.TypeFlags.Undefined | ts.TypeFlags.Null;
const hasUndef = (t) => !!(t.flags & ABSENT) || (t.isUnion() && t.types.some((u) => u.flags & ABSENT));
/** Which absent value a type admits: "null", "undefined", "both" or undefined. */
const absentKind = (t) => {
  const ms = t.isUnion() ? t.types : [t];
  const n = ms.some((u) => u.flags & ts.TypeFlags.Null), u = ms.some((x) => x.flags & ts.TypeFlags.Undefined);
  return n && u ? "both" : n ? "null" : u ? "undefined" : undefined;
};
const isBig = (t) => (t.flags & ts.TypeFlags.BigIntLike) !== 0;
const isStr = (t) => (t.flags & ts.TypeFlags.StringLike) !== 0 || (t.isUnion() && t.types.every((u) => u.flags & ts.TypeFlags.StringLike));
const isBool = (t) => (t.flags & ts.TypeFlags.BooleanLike) !== 0 || (t.isUnion() && t.types.every((u) => u.flags & ts.TypeFlags.BooleanLike));
const isPrimitive = (t) => isBig(t) || isStr(t) || isBool(t);
const structsAll = () => [...types.values()].filter((i) => i.kind === "struct");
const enumsAll = () => [...types.values()].filter((i) => i.kind === "enum");

/** The declared alias (enum/struct info) of a TS type, structurally for anonymous object types. */
function infoOf(t) {
  if (!t) return undefined;
  const nn = hasUndef(t) ? checker.getNonNullableType(t) : t;
  const s = nn.aliasSymbol ?? (nn.isUnion() && nn.types[0]?.aliasSymbol);
  const i = s && typeInfoOfSym(s);
  if (i) return i;
  if (nn.flags & ts.TypeFlags.Object && !checker.isArrayType(nn)) {
    const keys = checker.getPropertiesOfType(nn).map((p) => p.name).sort().join(",");
    const hits = structsAll().filter((x) => x.fields.map(([f]) => f).sort().join(",") === keys);
    if (hits.length === 1) return hits[0];
  }
  return undefined;
}
const isEnum = (t) => infoOf(t)?.kind === "enum";
const isStruct = (t) => infoOf(t)?.kind === "struct";
const useInfo = (i) => {
  if (i.external) externalModules.add(i.module);
  else if (!own(i.decl)) usedPkgs.add(pkgOf(i.decl.getSourceFile()));
  return i.lean;
};

function typeToLean(t, at) {
  if (hasUndef(t)) return `(Option ${typeToLean(checker.getNonNullableType(t), at)})`;
  if (t.flags & ts.TypeFlags.TypeParameter) return id(t.symbol.name);
  if (isBig(t)) return "Int";
  if (isBool(t)) return "Bool";
  const i = infoOf(t);
  if (i) return useInfo(i);
  if (isStr(t)) return "String";
  if (checker.isArrayType(t)) return `(List ${typeToLean(checker.getTypeArguments(t)[0], at)})`;
  if (checker.isTupleType(t) && typeArgs(t).length === 2) return `(${typeToLean(typeArgs(t)[0], at)} × ${typeToLean(typeArgs(t)[1], at)})`;
  if (isMapT(t)) return `(PDD.JsMap ${typeToLean(typeArgs(t)[0], at)} ${typeToLean(typeArgs(t)[1], at)})`;
  if (isSetT(t)) return `(PDD.JsSet ${typeToLean(typeArgs(t)[0], at)})`;
  reject(at, `cannot express type \`${checker.typeToString(t)}\` in the subset`);
}

/** Declared (un-narrowed) type of an identifier or property access. */
function declaredType(e) {
  const n = ts.isPropertyAccessExpression(e) ? e.name : e;
  const sym = checker.getSymbolAtLocation(n);
  return sym ? checker.getTypeOfSymbol(sym) : undefined;
}

function enumFor(lit) {
  const cands = [checker.getContextualType(lit)];
  const p = lit.parent;
  if (ts.isBinaryExpression(p)) { const o = p.left === lit ? p.right : p.left; cands.push(declaredType(o), tyOf(o)); }
  if (ts.isCallExpression(p) && ts.isPropertyAccessExpression(p.expression) && p.expression.name.text === "includes")
    cands.push(checker.getTypeArguments(tyOf(p.expression.expression))[0]);
  for (const c of cands) { const i = infoOf(c); if (i?.kind === "enum") return i; }
  for (const c of cands) {   // narrowing dropped the alias: match by membership
    if (!c) continue;
    const parts = c.isUnion() ? c.types : [c];
    if (!parts.every((u) => u.isStringLiteral())) continue;
    const vals = parts.map((u) => u.value);
    const hits = enumsAll().filter((x) => vals.every((v) => x.members.includes(v)));
    if (hits.length === 1) return hits[0];
    if (hits.length > 1) reject(lit, `"${lit.text}" could belong to ${hits.map((h) => h.lean).join(" or ")}; annotate`);
  }
  return undefined;
}

// ── expressions ──────────────────────────────────────────────────────────────────────────────
// env: Map local name -> { let: bool (mutable accumulator), unwrapped: bool (Option narrowed by match) }

/** Translate `e` where a value of the contextual type is expected: T flowing into T | undefined
 *  becomes `some`. */
function exprC(e, env, expected = checker.getContextualType(e)) {
  if (isUndefExpr(e)) return expected ? `(none : ${typeToLean(expected, e)})` : "none";
  const s = expr(e, env);
  if (expected && hasUndef(expected) && !hasUndef(tyOf(e))) return `(some ${s})`;
  return s;
}
const isUndefExpr = (e) => (ts.isIdentifier(e) && e.text === "undefined") || e.kind === ts.SyntaxKind.NullKeyword;

/** `x === undefined` / `x !== undefined` on a local Option variable: [name, isUndefinedTest]. */
function undefTest(c, env) {
  c = ts.isParenthesizedExpression(c) ? c.expression : c;
  if (!ts.isBinaryExpression(c)) return undefined;
  const op = c.operatorToken.kind;
  if (op !== ts.SyntaxKind.EqualsEqualsEqualsToken && op !== ts.SyntaxKind.ExclamationEqualsEqualsToken) return undefined;
  const [x, u] = isUndefExpr(c.right) ? [c.left, c.right] : isUndefExpr(c.left) ? [c.right, c.left] : [];
  if (!u || !ts.isIdentifier(x) || !env.has(x.text) || env.get(x.text).let) return undefined;
  // `x === null` only means "absent" when x's type admits null (and likewise for undefined)
  const dt = declaredType(x), k = dt && absentKind(dt);
  const isNull = u.kind === ts.SyntaxKind.NullKeyword;
  if (k === "both") reject(c, "this value can be null or undefined (different in JS); give it one absent value");
  if (k && k !== (isNull ? "null" : "undefined")) reject(c, `\`${x.text}\` is never ${isNull ? "null" : "undefined"} (its type uses ${k})`);
  return [x.text, op === ts.SyntaxKind.EqualsEqualsEqualsToken];
}
const unwrap = (env, x) => new Map([...env, [x, { ...env.get(x), unwrapped: true }]]);

function expr(e, env) {
  switch (e.kind) {
    case ts.SyntaxKind.BigIntLiteral: return `(${e.text.slice(0, -1)} : Int)`;
    case ts.SyntaxKind.NumericLiteral:
      // a sort comparator's result: -1 / 0 / 1 (its sign is all that matters)
      if (env.get("__cmp") && (e.text === "0" || e.text === "1")) return `(${e.text} : Int)`;
      reject(e, "number literals are not in the subset; write a bigint literal like `0n`");
    case ts.SyntaxKind.TrueKeyword: return "true";
    case ts.SyntaxKind.FalseKeyword: return "false";
    case ts.SyntaxKind.NullKeyword: reject(e, "`null` is not in the subset; use `undefined` (Option)");
    case ts.SyntaxKind.StringLiteral:
    case ts.SyntaxKind.NoSubstitutionTemplateLiteral: {
      const i = enumFor(e);
      if (i) { if (!i.members.includes(e.text)) reject(e, `"${e.text}" is not a member of ${i.lean}`); return `${useInfo(i)}.${id(e.text)}`; }
      if (!/^[\x20-\x7e]*$/.test(e.text)) reject(e, "string literals must be printable ASCII");
      return JSON.stringify(e.text);
    }
    case ts.SyntaxKind.Identifier: {
      if (isUndefExpr(e)) return "none";
      const v = env.get(e.text);
      if (v) {
        const decl = declaredType(e);
        if (decl && hasUndef(decl) && !hasUndef(tyOf(e)) && !v.unwrapped)
          reject(e, `\`${e.text}\` is narrowed here in a way pdd-ts cannot follow; test it with \`if (${e.text} === undefined) return …\` or a ternary`);
        return id(e.text);
      }
      const d = declOfNode(e), f = d && funcs.get(d);
      if (f) { if (f.pkg !== pkg) usedPkgs.add(f.pkg); return f.lean; }
      reject(e, `unknown identifier \`${e.text}\``);
    }
    case ts.SyntaxKind.ParenthesizedExpression: return expr(e.expression, env);
    case ts.SyntaxKind.AwaitExpression: {
      if (!env.get("__do")) reject(e, "await only inside async functions (not in callbacks)");
      if (!ts.isCallExpression(e.expression)) reject(e, "await only a port method or effectful function call");
      return `(← ${expr(e.expression, env)})`;
    }
    case ts.SyntaxKind.PrefixUnaryExpression: {
      if (env.get("__cmp") && e.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(e.operand) && e.operand.text === "1") return "(-1 : Int)";
      const a = expr(e.operand, env);
      if (e.operator === ts.SyntaxKind.ExclamationToken) return `(!${a})`;
      if (e.operator === ts.SyntaxKind.MinusToken && isBig(tyOf(e.operand))) return `(-${a})`;
      reject(e, "unsupported prefix operator");
    }
    case ts.SyntaxKind.BinaryExpression: return binary(e, env);
    case ts.SyntaxKind.ConditionalExpression: {
      const u = undefTest(e.condition, env);
      if (u) {
        const [x, isUndef] = u;
        const [noneB, someB] = isUndef ? [e.whenTrue, e.whenFalse] : [e.whenFalse, e.whenTrue];
        // branches take the conditional's own type: a plain value next to an optional one becomes `some`
        const ty = checker.getContextualType(e) ?? tyOf(e);
        return `(match ${id(x)} with | none => ${exprC(noneB, env, ty)} | some ${id(x)} => ${exprC(someB, unwrap(env, x), ty)})`;
      }
      const ty = checker.getContextualType(e) ?? tyOf(e);
      return `(if ${expr(e.condition, env)} then ${exprC(e.whenTrue, env, ty)} else ${exprC(e.whenFalse, env, ty)})`;
    }
    case ts.SyntaxKind.PropertyAccessExpression: {
      if (e.questionDotToken) {
        // x?.f on an optional struct: Option.map (or bind, when the field is optional itself)
        const xt = tyOf(e.expression);
        if (!hasUndef(xt) || !isStruct(checker.getNonNullableType(xt)) || ts.isPropertyAccessExpression(e.parent) && e.parent.expression === e)
          reject(e, "optional chaining: one level, `x?.field` on an optional record");
        const ft = declaredType(e);
        const fn = `(fun __o => __o.${id(e.name.text)})`;
        return ft && hasUndef(ft) ? `(Option.bind ${expr(e.expression, env)} ${fn})` : `(Option.map ${fn} ${expr(e.expression, env)})`;
      }
      if (e.name.text === "length") reject(e, "`.length` is a number; count with reduce over bigint");
      if (!isStruct(tyOf(e.expression)) || hasUndef(tyOf(e.expression))) reject(e, "field access on a non-struct (or possibly undefined) value");
      const dt = declaredType(e);
      if (dt && hasUndef(dt) && !hasUndef(tyOf(e)))
        reject(e, `\`${e.getText()}\` is narrowed here, which pdd-ts cannot follow for fields; bind it first: \`const v = ${e.getText()}; if (v === undefined) return …\``);
      return `${expr(e.expression, env)}.${id(e.name.text)}`;
    }
    case ts.SyntaxKind.CallExpression: return call(e, env);
    case ts.SyntaxKind.NewExpression: {
      const c = e.expression.getText(), a = e.arguments ?? [], t = tyOf(e);
      if ((c === "Map" || c === "Set") && a.length <= 1) {
        const lib = c === "Map" ? "PDD.JsMap" : "PDD.JsSet";
        return a.length ? `(${lib}.ofList ${iterList(a[0], env)} : ${typeToLean(t, e)})` : `(${lib}.empty : ${typeToLean(t, e)})`;
      }
      reject(e, "`new` only for Map and Set");
    }
    case ts.SyntaxKind.ObjectLiteralExpression: return objectLit(e, env);
    case ts.SyntaxKind.TemplateExpression: {
      const lit = (t) => { if (!/^[\x20-\x7e]*$/.test(t)) reject(e, "string literals must be printable ASCII"); return JSON.stringify(t); };
      const parts = [lit(e.head.text)];
      for (const sp of e.templateSpans) {
        const t = tyOf(sp.expression);
        if (isBig(t)) parts.push(`(PDD.Str.ofInt ${expr(sp.expression, env)})`);
        else if (isStr(t) && !isEnum(t)) parts.push(expr(sp.expression, env));
        else reject(sp.expression, "template literals may interpolate bigint and string values only");
        parts.push(lit(sp.literal.text));
      }
      return `(${parts.filter((x) => x !== '""').join(" ++ ") || '""'})`;
    }
    case ts.SyntaxKind.ArrayLiteralExpression: {
      // a pair [a, b] where the type is a 2-tuple (Map entries)
      const tt = checker.getContextualType(e) ?? tyOf(e);
      if (tt && checker.isTupleType(tt) && e.elements.length === 2 && !e.elements.some(ts.isSpreadElement))
        return `(${exprC(e.elements[0], env, typeArgs(tt)[0])}, ${exprC(e.elements[1], env, typeArgs(tt)[1])})`;
      const parts = []; let cur = [];
      for (const el of e.elements) {
        if (ts.isSpreadElement(el)) { if (cur.length) parts.push(`[${cur.join(", ")}]`); cur = []; parts.push(iterList(el.expression, env)); }
        else cur.push(exprC(el, env));
      }
      if (cur.length || !parts.length) parts.push(`[${cur.join(", ")}]`);
      // the declared (contextual) type, not the widened literal type (["a", "b"] would be string[])
      const ctx = checker.getContextualType(e);
      const at = ctx && checker.isArrayType(hasUndef(ctx) ? checker.getNonNullableType(ctx) : ctx) ? checker.getNonNullableType(ctx) : tyOf(e);
      return `(${parts.join(" ++ ")} : ${typeToLean(at, e)})`;
    }
  }
  reject(e, `expression \`${e.getText().slice(0, 40)}\` is outside the subset`);
}

// division: the divisor must be visibly nonzero
const isNonzeroLit = (b) => (ts.isBigIntLiteral(b) && b.text !== "0n") ||
  (ts.isPrefixUnaryExpression(b) && b.operator === ts.SyntaxKind.MinusToken && isNonzeroLit(b.operand)) ||
  (ts.isParenthesizedExpression(b) && isNonzeroLit(b.expression));
/** The variable at the root of `b` (an identifier or a field path), if any. */
function rootVar(b) {
  if (ts.isParenthesizedExpression(b) || ts.isPropertyAccessExpression(b)) return rootVar(b.expression);
  return ts.isIdentifier(b) ? b : undefined;
}
/** Is `b`'s value at the division the value it had at the guard (position `guardPos`)? Params and
 *  consts always; a `let` only if nothing assigns to it anywhere after the guard in its function
 *  (conservative: also rejects a loop that reassigns it after the guard). */
function stableSince(b, guardPos) {
  const v = rootVar(b);
  if (!v) return false;
  const d = declOfNode(v);
  if (!d) return false;
  if (ts.isParameter(d) || (ts.isVariableDeclaration(d) && (d.parent.flags & ts.NodeFlags.Const) !== 0)) return true;
  if (!(ts.isVariableDeclaration(d) && (d.parent.flags & ts.NodeFlags.Let))) return false;
  let fn = d; while (fn && !ts.isFunctionLike(fn)) fn = fn.parent;
  let ok = true;
  const visit = (n) => {
    if (ts.isBinaryExpression(n) && isAssignOp(n.operatorToken.kind) && ts.isIdentifier(n.left) && n.left.text === v.text && n.getStart() > guardPos) ok = false;
    ts.forEachChild(n, visit);
  };
  if (fn) visit(fn);
  return ok;
}
const isZero = (n) => ts.isBigIntLiteral(n) && n.text === "0n";
/** Does `cond` evaluating to `pol` imply key ≠ 0? */
function impliesNonzero(cond, key, pol) {
  cond = ts.isParenthesizedExpression(cond) ? cond.expression : cond;
  if (ts.isPrefixUnaryExpression(cond) && cond.operator === ts.SyntaxKind.ExclamationToken) return impliesNonzero(cond.operand, key, !pol);
  if (!ts.isBinaryExpression(cond)) return false;
  const k = cond.operatorToken.kind, K = ts.SyntaxKind;
  if (k === K.AmpersandAmpersandToken) return pol && (impliesNonzero(cond.left, key, true) || impliesNonzero(cond.right, key, true));
  if (k === K.BarBarToken) return !pol && (impliesNonzero(cond.left, key, false) || impliesNonzero(cond.right, key, false));
  let [l, r, op] = [cond.left, cond.right, k];
  if (isZero(l) && r.getText() === key) {   // 0n < b  ≡  b > 0n
    const flip = { [K.LessThanToken]: K.GreaterThanToken, [K.GreaterThanToken]: K.LessThanToken, [K.LessThanEqualsToken]: K.GreaterThanEqualsToken, [K.GreaterThanEqualsToken]: K.LessThanEqualsToken };
    [l, r, op] = [r, l, flip[k] ?? k];
  }
  if (!(l.getText() === key && isZero(r))) return false;
  const whenTrue = [K.ExclamationEqualsEqualsToken, K.GreaterThanToken, K.LessThanToken];
  const whenFalse = [K.EqualsEqualsEqualsToken, K.LessThanEqualsToken, K.GreaterThanEqualsToken];
  return pol ? whenTrue.includes(op) : whenFalse.includes(op);
}
function divisorNonzero(b) {
  if (isNonzeroLit(b)) return true;
  const key = b.getText();
  const ok = (c, pol) => impliesNonzero(c, key, pol) && stableSince(b, c.getStart());
  for (let n = b; n.parent; n = n.parent) {
    const p = n.parent;
    if (ts.isIfStatement(p) || ts.isConditionalExpression(p)) {
      const [c, th, el] = ts.isIfStatement(p) ? [p.expression, p.thenStatement, p.elseStatement] : [p.condition, p.whenTrue, p.whenFalse];
      if (n === th && ok(c, true)) return true;
      if (n === el && ok(c, false)) return true;
    }
    if (ts.isBinaryExpression(p) && n === p.right) {
      if (p.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken && ok(p.left, true)) return true;
      if (p.operatorToken.kind === ts.SyntaxKind.BarBarToken && ok(p.left, false)) return true;
    }
    if (ts.isBlock(p)) for (const s of p.statements) {
      if (s === n) break;
      if (ts.isIfStatement(s) && !s.elseStatement && returns(s.thenStatement) && ok(s.expression, false)) return true;
    }
  }
  return false;
}

/** Something iterable as a Lean list: an array, a Map (its entries), a Set, or keys()/values()/entries(). */
function iterList(x, env) {
  const t = tyOf(x);
  if (isMapT(t)) return `${expr(x, env)}.entries`;
  if (isSetT(t)) return `${expr(x, env)}.elems`;
  if (checker.isArrayType(t) || checker.isTupleType(t) || /Iterator$/.test(t?.symbol?.name ?? "")) return expr(x, env);
  reject(x, "iterate arrays, Maps, Sets, or their keys()/values()/entries()");
}

/** `xs.length` compared with the literal 0 (left side) on an array: the list, else undefined. */
function lengthVsZero(e, env) {
  const l = e.left, r = e.right;
  if (ts.isPropertyAccessExpression(l) && l.name.text === "length" && !l.questionDotToken && checker.isArrayType(tyOf(l.expression))
      && ts.isNumericLiteral(r) && r.text === "0") return expr(l.expression, env);
  if (ts.isPropertyAccessExpression(l) && l.name.text === "size" && (isMapT(tyOf(l.expression)) || isSetT(tyOf(l.expression)))
      && ts.isNumericLiteral(r) && r.text === "0") return iterList(l.expression, env);
  return undefined;
}

/** A sort comparator (a, b) => -1 | 0 | 1 as an Int-valued Lean function. */
function comparator(f, env) {
  const envC = new Map(env); envC.set("__cmp", true);
  return lambda(f, 2, envC);
}
const sortBy = (xs, f, env) => `(List.mergeSort ${xs} (fun __a __b => decide (${comparator(f, env)} __a __b ≤ 0)))`;

function binary(e, env) {
  const op = e.operatorToken.kind, L = () => expr(e.left, env), R = () => expr(e.right, env);
  const lt = tyOf(e.left), K = ts.SyntaxKind;
  switch (op) {
    case K.PlusToken:
      if (isBig(lt)) return `(${L()} + ${R()})`;
      if (isStr(lt) && isStr(tyOf(e.right))) return `(${L()} ++ ${R()})`;
      reject(e, "`+` only on bigint or string");
    case K.MinusToken: if (isBig(lt)) return `(${L()} - ${R()})`; break;
    case K.AsteriskToken: if (isBig(lt)) return `(${L()} * ${R()})`; break;
    case K.SlashToken: case K.PercentToken:
      if (!isBig(lt)) break;
      if (!divisorNonzero(e.right))
        reject(e, `division by \`${e.right.getText()}\`, which is not visibly nonzero (JS throws on 0n): guard it, e.g. \`if (${e.right.getText()} === 0n) return …\``);
      return op === K.SlashToken ? `(Int.tdiv ${L()} ${R()})` : `(Int.tmod ${L()} ${R()})`;
    case K.LessThanToken: return `(decide (${L()} < ${R()}))`;
    case K.LessThanEqualsToken: return `(decide (${L()} ≤ ${R()}))`;
    case K.GreaterThanToken: {
      const lz = lengthVsZero(e, env);
      if (lz) return `(!(List.isEmpty ${lz}))`;
      return `(decide (${L()} > ${R()}))`;
    }
    case K.GreaterThanEqualsToken: return `(decide (${L()} ≥ ${R()}))`;
    case K.EqualsEqualsEqualsToken: case K.ExclamationEqualsEqualsToken: {
      const lz = lengthVsZero(e, env);
      if (lz) return op === K.EqualsEqualsEqualsToken ? `(List.isEmpty ${lz})` : `(!(List.isEmpty ${lz}))`;
      const u = undefTest(e, env);
      if (u || isUndefExpr(e.left) || isUndefExpr(e.right)) {
        const [x, ue] = isUndefExpr(e.right) ? [e.left, e.right] : [e.right, e.left];
        // `=== null` tests absence only when the type's absent value is null (likewise undefined):
        // a `T | undefined` value is never `=== null` in JS
        const k = absentKind(declaredType(x) ?? tyOf(x)), isNull = ue.kind === ts.SyntaxKind.NullKeyword;
        if (k === "both") reject(e, "this value can be null or undefined (different in JS); give it one absent value");
        if (!k || k !== (isNull ? "null" : "undefined")) reject(e, `this value is never ${isNull ? "null" : "undefined"}${k ? ` (its type uses ${k})` : ""}`);
        return op === K.EqualsEqualsEqualsToken ? `(Option.isNone ${expr(x, env)})` : `(Option.isSome ${expr(x, env)})`;
      }
      const base = hasUndef(lt) ? checker.getNonNullableType(lt) : lt;
      if (!(isPrimitive(base) || isEnum(base))) reject(e, "`===` on objects/arrays compares references in JS; compare fields instead");
      const [l, r] = hasUndef(lt) || hasUndef(tyOf(e.right)) ? [exprC(e.left, env, lt.flags ? checker.getUnionType([lt, checker.getUndefinedType()]) : lt), exprC(e.right, env, checker.getUnionType([tyOf(e.right), checker.getUndefinedType()]))] : [L(), R()];
      return op === K.EqualsEqualsEqualsToken ? `(${l} == ${r})` : `(${l} != ${r})`;
    }
    case K.AmpersandAmpersandToken: return `(${L()} && ${R()})`;
    case K.BarBarToken: return `(${L()} || ${R()})`;
    case K.QuestionQuestionToken: return `(Option.getD ${L()} ${R()})`;
    case K.EqualsEqualsToken: case K.ExclamationEqualsToken:
      reject(e, "loose equality (==) is not in the subset; use ===");
  }
  reject(e, `operator \`${e.operatorToken.getText()}\` is outside the subset`);
}

function lambda(f, arity, env) {
  if (!ts.isArrowFunction(f) && !ts.isFunctionExpression(f)) reject(f, "callback must be an arrow function");
  // JS ignores extra arguments: a callback may take fewer parameters than are passed (unused → `_`)
  if (f.parameters.length > arity) reject(f, `callback must take at most ${arity} parameter(s)`);
  const binds = [];
  const ps = f.parameters.map((p) => {
    if (ts.isIdentifier(p.name)) return p.name.text;
    const tmp = `__p${freshN++}`;
    for (const [local, field] of bindingFields(p.name)) binds.push(`let ${id(local)} := ${tmp}.${id(field)}; `);
    return tmp;
  });
  const unused = Array.from({ length: arity - ps.length }, () => "_");
  const env2 = new Map(env);
  env2.delete("__do");
  for (const p of ps) env2.set(p, { let: false, unwrapped: false });
  for (const p of f.parameters) if (!ts.isIdentifier(p.name)) for (const [local] of bindingFields(p.name)) env2.set(local, { let: false, unwrapped: false });
  const lets = binds.filter((b) => b).join("");
  const body0 = ts.isBlock(f.body) ? block([...f.body.statements], 0, env2) : exprC(f.body, env2);
  const body = lets ? `(${lets}${body0})` : body0;
  return `(fun ${[...ps.map(id), ...unused].join(" ")} => ${body})`;
}

function call(e, env) {
  if (ts.isPropertyAccessExpression(e.expression) && e.expression.name.text === "test") {
    // regex.test(s): a literal, or a top-level `const X = /…/`
    const recv = e.expression.expression;
    let lit = ts.isRegularExpressionLiteral(recv) ? recv : undefined;
    if (!lit && ts.isIdentifier(recv)) lit = regexConsts.get(declOfNode(recv));
    if (lit) {
      if (e.arguments.length !== 1 || !isStr(tyOf(e.arguments[0]))) reject(e, "regex.test takes one string");
      let p;
      try { p = parseRegex(lit.text); } catch (err) { if (err instanceof RegexReject) reject(lit, `regex outside the subset: ${err.message}`); throw err; }
      return `(PDD.Regex.test ${reToLean(p.re)} ${p.anchorStart} ${p.anchorEnd} ${expr(e.arguments[0], env)})`;
    }
  }
  // a port method: p.m(args) is an action (M σ R)
  if (ts.isPropertyAccessExpression(e.expression)) {
    const port = portOfType(tyOf(e.expression.expression));
    if (port) {
      const m = port.methods.find((x) => x.name === e.expression.name.text);
      if (!m) reject(e, "unknown port method");
      return effCall(e, `(${expr(e.expression.expression, env)}.${id(m.name)} ${e.arguments.map((x) => exprC(x, env)).join(" ")})`, m.async, env);
    }
  }
  if (ts.isPropertyAccessExpression(e.expression)) {
    const recv = e.expression.expression, m = e.expression.name.text, rt = tyOf(recv);
    if (isBig(rt) && m === "toString" && e.arguments.length === 0) return `(PDD.Str.ofInt ${expr(recv, env)})`;
    if (isStr(rt) && !hasUndef(rt)) return strMethod(e, m, recv, env);
    if (ts.isIdentifier(recv) && recv.text === "Array" && m === "from" && e.arguments.length === 1) return iterList(e.arguments[0], env);
    if (isMapT(rt) || isSetT(rt)) {
      const lib = isMapT(rt) ? "PDD.JsMap" : "PDD.JsSet", x = expr(recv, env), a = e.arguments;
      if (isMapT(rt) && m === "get" && a.length === 1) return `(PDD.JsMap.get? ${x} ${expr(a[0], env)})`;
      if (m === "has" && a.length === 1) return `(${lib}.has ${x} ${expr(a[0], env)})`;
      if (isMapT(rt) && m === "keys" && !a.length) return `${x}.keys`;
      if (isMapT(rt) && m === "values" && !a.length) return `${x}.values`;
      if (isMapT(rt) && m === "entries" && !a.length) return `${x}.entries`;
      if (isSetT(rt) && (m === "values" || m === "keys") && !a.length) return `${x}.elems`;
      if (["set", "add", "delete", "clear"].includes(m)) reject(e, `\`${m}\` changes the ${isMapT(rt) ? "Map" : "Set"}: only as a statement on a local variable`);
      reject(e, `${isMapT(rt) ? "Map" : "Set"} method \`${m}\` is outside the subset`);
    }
    if (!checker.isArrayType(rt)) reject(e, `method \`${m}\` on a non-array value`);
    const xs = expr(recv, env), a = e.arguments;
    switch (m) {
      case "map": if (a.length === 1) return `(List.map ${lambda(a[0], 1, env)} ${xs})`; break;
      case "filter": if (a.length === 1) return `(List.filter ${lambda(a[0], 1, env)} ${xs})`; break;
      case "flatMap": {
        // only when the callback returns an array: then JS flatMap is exactly List.flatMap
        if (a.length !== 1) break;
        const sig = checker.getSignaturesOfType(checker.getTypeAtLocation(a[0]), ts.SignatureKind.Call)[0];
        if (!sig || !checker.isArrayType(sig.getReturnType())) reject(a[0], "flatMap's callback must return an array");
        return `(List.flatMap ${lambda(a[0], 1, env)} ${xs})`;
      }
      case "toSorted": if (a.length === 1) return sortBy(xs, a[0], env); break;
      case "sort":
        // [...xs].sort(cmp) sorts a fresh copy: pure (JS sort is stable, like List.mergeSort)
        if (a.length === 1 && ts.isArrayLiteralExpression(recv) && recv.elements.length === 1 && ts.isSpreadElement(recv.elements[0]))
          return sortBy(expr(recv.elements[0].expression, env), a[0], env);
        reject(e, "sort in place only as a statement on a local array, or sort a copy: `[...xs].sort(cmp)` / `xs.toSorted(cmp)`");
      case "some": if (a.length === 1) return `(List.any ${xs} ${lambda(a[0], 1, env)})`; break;
      case "every": if (a.length === 1) return `(List.all ${xs} ${lambda(a[0], 1, env)})`; break;
      case "find": if (a.length === 1) return `(List.find? ${lambda(a[0], 1, env)} ${xs})`; break;
      case "reduce":
        if (a.length === 2) return `(List.foldl ${lambda(a[0], 2, env)} ${exprC(a[1], env)} ${xs})`;
        reject(e, "reduce without an initial value throws on []; pass one");
      case "includes": {
        const el = checker.getTypeArguments(rt)[0];
        if (a.length === 1 && (isPrimitive(el) || isEnum(el))) return `(List.contains ${xs} ${expr(a[0], env)})`;
        break;
      }
    }
    reject(e, `array method \`${m}\` (with these arguments) is outside the subset`);
  }
  if (ts.isIdentifier(e.expression) && e.expression.text === "BigInt" && e.arguments.length === 1) {
    const x = e.arguments[0];
    if (ts.isPropertyAccessExpression(x) && x.name.text === "length" && !x.questionDotToken && checker.isArrayType(tyOf(x.expression)))
      return `(Int.ofNat (List.length ${expr(x.expression, env)}))`;
    if (ts.isPropertyAccessExpression(x) && x.name.text === "size" && (isMapT(tyOf(x.expression)) || isSetT(tyOf(x.expression))))
      return `(Int.ofNat (List.length ${iterList(x.expression, env)}))`;
    reject(e, "BigInt(…) only of an array's length or a Map/Set's size");
  }
  if (ts.isIdentifier(e.expression) && e.expression.text === "String" && e.arguments.length === 1) {
    const t = tyOf(e.arguments[0]);
    if (isBig(t)) return `(PDD.Str.ofInt ${expr(e.arguments[0], env)})`;
    if (isStr(t)) return expr(e.arguments[0], env);
    reject(e, "String(x) only for bigint or string");
  }
  const d = ts.isIdentifier(e.expression) && declOfNode(e.expression), f = d && funcs.get(d);
  if (f) {
    if (f.decl.parameters.length !== e.arguments.length) reject(e, "optional/rest arguments are not in the subset");
    if (f.pkg !== pkg) usedPkgs.add(f.pkg);
    const app = `(${f.lean} ${e.arguments.map((x) => exprC(x, env)).join(" ")})`;
    if (isEffFn(f.decl)) return effCall(e, app, isAsync(f.decl), env);
    return app;
  }
  reject(e, "only calls to subset functions (this package or an imported ts/ package) and array methods");
}

/** String prelude (PDD.Str): JavaScript semantics. Index arguments must be integer literals. */
const isAsync = (d) => !!d.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword);
function portOfType(t) {
  const sym = t && (t.aliasSymbol ?? t.getSymbol?.());
  const d = sym?.declarations?.[0];
  return d && ports.get(d);
}
/** Effectful: async, or takes a port. Its Lean form is `{σ} → … → PDD.Eff.M σ R`. */
function isEffFn(d) {
  return isAsync(d) || d.parameters.some((p) => p.type && ts.isTypeReferenceNode(p.type) && ports.get(declOfNode(p.type.typeName)));
}
/** An action used in an expression: awaited (async) or bound implicitly (sync effectful). */
function effCall(e, action, isAsyncCall, env) {
  if (!env.get("__do")) reject(e, "effectful calls only inside effectful (async / port-taking) functions");
  if (ts.isAwaitExpression(e.parent)) return action; // the await adds the ←
  if (isAsyncCall) reject(e, "an async call must be awaited");
  return `(← ${action})`;
}

function strMethod(e, m, recv, env) {
  const s = expr(recv, env), a = e.arguments;
  const nat = (x) => {
    if (!ts.isNumericLiteral(x) || !/^\d+$/.test(x.text)) reject(x, "string index arguments must be non-negative integer literals");
    return x.text;
  };
  const str = (x) => { if (!isStr(tyOf(x))) reject(x, "a string argument is expected"); return expr(x, env); };
  switch (m) {
    case "trim": if (!a.length) return `(PDD.Str.trim ${s})`; break;
    case "toLowerCase": case "toUpperCase": if (!a.length) return `(PDD.Str.${m} ${s})`; break;
    case "startsWith": case "endsWith": case "includes": if (a.length === 1) return `(PDD.Str.${m} ${s} ${str(a[0])})`; break;
    case "slice":
      if (a.length === 1) return `(PDD.Str.slice ${s} ${nat(a[0])})`;
      if (a.length === 2) return `(PDD.Str.slice ${s} ${nat(a[0])} (some ${nat(a[1])}))`;
      break;
    case "padStart": if (a.length === 2) return `(PDD.Str.padStart ${s} ${nat(a[0])} ${str(a[1])})`; break;
    case "split":
      if (a.length === 1 && ts.isStringLiteral(a[0]) && a[0].text !== "") return `(PDD.Str.split ${s} ${JSON.stringify(a[0].text)})`;
      break;
    case "toString": if (!a.length) return s; break;
  }
  reject(e, `string method \`${m}\` (with these arguments) is outside the subset`);
}

function objectLit(e, env) {
  let i = infoOf(checker.getContextualType(e)) ?? infoOf(tyOf(e));
  if (i?.kind !== "struct") {
    const sp = e.properties[0];
    if (sp && ts.isSpreadAssignment(sp)) i = infoOf(tyOf(sp.expression));
    else {
      const keys = e.properties.map((p) => p.name?.getText()).sort().join(",");
      const hits = structsAll().filter((x) => x.fields.map(([f]) => f).sort().join(",") === keys);
      if (hits.length > 1) reject(e, `object literal matches several structs (${hits.map((h) => h.lean).join(", ")}); annotate`);
      i = hits[0];
    }
  }
  if (i?.kind !== "struct") reject(e, "object literals need a declared struct type (annotate the return type / const)");
  const fields = new Map(i.fields);
  let base = null; const given = new Map();
  e.properties.forEach((p, k) => {
    if (ts.isSpreadAssignment(p)) { if (k !== 0) reject(p, "spread must come first: {...o, f: v}"); base = expr(p.expression, env); return; }
    const name = p.name?.getText();
    if (!fields.has(name)) reject(p, `${i.lean} has no field ${name}`);
    const expected = checker.getTypeFromTypeNode(fields.get(name));
    if (ts.isPropertyAssignment(p)) given.set(name, exprC(p.initializer, env, expected));
    else if (ts.isShorthandPropertyAssignment(p)) given.set(name, exprC(p.name, env, expected));
    else reject(p, "only plain properties and a leading spread");
  });
  if (!base) for (const f of fields.keys()) if (!given.has(f)) reject(e, `missing field ${f} of ${i.lean}`);
  const body = [...given].map(([k, v]) => `${id(k)} := ${v}`).join(", ");
  const T = useInfo(i);
  return base ? `({ ${base} with ${body} } : ${T})` : `({ ${body} } : ${T})`;
}

// ── statements ───────────────────────────────────────────────────────────────────────────────
const returns = (s) => ts.isReturnStatement(s) || (ts.isBlock(s) && s.statements.length > 0 && returns(s.statements.at(-1))) ||
  (ts.isIfStatement(s) && !!s.elseStatement && returns(s.thenStatement) && returns(s.elseStatement));
const stmts = (s) => (ts.isBlock(s) ? [...s.statements] : [s]);
const containsReturn = (n) => { let r = false; const v = (x) => { if (ts.isFunctionLike(x)) return; if (ts.isReturnStatement(x)) r = true; else ts.forEachChild(x, v); }; ts.forEachChild(n, v); return r || ts.isReturnStatement(n); };

/** Accumulators (let variables) assigned anywhere in these statements. */
function assigned(ss, env) {
  const out = new Set();
  const v = (n) => {
    if (ts.isFunctionLike(n)) return;
    if (ts.isBinaryExpression(n) && ts.isIdentifier(n.left) && isAssignOp(n.operatorToken.kind)) {
      if (!env.get(n.left.text)?.let) reject(n, `assignment to \`${n.left.text}\`, which is not a \`let\` accumulator`);
      out.add(n.left.text);
    }
    ts.forEachChild(n, v);
  };
  ss.forEach(v);
  return [...out];
}
const isAssignOp = (k) => [ts.SyntaxKind.EqualsToken, ts.SyntaxKind.PlusEqualsToken, ts.SyntaxKind.MinusEqualsToken, ts.SyntaxKind.AsteriskEqualsToken].includes(k);
const tuple = (xs) => (xs.length === 1 ? id(xs[0]) : `(${xs.map(id).join(", ")})`);

/** Straight-line update statements (const, assignment, assigning if, for-of) ending in `tail`. */
function update(ss, i, env, tail) {
  if (i >= ss.length) return tail(env);
  const s = ss[i];
  if (ts.isVariableStatement(s)) return declare(s, env, (env2) => update(ss, i + 1, env2, tail));
  if (ts.isExpressionStatement(s) && ts.isBinaryExpression(s.expression) && isAssignOp(s.expression.operatorToken.kind)) {
    const a = s.expression, x = a.left;
    if (!ts.isIdentifier(x) || !env.get(x.text)?.let) reject(a, "only `let` accumulators can be assigned");
    const rhs = exprC(a.right, env, declaredType(x));
    const op = { [ts.SyntaxKind.PlusEqualsToken]: "+", [ts.SyntaxKind.MinusEqualsToken]: "-", [ts.SyntaxKind.AsteriskEqualsToken]: "*" }[a.operatorToken.kind];
    if (op && !isBig(tyOf(x))) reject(a, `\`${a.operatorToken.getText()}\` only on bigint`);
    const val = op ? `(${id(x.text)} ${op} ${rhs})` : rhs;
    return `(let ${id(x.text)} := ${val}; ${update(ss, i + 1, env, tail)})`;
  }
  if (ts.isIfStatement(s) && !containsReturn(s)) {
    const accs = assigned([s], env);
    if (!accs.length) reject(s, "an `if` without return must update a `let` accumulator");
    const th = update(stmts(s.thenStatement), 0, env, () => tuple(accs));
    const el = s.elseStatement ? update(stmts(s.elseStatement), 0, env, () => tuple(accs)) : tuple(accs);
    const pat = accs.length === 1 ? id(accs[0]) : `⟨${accs.map(id).join(", ")}⟩`;
    return `(let ${pat} := (if ${expr(s.expression, env)} then ${th} else ${el}); ${update(ss, i + 1, env, tail)})`;
  }
  if (ts.isForOfStatement(s)) {
    if (s.awaitModifier) reject(s, "for await is not in the subset");
    const dl = s.initializer;
    if (!ts.isVariableDeclarationList(dl) || !(dl.flags & ts.NodeFlags.Const) || dl.declarations.length !== 1 || !ts.isIdentifier(dl.declarations[0].name))
      reject(s, "loops must be `for (const x of xs)`");
    if (!checker.isArrayType(tyOf(s.expression))) reject(s.expression, "for…of over a non-array");
    if (containsReturn(s.statement)) reject(s, "no return inside loops (accumulate, then return after the loop)");
    const v = (n) => { if (ts.isBreakStatement(n) || ts.isContinueStatement(n)) reject(n, "break/continue are not in the subset"); ts.forEachChild(n, v); }; v(s.statement);
    const x = dl.declarations[0].name.text, accs = assigned([s.statement], env);
    if (!accs.length) reject(s, "the loop must update a `let` accumulator");
    const envB = new Map(env); envB.set(x, { let: false, unwrapped: false });
    const body = update(stmts(s.statement), 0, envB, () => tuple(accs));
    const pat = accs.length === 1 ? id(accs[0]) : `⟨${accs.map(id).join(", ")}⟩`;
    const lam = accs.length === 1 ? `(fun ${id(accs[0])} ${id(x)} => ${body})` : `(fun (${accs.map(id).join(", ")}) ${id(x)} => ${body})`;
    return `(let ${pat} := List.foldl ${lam} ${tuple(accs)} ${expr(s.expression, env)}; ${update(ss, i + 1, env, tail)})`;
  }
  return null;   // not an update statement
}

/** `{ a, b: c }` → [[local, field], …] (no defaults, rest or nesting). */
let freshN = 0;
function bindingFields(pat) {
  if (!ts.isObjectBindingPattern(pat)) reject(pat, "only object destructuring `{ a, b: c }` is in the subset");
  return pat.elements.map((el) => {
    if (el.dotDotDotToken || el.initializer || !ts.isIdentifier(el.name)) reject(el, "destructuring without defaults, rest or nesting");
    const field = el.propertyName ? (ts.isIdentifier(el.propertyName) ? el.propertyName.text : reject(el, "plain field names only")) : el.name.text;
    return [el.name.text, field];
  });
}

function declare(s, env, k) {
  const isConst = (s.declarationList.flags & ts.NodeFlags.Const) !== 0, isLet = (s.declarationList.flags & ts.NodeFlags.Let) !== 0;
  if (!isConst && !isLet) reject(s, "`var` is not in the subset");
  let acc = "", env2 = new Map(env);
  for (const d of s.declarationList.declarations) {
    if (ts.isObjectBindingPattern(d.name) && d.initializer && !isLet) {
      if (!isStruct(tyOf(d.initializer)) || hasUndef(tyOf(d.initializer))) reject(d, "destructure a record value");
      const tmp = `__d${freshN++}`;
      acc += `let ${tmp} := ${expr(d.initializer, env2)}; `;
      for (const [local, field] of bindingFields(d.name)) { acc += `let ${id(local)} := ${tmp}.${id(field)}; `; env2.set(local, { let: false, unwrapped: false }); }
      continue;
    }
    if (!ts.isIdentifier(d.name) || !d.initializer) reject(d, "declarations need a name and an initializer");
    const expected = d.type ? checker.getTypeFromTypeNode(d.type) : (isLet ? tyOf(d.name) : undefined);
    const ty = d.type ? ` : ${leanType(d.type)}` : isLet ? ` : ${typeToLean(tyOf(d.name), d)}` : "";
    acc += `let ${id(d.name.text)}${ty} := ${exprC(d.initializer, env2, expected)}; `;
    env2.set(d.name.text, { let: isLet, unwrapped: false });
  }
  return `(${acc}${k(env2)})`;
}

function block(ss, i, env) {
  if (i >= ss.length) reject(ss[ss.length - 1] ?? ss, "function can fall off the end without returning");
  const s = ss[i];
  if (ts.isReturnStatement(s)) {
    if (!s.expression) reject(s, "return needs a value");
    if (i !== ss.length - 1) reject(ss[i + 1], "unreachable code after return");
    return exprC(s.expression, env);
  }
  if (ts.isVariableStatement(s)) return declare(s, env, (env2) => block(ss, i + 1, env2));
  if (ts.isIfStatement(s) && containsReturn(s)) {
    if (!returns(s.thenStatement)) reject(s, "an `if` that returns must return in its then-branch");
    if (s.elseStatement && !returns(s.elseStatement)) reject(s.elseStatement, "the else-branch must return too");
    if (s.elseStatement && i !== ss.length - 1) reject(ss[i + 1], "unreachable code after if/else that returns");
    const restOf = (env2) => (s.elseStatement ? block(stmts(s.elseStatement), 0, env2) : block(ss, i + 1, env2));
    const u = undefTest(s.expression, env);
    if (u) {
      const [x, isUndef] = u;
      if (isUndef) return `(match ${id(x)} with | none => ${block(stmts(s.thenStatement), 0, env)} | some ${id(x)} => ${restOf(unwrap(env, x))})`;
      return `(match ${id(x)} with | some ${id(x)} => ${block(stmts(s.thenStatement), 0, unwrap(env, x))} | none => ${restOf(env)})`;
    }
    return `(if ${expr(s.expression, env)} then ${block(stmts(s.thenStatement), 0, env)} else ${restOf(env)})`;
  }
  const u = update(ss, i, env, (env2) => block(ss, ss.length, env2));
  if (u !== null) {
    // `update` consumed the remaining statements up to the end; re-run it with a tail that
    // continues the block at the first statement it does not handle (a return / returning if)
    let j = i;
    while (j < ss.length && !ts.isReturnStatement(ss[j]) && !(ts.isIfStatement(ss[j]) && containsReturn(ss[j]))) j++;
    return update(ss.slice(0, j), i, env, (env2) => block(ss, j, env2));
  }
  reject(s, `statement kind ${ts.SyntaxKind[s.kind]} is outside the subset (no while/break/throw/mutation outside let accumulators)`);
}

// ── effectful bodies: Lean do-notation (layout: one statement per line, indented) ───────────
function doBlock(ss, env, ind, isUnit) {
  const L = [];
  const pad = " ".repeat(ind);
  const env2 = new Map(env);
  const nested = (body, envN) => { const b = doBlock(stmts(body), envN, ind + 2, isUnit); return b.length ? b : [" ".repeat(ind + 2) + "pure ()"]; };
  for (let i = 0; i < ss.length; i++) {
    const s = ss[i];
    if (ts.isVariableStatement(s)) {
      const isLet = (s.declarationList.flags & ts.NodeFlags.Let) !== 0;
      if (!isLet && !(s.declarationList.flags & ts.NodeFlags.Const)) reject(s, "`var` is not in the subset");
      for (const d of s.declarationList.declarations) {
        if (ts.isObjectBindingPattern(d.name) && d.initializer && !isLet) {
          if (!isStruct(tyOf(d.initializer)) || hasUndef(tyOf(d.initializer))) reject(d, "destructure a record value");
          const tmp = `__d${freshN++}`;
          L.push(`${pad}let ${tmp} := ${expr(d.initializer, env2)}`);
          for (const [local, field] of bindingFields(d.name)) { L.push(`${pad}let ${id(local)} := ${tmp}.${id(field)}`); env2.set(local, { let: false, unwrapped: false }); }
          continue;
        }
        if (!ts.isIdentifier(d.name) || !d.initializer) reject(d, "declarations need a name and an initializer");
        // a local array that is pushed to is mutable in Lean, even when declared const in TS
        const mut = isLet || curPushed.has(d.name.text);
        const expected = d.type ? checker.getTypeFromTypeNode(d.type) : mut ? tyOf(d.name) : undefined;
        const ty = d.type ? ` : ${leanType(d.type)}` : mut ? ` : ${typeToLean(tyOf(d.name), d)}` : "";
        L.push(`${pad}let ${mut ? "mut " : ""}${id(d.name.text)}${ty} := ${exprC(d.initializer, env2, expected)}`);
        env2.set(d.name.text, { let: isLet, mut, unwrapped: false });
      }
    } else if (ts.isExpressionStatement(s)) {
      const x = s.expression;
      if (ts.isBinaryExpression(x) && isAssignOp(x.operatorToken.kind)) {
        if (!ts.isIdentifier(x.left) || !env2.get(x.left.text)?.mut) reject(x, "only `let` variables can be assigned");
        const rhs = exprC(x.right, env2, declaredType(x.left));
        const op = { [ts.SyntaxKind.PlusEqualsToken]: "+", [ts.SyntaxKind.MinusEqualsToken]: "-", [ts.SyntaxKind.AsteriskEqualsToken]: "*" }[x.operatorToken.kind];
        L.push(`${pad}${id(x.left.text)} := ${op ? `${id(x.left.text)} ${op} ${rhs}` : rhs}`);
      } else if (ts.isCallExpression(x) && ts.isPropertyAccessExpression(x.expression) && ["set", "add", "delete"].includes(x.expression.name.text)
                 && ts.isIdentifier(x.expression.expression) && env2.get(x.expression.expression.text)?.mut
                 && (isMapT(tyOf(x.expression.expression)) || isSetT(tyOf(x.expression.expression)))) {
        const v = x.expression.expression.text, m = x.expression.name.text, lib = isMapT(tyOf(x.expression.expression)) ? "PDD.JsMap" : "PDD.JsSet";
        if (m === "set" && lib === "PDD.JsSet") reject(x, "Set has add, not set");
        if (m === "add" && lib === "PDD.JsMap") reject(x, "Map has set, not add");
        L.push(`${pad}${id(v)} := ${lib}.${m} ${id(v)} ${x.arguments.map((a) => exprC(a, env2)).join(" ")}`);
      } else if (ts.isCallExpression(x) && ts.isPropertyAccessExpression(x.expression) && x.expression.name.text === "sort"
                 && x.arguments.length === 1 && ts.isIdentifier(x.expression.expression) && env2.get(x.expression.expression.text)?.mut) {
        const v = x.expression.expression.text;
        L.push(`${pad}${id(v)} := ${sortBy(id(v), x.arguments[0], env2)}`);
      } else if (ts.isCallExpression(x) && ts.isPropertyAccessExpression(x.expression) && x.expression.name.text === "push"
                 && ts.isIdentifier(x.expression.expression) && env2.get(x.expression.expression.text)?.mut) {
        const v = x.expression.expression.text;
        L.push(`${pad}${id(v)} := ${id(v)} ++ [${x.arguments.map((a) => exprC(a, env2)).join(", ")}]`);
      } else if ((ts.isPostfixUnaryExpression(x) || ts.isPrefixUnaryExpression(x)) && ts.isIdentifier(x.operand)
                 && [ts.SyntaxKind.PlusPlusToken, ts.SyntaxKind.MinusMinusToken].includes(x.operator)) {
        if (!env2.get(x.operand.text)?.mut || !isBig(tyOf(x.operand))) reject(x, "`++`/`--` only on a `let` bigint");
        L.push(`${pad}${id(x.operand.text)} := ${id(x.operand.text)} ${x.operator === ts.SyntaxKind.PlusPlusToken ? "+" : "-"} 1`);
      } else if (ts.isAwaitExpression(x) || ts.isCallExpression(x)) {
        L.push(`${pad}let _ ← ${ts.isAwaitExpression(x) ? expr(x.expression, env2) : expr(x, env2).replace(/^\(← (.*)\)$/s, "$1")}`);
      } else reject(s, "expression statement outside the subset (assignment, push, or an effectful call)");
    } else if (ts.isIfStatement(s)) {
      const u = undefTest(s.expression, env2);
      const th = stmts(s.thenStatement);
      if (u && u[1] && !s.elseStatement && th.length === 1 && (ts.isReturnStatement(th[0]) || ts.isThrowStatement(th[0]))) {
        // if (x === undefined) return …;  →  let some x := x | return …
        const alt = doBlock(th, env2, 0, isUnit)[0].trim();
        L.push(`${pad}let some ${id(u[0])} := ${id(u[0])} | ${alt}`);
        env2.set(u[0], { ...env2.get(u[0]), unwrapped: true });
        continue;
      }
      if (u) {
        // if (x !== undefined/null) { … x … } else { … }: match, with x unwrapped where it is present
        const [x, isUndef] = u;
        const [presentB, absentB] = isUndef ? [s.elseStatement, s.thenStatement] : [s.thenStatement, s.elseStatement];
        const arm = (b, envA) => (b ? nested(b, envA) : [" ".repeat(ind + 2) + "pure ()"]);
        L.push(`${pad}match ${id(x)} with`,
          `${pad}| some ${id(x)} => do`, ...arm(presentB, unwrap(env2, x)),
          `${pad}| none => do`, ...arm(absentB, env2));
        continue;
      }
      L.push(`${pad}if ${expr(s.expression, env2)} then`, ...nested(s.thenStatement, env2));
      if (s.elseStatement) L.push(`${pad}else`, ...nested(s.elseStatement, env2));
    } else if (ts.isForOfStatement(s)) {
      const dl = s.initializer;
      if (!ts.isVariableDeclarationList(dl) || dl.declarations.length !== 1) reject(s, "loops must be `for (const x of xs)`");
      const b = dl.declarations[0].name;
      const envB = new Map(env2);
      let pat;
      if (ts.isIdentifier(b)) { pat = id(b.text); envB.set(b.text, { let: false, unwrapped: false }); }
      else if (ts.isArrayBindingPattern(b) && b.elements.length === 2 && b.elements.every((el) => ts.isBindingElement(el) && ts.isIdentifier(el.name) && !el.initializer && !el.dotDotDotToken)) {
        // for (const [k, v] of pairs)
        pat = `(${b.elements.map((el) => id(el.name.text)).join(", ")})`;
        for (const el of b.elements) envB.set(el.name.text, { let: false, unwrapped: false });
      } else reject(s, "loops bind `const x` or a pair `const [k, v]`");
      L.push(`${pad}for ${pat} in ${iterList(s.expression, env2)} do`, ...nested(s.statement, envB));
    } else if (ts.isBreakStatement(s) || ts.isContinueStatement(s)) {
      if (s.label) reject(s, "labelled break/continue are not in the subset");
      L.push(`${pad}${ts.isBreakStatement(s) ? "break" : "continue"}`);
    } else if (ts.isReturnStatement(s)) {
      L.push(`${pad}return ${s.expression ? exprC(s.expression, env2) : "()"}`);
    } else if (ts.isThrowStatement(s)) {
      const t = s.expression;
      if (!ts.isNewExpression(t) || t.expression.getText() !== "Error" || t.arguments?.length !== 1 || !isStr(tyOf(t.arguments[0])))
        reject(s, "throw new Error(message) with a string message only");
      L.push(`${pad}throw ${expr(t.arguments[0], env2)}`);
    } else if (ts.isTryStatement(s)) {
      if (s.finallyBlock) reject(s, "finally is not in the subset");
      const v = s.catchClause?.variableDeclaration;
      if (!s.catchClause) reject(s, "try needs a catch");
      let used = false;
      if (v) { const nm = v.name.getText(); const scan = (n) => { if (ts.isIdentifier(n) && n.text === nm) used = true; ts.forEachChild(n, scan); }; scan(s.catchClause.block); }
      if (used) reject(v, "the caught error can't be used (v1): catch, then recover");
      L.push(`${pad}try`, ...nested(s.tryBlock, env2), `${pad}catch _ =>`, ...nested(s.catchClause.block, env2));
    } else if (ts.isBlock(s)) {
      L.push(...doBlock([...s.statements], env2, ind, isUnit));
    } else reject(s, `statement kind ${ts.SyntaxKind[s.kind]} is outside the subset`);
  }
  return L;
}

// ── functions ────────────────────────────────────────────────────────────────────────────────
let curPushed = new Set();
const calls = new Map();   // own function name -> Set(own callees)
const defs = [];
for (const [decl, f] of funcs) {
  if (f.pkg !== pkg || f.builtin) continue;
  attempt(() => {
    const name = f.name;
    if (decl.asteriskToken) reject(decl, "generator functions are not in the subset");
    if (!decl.type) reject(decl, "explicit return type required");
    const eff = isEffFn(decl);
    if (isAsync(decl) && !promiseArg(decl.type)) reject(decl.type, "an async function returns Promise<T>");
    typeParams.clear();
    for (const tp of decl.typeParameters ?? []) {
      if (tp.constraint || tp.default) reject(tp, "type parameters without constraints/defaults only");
      typeParams.add(tp.name.text);
    }
    const pbinds = [];
    const ps = decl.parameters.map((p) => {
      if (!p.type || p.questionToken || p.initializer || p.dotDotDotToken) reject(p, "parameters need a name and a type (no optional/default/rest; use `T | undefined`)");
      if (ts.isIdentifier(p.name)) return [p.name.text, p.type];
      const tmp = `__p${freshN++}`;
      for (const [local, field] of bindingFields(p.name)) pbinds.push([local, `${tmp}.${id(field)}`]);
      return [tmp, p.type];
    });
    // locals that are pushed to (const xs: T[] = []; xs.push(…)) are mutable in Lean
    curPushed = new Set();
    const scanPush = (n) => {
      if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && ["push", "sort", "set", "add", "delete"].includes(n.expression.name.text)
          && ts.isIdentifier(n.expression.expression) && ts.isExpressionStatement(n.parent))
        curPushed.add(n.expression.expression.text);
      ts.forEachChild(n, scanPush);
    };
    scanPush(decl.body);
    const tps = (eff ? "{σ : Type} " : "") + [...typeParams].map((t) => `{${id(t)} : Type} `).join("");
    const retNode = promiseArg(decl.type) ?? decl.type;
    const retLean = leanType(retNode);
    const sig = tps + ps.map(([n, t]) => `(${id(n)} : ${leanType(t)})`).join(" ") + ` : ${eff ? `PDD.Eff.M σ ${retLean}` : retLean}`;
    const env = new Map(ps.map(([n]) => [n, { let: false, unwrapped: false }]));
    for (const [local] of pbinds) env.set(local, { let: false, unwrapped: false });
    const pLetsDo = pbinds.map(([local, rhs]) => `  let ${id(local)} := ${rhs}`);
    const pLets = pbinds.map(([local, rhs]) => `let ${id(local)} := ${rhs}; `).join("");
    let body;
    if (eff) {
      env.set("__do", true);
      const lines = [...pLetsDo, ...doBlock([...decl.body.statements], env, 2, retLean === "Unit")];
      const last = decl.body.statements.at(-1);
      if (retLean === "Unit" && !(last && (ts.isReturnStatement(last) || ts.isThrowStatement(last)))) lines.push("  pure ()");
      body = "do\n" + lines.join("\n");
    } else {
      try {
        if (curPushed.size) throw new Reject("push");
        body = pLets ? `(${pLets}${block([...decl.body.statements], 0, env)})` : block([...decl.body.statements], 0, env);
      } catch (err) {
        if (!(err instanceof Reject)) throw err;
        // imperative style (push, break/continue, return inside a loop, nested updates): Lean
        // do-notation in the identity monad, which is still a pure function
        const lines = [...pLetsDo, ...doBlock([...decl.body.statements], env, 2, false)];
        body = "Id.run do\n" + lines.join("\n");
      }
    }
    const cs = new Set();
    const visit = (n) => {
      if (ts.isCallExpression(n) && ts.isIdentifier(n.expression)) { const g = funcs.get(declOfNode(n.expression)); if (g?.pkg === pkg) cs.add(g.name); }
      ts.forEachChild(n, visit);
    };
    visit(decl.body); calls.set(name, cs);
    if (cs.has(name)) reject(decl, "recursion is not in v1 (use map/filter/reduce or a for…of loop)");
    defs.push({ name, text: `/-- ${where(decl)} -/\ndef ${id(name)} ${sig} :=\n  ${body}`,
      exported: !!decl.modifiers?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword), generic: typeParams.size > 0,
      params: ps, ret: retNode, decl, eff });
    typeParams.clear();
  });
}
const ownTypes = [...types.values()].filter((i) => own(i.decl) && !i.external);
const externalTypes = [...types.values()].filter((i) => own(i.decl) && i.external);
const typeTexts = [];
const portTexts = []; // after the data types they mention
for (const p of [...ports.values()].filter((p) => own(p.decl) && !p.external)) attempt(() => {
  portTexts.push(`/-- ${where(p.decl)} (port) -/\nstructure ${id(p.name)} (σ : Type) where\n` +
    p.methods.map((m) => `  ${id(m.name)} : ${m.params.map(([, t]) => `${leanType(t)} → `).join("")}PDD.Eff.M σ ${leanType(m.ret)}`).join("\n"));
});
for (const i of ownTypes) attempt(() => {
  const name = i.decl.name.text;
  typeTexts.push(i.kind === "enum"
    ? `/-- ${where(i.decl)} -/\ninductive ${id(name)} where\n${i.members.map((m) => `  | ${id(m)}`).join("\n")}\n  deriving DecidableEq, Repr, Inhabited, Hashable`
    : `/-- ${where(i.decl)} -/\nstructure ${id(name)} where\n${i.fields.map(([f, ty]) => `  ${id(f)} : ${leanType(ty)}`).join("\n")}\n  deriving DecidableEq, Repr, Inhabited, Hashable`);
});
if (errors.length) {
  for (const e of errors) console.error("✖ outside the pdd-ts subset:", e);
  process.exit(1);
}
// callees first (no recursion, so a topological order exists)
const ordered = [], seen = new Set();
const place = (n, stack = new Set()) => {
  if (seen.has(n)) return; if (stack.has(n)) { console.error(`✖ mutual recursion through ${n}`); process.exit(1); }
  stack.add(n); for (const g of calls.get(n) ?? []) place(g, stack); seen.add(n); ordered.push(defs.find((d) => d.name === n));
};
for (const d of defs) place(d.name);

const deps = [...usedPkgs].filter((p) => p && p !== pkg).sort();
// an actor (exported step(state, msg) and init()): PDD.Actor builds its transition system from the code
const exported = (n) => ordered.find((d) => d.exported && d.name === n);
const actorStep = exported("step"), actorInit = exported("init");
const isActor = !!(actorStep && actorInit && actorStep.params.length === 2 && !actorStep.eff && actorInit.params.length === 0);
const lean = `-- GENERATED by tools/pdd-ts (ts2lean) from ${path.relative(process.cwd(), pkgDir)}/src. Do not edit.
-- Semantics: bigint ↦ Int (exact; / % ↦ Int.tdiv/tmod, only for visibly nonzero divisors),
-- boolean ↦ Bool, string ↦ String, arrays ↦ List, T | undefined ↦ Option T.
-- Every definition is total: the subset contains no operation that can throw.
import PDD.Str
import PDD.Regex
import PDD.Eff
import PDD.JsMap
${isActor ? "import PDD.Actor\n" : ""}${[...externalModules].sort().map((m) => `import ${m}`).join("\n")}
${deps.map((p) => `import Gen.TS.${camel(p)}`).join("\n")}
namespace ${ns}

${typeTexts.join("\n\n")}

${portTexts.join("\n\n")}

${ordered.map((d) => d.text).join("\n\n")}

end ${ns}
${isActor ? `\n-- ${pkg} is an actor: its transition system, built from init / step${exported("msgs") ? " / msgs" : ""} (PDD.Actor)\n#pdd_actor ${ns}\n` : ""}`;
const genPath = path.join(UNIT, ...leanModule.split(".")) + ".lean";
fs.mkdirSync(path.dirname(genPath), { recursive: true });
fs.writeFileSync(genPath, lean);
fs.writeFileSync(path.join(process.cwd(), ".lake", `ts-deps-${pkg}.json`), JSON.stringify(deps));
console.log(`▶ ${pkg}: ${ownTypes.length} types, ${defs.length} functions${deps.length ? `, imports ${deps.join(", ")}` : ""} → ${path.relative(process.cwd(), genPath)}`);
const testing = `-- GENERATED by tools/pdd-ts: generators for falsifying specs about ${ns}. Do not edit.
import ${leanModule}
${deps.map((p) => `import Gen.TS.${camel(p)}Testing`).join("\n")}
import PDD.Falsify
open Plausible PDD.Falsify.Data
namespace ${ns}
${ownTypes.map((i) => `deriving instance Arbitrary for ${id(i.decl.name.text)}\ninstance : Shrinkable ${id(i.decl.name.text)} := ⟨fun _ => []⟩`).join("\n")}
${externalTypes.map((i) => `deriving instance Arbitrary for ${i.lean}\ninstance : Shrinkable ${i.lean} := ⟨fun _ => []⟩`).join("\n")}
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
  const STR = ["", "a", "food", "rent", "Salary", "x y", "acc-1", "acc-2", "12", "1,250.50", "$12", "12.5", "1e5",
    "0x10", "-3", "2026-11-01", "Venmo", "Jane Doe", " 7 ", "A-Z",
    // non-ASCII, so case conversion (PDD.UnicodeCase) is checked against Node: accents, Greek final
    // sigma, a letter that lower-cases to two code points, one that upper-cases to two, a ligature
    "Café", "CAFÉ", "ΟΔΟΣ", "ΑΣ'Β", "İzmir", "Straße", "ﬁle"];
  const infoOfNode = (t) => typeInfoOfSym(checker.getSymbolAtLocation(t.typeName));
  const elemOf = (t) => (ts.isArrayTypeNode(t) ? t.elementType : t.typeArguments[0]);
  const isArr = (t) => ts.isArrayTypeNode(t) || (ts.isTypeReferenceNode(t) && ["ReadonlyArray", "Array"].includes(t.typeName.getText()));
  const strip = (t) => (ts.isTypeOperatorNode(t) || ts.isParenthesizedTypeNode(t) ? strip(t.type) : t);
  const isMapNode = (t) => ts.isTypeReferenceNode(t) && ["Map", "ReadonlyMap"].includes(t.typeName.getText()) && t.typeArguments?.length === 2;
  const isSetNode = (t) => ts.isTypeReferenceNode(t) && ["Set", "ReadonlySet"].includes(t.typeName.getText()) && t.typeArguments?.length === 1;
  let small = false; // builtins (e.g. range) are sampled with small values only
  const gen = (t0) => {
    const t = strip(t0);
    if (ts.isUnionTypeNode(t)) return rnd() < 0.3 ? (t.types.some(isNullNode) ? null : undefined) : gen(t.types.find((m) => !isUndefNode(m)));
    if (isArr(t)) return Array.from({ length: Math.floor(rnd() * 6) }, () => gen(elemOf(t)));
    if (ts.isTupleTypeNode(t)) return [gen(t.elements[0]), gen(t.elements[1])];
    if (isMapNode(t)) return new Map(Array.from({ length: Math.floor(rnd() * 5) }, () => [gen(t.typeArguments[0]), gen(t.typeArguments[1])]));
    if (isSetNode(t)) return new Set(Array.from({ length: Math.floor(rnd() * 5) }, () => gen(t.typeArguments[0])));
    switch (t.kind) {
      case ts.SyntaxKind.VoidKeyword: return undefined;
      case ts.SyntaxKind.BigIntKeyword: return !small && rnd() < 0.1 ? BigInt(pick([-1, 1])) * 2n ** 70n + BigInt(Math.floor(rnd() * 100)) : BigInt(Math.floor(rnd() * 41) - 20);
      case ts.SyntaxKind.BooleanKeyword: return rnd() < 0.5;
      case ts.SyntaxKind.StringKeyword: return pick(STR);
    }
    const i = infoOfNode(t);
    return i.kind === "enum" ? pick(i.members) : Object.fromEntries(i.fields.map(([f, ft]) => [f, gen(ft)]));
  };
  const show = (v, t0) => {
    const t = strip(t0);
    if (ts.isUnionTypeNode(t)) { const b = t.types.find((m) => !isUndefNode(m)); return v === undefined || v === null ? `(none : Option ${leanType(b)})` : `(some ${show(v, b)})`; }
    if (isArr(t)) return `([${v.map((x) => show(x, elemOf(t))).join(", ")}] : List ${leanType(elemOf(t))})`;
    if (ts.isTupleTypeNode(t)) return `(${show(v[0], t.elements[0])}, ${show(v[1], t.elements[1])})`;
    if (isMapNode(t)) {
      const [K, V] = t.typeArguments;
      return `({ entries := [${[...v].map(([k, x]) => `(${show(k, K)}, ${show(x, V)})`).join(", ")}] } : PDD.JsMap ${leanType(K)} ${leanType(V)})`;
    }
    if (isSetNode(t)) return `({ elems := [${[...v].map((x) => show(x, t.typeArguments[0])).join(", ")}] } : PDD.JsSet ${leanType(t.typeArguments[0])})`;
    switch (t.kind) {
      case ts.SyntaxKind.VoidKeyword: return "()";
      case ts.SyntaxKind.BigIntKeyword: return `(${v} : Int)`;
      case ts.SyntaxKind.BooleanKeyword: return String(v);
      case ts.SyntaxKind.StringKeyword: return JSON.stringify(v);
    }
    const i = infoOfNode(t);
    return i.kind === "enum" ? `${i.lean}.${id(v)}` : `({ ${i.fields.map(([f, ft]) => `${id(f)} := ${show(v[f], ft)}`).join(", ")} } : ${i.lean})`;
  };
  // run the real TypeScript in Node: every ts/ source in the program, transpiled in place
  const tmp = fs.mkdtempSync(path.join(process.cwd(), ".lake", "pdd-ts-"));
  const outOf = (f) => path.join(tmp, path.relative(process.cwd(), path.resolve(f))).replace(/\.ts$/, ".mjs");
  for (const sf of sources) {
    let js = ts.transpileModule(sf.text, { compilerOptions: { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext } }).outputText;
    js = js.replace(/(from\s+["'])(\.[^"']*?)(?:\.js|\.ts)?(["'])/g, "$1$2.mjs$3");
    fs.mkdirSync(path.dirname(outOf(sf.fileName)), { recursive: true });
    fs.writeFileSync(outOf(sf.fileName), js);
  }
  const lines = [`import ${leanModule}`, `open ${ns}`, ""];
  let cases = 0, skipped = 0;
  // effectful functions: every port method replays a random reply script, the same in Node and Lean
  const scripted = new Set();
  const scriptFor = (port) => {
    const S = `Script_${port.name}`;
    if (!scripted.has(port)) {
      scripted.add(port);
      lines.push(`structure ${S} where`, ...port.methods.map((m) => `  ${id(m.name)} : List ${leanType(m.ret)}`),
        `def scriptPort_${port.name} : ${port.lean} ${S} where`,
        ...port.methods.map((m) => `  ${id(m.name)} := ${m.params.length ? `fun ${m.params.map(() => "_").join(" ")} => ` : ""}do\n    let s ← get\n    match s.${id(m.name)} with\n    | [] => throw "script exhausted"\n    | r :: rs => do\n      set { s with ${id(m.name)} := rs }\n      pure r`), "");
    }
    return S;
  };
  const builtinDefs = [...funcs.values()].filter((f) => f.builtin && f.pkg === pkg && !f.decl.typeParameters?.length)
    .map((f) => ({ name: f.name, lean: f.lean, params: f.decl.parameters.map((p) => [p.name.text, p.type]), ret: f.decl.type, decl: f.decl, exported: true, builtin: true }));
  for (const d of [...ordered.filter((d) => d.exported), ...builtinDefs]) {
    if (d.generic) { skipped++; continue; }
    const mod = await import(pathToFileURL(outOf(d.decl.getSourceFile().fileName)).href);
    if (d.eff) {
      const portParams = d.params.map(([, t], i) => [i, ts.isTypeReferenceNode(t) && ports.get(declOfNode(t.typeName))]).filter(([, p]) => p);
      if (portParams.length !== 1) { skipped++; continue; }
      const [pi, port] = portParams[0];
      const S = scriptFor(port);
      for (let k = 0; k < conformN; k++) {
        const replies = Object.fromEntries(port.methods.map((m) => [m.name, Array.from({ length: Math.floor(rnd() * 5) }, () => gen(m.ret))]));
        const q = Object.fromEntries(Object.entries(replies).map(([m, r]) => [m, [...r]]));
        const jsPort = Object.fromEntries(port.methods.map((m) => [m.name, (...a) => {
          const next = () => { if (!q[m.name].length) throw new Error("script exhausted"); return q[m.name].shift(); };
          return m.async ? Promise.resolve().then(next) : next();
        }]));
        const args = d.params.map(([, t], i) => (i === pi ? jsPort : gen(t)));
        let res, err;
        try { res = await mod[d.name](...args); } catch (e) { err = e instanceof Error ? e.message : String(e); }
        const call = `${id(d.name)} ${d.params.map(([, t], i) => (i === pi ? `scriptPort_${port.name}` : show(args[i], t))).join(" ")}`;
        const init = `({ ${port.methods.map((m) => `${id(m.name)} := ([${replies[m.name].map((v) => show(v, m.ret)).join(", ")}] : List ${leanType(m.ret)})`).join(", ")} } : ${S})`;
        lines.push(err === undefined
          ? `#guard match PDD.Eff.run (${call}) ${init} with | .ok (r, _) => r == ${show(res, d.ret)} | .error _ => false`
          : `#guard match PDD.Eff.run (${call}) ${init} with | .ok _ => false | .error e => e == ${JSON.stringify(err)}`);
        cases++;
      }
      continue;
    }
    small = !!d.builtin;
    for (let k = 0; k < conformN; k++) {
      const args = d.params.map(([, t]) => gen(t));
      const res = mod[d.name](...args);
      lines.push(`#guard ${d.builtin ? d.lean : id(d.name)} ${d.params.map(([, t], i) => show(args[i], t)).join(" ")} == ${show(res, d.ret)}`);
      cases++;
    }
  }
  fs.rmSync(tmp, { recursive: true });
  const cp = path.join(process.cwd(), ".lake", "ts-conform", `${leanModule.split(".").at(-1)}.lean`);
  fs.mkdirSync(path.dirname(cp), { recursive: true });
  fs.writeFileSync(cp, lines.join("\n") + "\n");
  console.log(`▶ conformance: ${cases} Node-evaluated cases${skipped ? ` (${skipped} generic functions not sampled)` : ""} → ${path.relative(process.cwd(), cp)}`);
}

#!/usr/bin/env node
// pdd-sql: a SQLite subset with a semantics in Lean (PDD.SQL).
//
//   node pdd-sql.mjs <dir> <LeanModule> [--check N]
//
// <dir>/schema.sql   CREATE TABLE statements (CREATE INDEX is ignored: no meaning for results)
// <dir>/queries.sql  named statements:  -- name: listAccounts   then one SELECT/INSERT/UPDATE/DELETE
// Writes gen/<LeanModule path>.lean with the schema and one Lean function per query:
//   SELECT → (db : DB) → params… → List Row          (via PDD.SQL.runSelect)
//   INSERT/UPDATE/DELETE → (db : DB) → params… → Except String DB   (via PDD.SQL.exec)
// With --check N: N random databases (respecting keys and foreign keys) × each query, run in
// SQLite (node:sqlite) and in Lean; results must agree (rows compared as multisets; a mutation
// compares the resulting tables, or that both fail). Anything outside the subset is rejected.
import fs from "node:fs";
import path from "node:path";
import { DatabaseSync } from "node:sqlite";
import { execFileSync } from "node:child_process";

const [dir, leanModule, ...rest] = process.argv.slice(2);
const checkN = rest.includes("--check") ? +rest[rest.indexOf("--check") + 1] : 0;
class SqlReject extends Error {}
const no = (msg) => { throw new SqlReject(msg); };

// ── tokens ────────────────────────────────────────────────────────────────────────────────────
function tokenize(src) {
  const out = [];
  let i = 0;
  while (i < src.length) {
    const c = src[i];
    if (/\s/.test(c)) { i++; continue; }
    if (src.startsWith("--", i)) { while (i < src.length && src[i] !== "\n") i++; continue; }
    if (/[A-Za-z_]/.test(c)) { let j = i; while (j < src.length && /[\w]/.test(src[j])) j++; out.push({ t: "id", v: src.slice(i, j), u: src.slice(i, j).toUpperCase() }); i = j; continue; }
    if (/[0-9]/.test(c)) { let j = i; while (j < src.length && /[0-9]/.test(src[j])) j++; if (src[j] === ".") no("REAL literals are not in the subset (use integer cents)"); out.push({ t: "num", v: BigInt(src.slice(i, j)) }); i = j; continue; }
    if (c === "'") { let j = i + 1, s = ""; for (;;) { if (j >= src.length) no("unterminated string"); if (src[j] === "'") { if (src[j + 1] === "'") { s += "'"; j += 2; continue; } break; } s += src[j++]; } out.push({ t: "str", v: s }); i = j + 1; continue; }
    if ((c === ":" || c === "@" || c === "$") && /[A-Za-z_]/.test(src[i + 1] ?? "")) { let j = i + 1; while (j < src.length && /\w/.test(src[j])) j++; const opt = src[j] === "?"; out.push({ t: "param", v: src.slice(i + 1, j), opt }); i = opt ? j + 1 : j; continue; }
    const two = src.slice(i, i + 2);
    if (["<=", ">=", "<>", "!=", "==", "||"].includes(two)) { if (two === "||") no("|| (concatenation) is not in the subset"); out.push({ t: "op", v: two === "!=" ? "<>" : two === "==" ? "=" : two }); i += 2; continue; }
    if ("=<>+-*(),.;".includes(c)) { out.push({ t: "op", v: c }); i++; continue; }
    if (c === "?") no("positional ? parameters are not in the subset: name them (:name)");
    no(`unexpected character ${JSON.stringify(c)}`);
  }
  return out;
}

class P {
  constructor(src) { this.ts = tokenize(src); this.i = 0; }
  peek(k = 0) { return this.ts[this.i + k]; }
  kw(...ws) { const t = this.peek(); return t?.t === "id" && ws.includes(t.u); }
  op(v) { const t = this.peek(); return t?.t === "op" && t.v === v; }
  eatKw(w) { if (this.kw(w)) { this.i++; return true; } return false; }
  eatOp(v) { if (this.op(v)) { this.i++; return true; } return false; }
  needKw(w) { if (!this.eatKw(w)) no(`expected ${w} near ${JSON.stringify(this.peek()?.v ?? "end")}`); }
  needOp(v) { if (!this.eatOp(v)) no(`expected '${v}' near ${JSON.stringify(this.peek()?.v ?? "end")}`); }
  ident() { const t = this.peek(); if (t?.t !== "id") no(`expected a name near ${JSON.stringify(t?.v ?? "end")}`); this.i++; return t.v; }
  done() { this.eatOp(";"); if (this.i < this.ts.length) no(`unexpected ${JSON.stringify(this.peek().v)}`); }
}

// ── schema ────────────────────────────────────────────────────────────────────────────────────
function parseSchema(src) {
  const tables = [];
  for (const stmt of src.split(/;\s*(?:\n|$)/).map((s) => s.trim()).filter((s) => s && !/^--/.test(s.replace(/^\s*--.*\n/gm, "").trim() ? "" : "--"))) {
    const p = new P(stmt);
    if (!p.peek()) continue;
    p.needKw("CREATE");
    if (p.eatKw("INDEX") || (p.eatKw("UNIQUE") && p.eatKw("INDEX"))) continue; // indexes don't change results
    if (p.kw("VIEW")) no("CREATE VIEW is not in the subset yet (write the query in queries.sql)");
    p.needKw("TABLE");
    if (p.eatKw("IF")) { p.needKw("NOT"); p.needKw("EXISTS"); }
    const name = p.ident();
    const t = { name, cols: [], key: [], rowidKey: false, uniques: [], fks: [], checks: [] };
    p.needOp("(");
    for (;;) {
      if (p.kw("PRIMARY")) { p.i++; p.needKw("KEY"); t.key = list(p); }
      else if (p.kw("UNIQUE")) { p.i++; t.uniques.push(list(p)); }
      else if (p.kw("FOREIGN")) { p.i++; p.needKw("KEY"); const cs = list(p); t.fks.push(references(p, cs)); }
      else if (p.kw("CHECK")) { p.i++; t.pendingChecks = [...(t.pendingChecks ?? []), checkTokens(p)]; }
      else {
        const col = { name: p.ident(), notNull: false, default: null, type: null };
        if (p.kw("INTEGER", "INT")) { p.i++; col.type = "int"; }
        else if (p.kw("TEXT")) { p.i++; col.type = "text"; }
        else if (p.kw("BLOB")) { p.i++; col.type = "blob"; }
        else if (p.kw("REAL", "FLOAT", "DOUBLE", "NUMERIC")) no(`column ${name}.${col.name}: REAL is not in the subset (store integer cents)`);
        else no(`column ${name}.${col.name}: give it INTEGER, TEXT or BLOB`);
        for (;;) {
          if (p.kw("PRIMARY")) { p.i++; p.needKw("KEY"); t.key = [col.name]; if (col.type === "int") t.rowidKey = true; p.eatKw("AUTOINCREMENT"); }
          else if (p.kw("NOT")) { p.i++; p.needKw("NULL"); col.notNull = true; }
          else if (p.kw("NULL")) { p.i++; }
          else if (p.kw("DEFAULT")) { p.i++; col.default = literal(p); }
          else if (p.kw("UNIQUE")) { p.i++; t.uniques.push([col.name]); }
          else if (p.kw("REFERENCES")) { t.fks.push(references(p, [col.name])); }
          else if (p.kw("CHECK")) { p.i++; t.pendingChecks = [...(t.pendingChecks ?? []), checkTokens(p)]; }
          else if (p.kw("COLLATE")) no(`COLLATE is not in the subset (${name}.${col.name})`);
          else break;
        }
        t.cols.push(col);
      }
      if (p.eatOp(",")) continue;
      p.needOp(")"); break;
    }
    p.done();
    tables.push(t);
  }
  // CHECK constraints are expressions over the table's own columns
  for (const t of tables) {
    for (const toks of t.pendingChecks ?? []) {
      const q = new Q(toks, tables, [{ table: t.name, alias: t.name }]);
      t.checks.push(q.expr());
    }
    delete t.pendingChecks;
  }
  return tables;
}
const list = (p) => { p.needOp("("); const xs = [p.ident()]; while (p.eatOp(",")) xs.push(p.ident()); p.needOp(")"); return xs; };
function references(p, cols) {
  p.needKw("REFERENCES");
  const refTable = p.ident();
  const refCols = list(p);
  if (refCols.length !== cols.length) no(`foreign key (${cols}) → ${refTable}(${refCols}): column counts differ`);
  let cascade = false;
  while (p.kw("ON")) { p.i++; p.needKw("DELETE"); if (p.eatKw("CASCADE")) cascade = true; else no("only ON DELETE CASCADE is in the subset"); }
  return { cols, refTable, refCols, cascade };
}
function checkTokens(p) { // the tokens of CHECK ( … ), parsed later against the full schema
  p.needOp("(");
  const start = p.i;
  let depth = 1;
  while (depth > 0) { const t = p.peek(); if (!t) no("unterminated CHECK"); if (t.t === "op" && t.v === "(") depth++; if (t.t === "op" && t.v === ")") depth--; p.i++; }
  return p.ts.slice(start, p.i - 1);
}
function literal(p) {
  const t = p.peek();
  if (t?.t === "num") { p.i++; return { k: "int", v: t.v }; }
  if (t?.t === "op" && t.v === "-" && p.peek(1)?.t === "num") { p.i += 2; return { k: "int", v: -p.ts[p.i - 1].v }; }
  if (t?.t === "str") { p.i++; return { k: "text", v: t.v }; }
  if (t?.t === "id" && t.u === "NULL") { p.i++; return { k: "null" }; }
  if (t?.t === "op" && t.v === "(") { p.i++; const v = literal(p); p.needOp(")"); return v; }
  no("DEFAULT must be a literal");
}

// ── queries ───────────────────────────────────────────────────────────────────────────────────
const AGG = ["COUNT", "SUM", "MIN", "MAX"];
class Q extends P {
  constructor(src, tables, scope) {
    super(Array.isArray(src) ? "" : src);
    if (Array.isArray(src)) this.ts = src;
    this.tables = tables; this.scope = scope ?? []; this.params = new Map(); this.optParams = new Set(); this.hasAgg = false; this.allowExcluded = null;
  }
  tableOf(name) { const t = this.tables.find((x) => x.name === name); if (!t) no(`unknown table ${name}`); return t; }
  colNN(alias, c) {
    const s = this.scope.find((x) => x.alias === alias);
    const t = this.tableOf(s.table);
    const col = t.cols.find((x) => x.name === c);
    return !s.left && (col.notNull || (t.key.length === 1 && t.key[0] === c));
  }
  colType(alias, c) {
    const s = this.scope.find((x) => x.alias === alias);
    const t = this.tableOf(s.table);
    const col = t.cols.find((x) => x.name === c);
    if (!col) no(`unknown column ${alias}.${c}`);
    return col.type;
  }
  resolve(c) {
    const hits = this.scope.filter((s) => this.tableOf(s.table).cols.some((x) => x.name === c));
    if (hits.length === 0) no(`unknown column ${c}`);
    if (hits.length > 1) no(`ambiguous column ${c}: qualify it`);
    return hits[0].alias;
  }
  // expressions: { e: <lean term>, ty: "int"|"text"|"null"|"param:<name>" }
  expr() { return this.or(); }
  or() { let a = this.and(); while (this.eatKw("OR")) { const b = this.and(); a = this.bin("or", a, b); } return a; }
  and() { let a = this.not(); while (this.eatKw("AND")) { const b = this.not(); a = this.bin("and", a, b); } return a; }
  not() { if (this.eatKw("NOT")) { const a = this.not(); return { e: `(Ex.not ${a.e})`, ty: "int", nn: a.nn }; } return this.cmp(); }
  cmp() {
    let a = this.add();
    for (;;) {
      const t = this.peek();
      if (t?.t === "op" && ["=", "<>", "<", "<=", ">", ">="].includes(t.v)) {
        this.i++; const b = this.add();
        this.unify(a, b);
        a = this.bin({ "=": "eq", "<>": "ne", "<": "lt", "<=": "le", ">": "gt", ">=": "ge" }[t.v], a, b, "int");
      } else if (this.kw("IS")) {
        this.i++; const neg = this.eatKw("NOT"); this.needKw("NULL");
        a = { e: `(Ex.isNull ${a.e} ${neg})`, ty: "int", nn: true };
      } else if (this.kw("NOT") && this.peek(1)?.u === "IN" || this.kw("IN")) {
        const neg = this.eatKw("NOT"); this.needKw("IN"); this.needOp("(");
        const xs = [this.expr()]; while (this.eatOp(",")) xs.push(this.expr()); this.needOp(")");
        for (const x of xs) this.unify(a, x);
        a = { e: `(Ex.inList ${a.e} [${xs.map((x) => x.e).join(", ")}] ${neg})`, ty: "int", nn: a.nn && xs.every((x) => x.nn) };
      } else if (this.kw("LIKE", "GLOB", "BETWEEN")) no(`${this.peek().u} is not in the subset`);
      else return a;
    }
  }
  add() {
    let a = this.mul();
    while (this.op("+") || this.op("-")) { const o = this.peek().v; this.i++; const b = this.mul(); this.arith(a, b); a = this.bin(o === "+" ? "add" : "sub", a, b, "int"); }
    return a;
  }
  mul() {
    let a = this.unary();
    while (this.op("*")) { this.i++; const b = this.unary(); this.arith(a, b); a = this.bin("mul", a, b, "int"); }
    if (this.op("/") || this.op("%")) no("/ and % are not in the subset");
    return a;
  }
  unary() {
    if (this.eatOp("-")) { const a = this.unary(); this.arith(a, { ty: "int" }); return { e: `(Ex.bin .sub (Ex.lit (.int 0)) ${a.e})`, ty: "int", nn: a.nn }; }
    return this.primary();
  }
  primary() {
    const t = this.peek();
    if (!t) no("unexpected end");
    if (t.t === "num") { this.i++; return { e: `(Ex.lit (.int ${t.v}))`, ty: "int", nn: true }; }
    if (t.t === "str") { this.i++; return { e: `(Ex.lit (.text ${JSON.stringify(t.v)}))`, ty: "text", nn: true }; }
    if (t.t === "param") { this.i++; if (!this.params.has(t.v)) this.params.set(t.v, null); if (t.opt) this.optParams.add(t.v); return { e: `(Ex.param ${JSON.stringify(t.v)})`, ty: `param:${t.v}`, nn: true }; }
    if (t.t === "op" && t.v === "(") {
      this.i++;
      if (this.kw("SELECT")) no("subqueries are not in the subset");
      const a = this.expr(); this.needOp(")"); return a;
    }
    if (t.t === "id") {
      if (t.u === "NULL") { this.i++; return { e: "(Ex.lit .null)", ty: "null", nn: false }; }
      if (t.u === "TRUE" || t.u === "FALSE") { this.i++; return { e: `(Ex.lit (.int ${t.u === "TRUE" ? 1 : 0}))`, ty: "int", nn: true }; }
      if (t.u === "CASE") {
        this.i++;
        if (!this.kw("WHEN")) no("CASE x WHEN … is not in the subset (use CASE WHEN cond …)");
        const arms = []; let ty = "null";
        while (this.eatKw("WHEN")) { const c = this.expr(); this.needKw("THEN"); const v = this.expr(); arms.push([c, v]); ty = this.join(ty, v); }
        let els = { e: "(Ex.lit .null)", ty: "null", nn: false };
        if (this.eatKw("ELSE")) { els = this.expr(); ty = this.join(ty, els); }
        this.needKw("END");
        return { e: `(Ex.caseWhen [${arms.map(([c, v]) => `(${c.e}, ${v.e})`).join(", ")}] ${els.e})`, ty, nn: els.nn && arms.every(([, v]) => v.nn) };
      }
      if (this.peek(1)?.t === "op" && this.peek(1).v === "(") {
        const f = t.u; this.i += 2;
        if (f === "COALESCE" || f === "IFNULL") {
          const xs = [this.expr()]; while (this.eatOp(",")) xs.push(this.expr()); this.needOp(")");
          let ty = "null"; for (const x of xs) ty = this.join(ty, x);
          return { e: `(Ex.coalesce [${xs.map((x) => x.e).join(", ")}])`, ty, nn: xs.some((x) => x.nn) };
        }
        if ((f === "MAX" || f === "MIN") && !this.kw("DISTINCT")) {
          // scalar max(a, b) / min(a, b): NULL if either is NULL (SQLite), else the larger/smaller
          const save = this.i;
          const a = this.expr();
          if (this.eatOp(",")) {
            const b = this.expr(); this.needOp(")");
            this.unify(a, b);
            const cmp = f === "MAX" ? "ge" : "le";
            return { e: `(Ex.caseWhen [((Ex.isNull ${a.e} false), (Ex.lit .null)), ((Ex.isNull ${b.e} false), (Ex.lit .null)), ((Ex.bin .${cmp} ${a.e} ${b.e}), ${a.e})] ${b.e})`, ty: this.join("null", a), nn: !!(a.nn && b.nn) };
          }
          this.i = save;
        }
        if (AGG.includes(f)) {
          this.hasAgg = true;
          if (f === "COUNT" && this.eatOp("*")) { this.needOp(")"); return { e: "(Ex.agg .count none)", ty: "int", nn: true }; }
          if (this.kw("DISTINCT")) no("aggregate DISTINCT is not in the subset");
          const a = this.expr(); this.needOp(")");
          if (f === "SUM" && (a.ty === "text" || a.ty === "blob")) no("SUM over TEXT or BLOB is not in the subset");
          return { e: `(Ex.agg .${f.toLowerCase()} (some ${a.e}))`, ty: f === "COUNT" || f === "SUM" ? "int" : a.ty, nn: f === "COUNT" };
        }
        no(`function ${f} is not in the subset`);
      }
      // column: [alias.]name or excluded.name
      this.i++;
      if (this.eatOp(".")) {
        const c = this.ident();
        if (t.v === "excluded") {
          if (!this.allowExcluded) no("excluded.* only in ON CONFLICT DO UPDATE");
          const col = this.tableOf(this.allowExcluded).cols.find((x) => x.name === c);
          if (!col) no(`unknown column excluded.${c}`);
          return { e: `(Ex.excluded ${JSON.stringify(c)})`, ty: col.type, nn: col.notNull };
        }
        if (!this.scope.some((s) => s.alias === t.v)) no(`unknown table or alias ${t.v}`);
        return { e: `(Ex.col ${JSON.stringify(t.v)} ${JSON.stringify(c)})`, ty: this.colType(t.v, c), nn: this.colNN(t.v, c), name: c };
      }
      const alias = this.resolve(t.v);
      return { e: `(Ex.col ${JSON.stringify(alias)} ${JSON.stringify(t.v)})`, ty: this.colType(alias, t.v), nn: this.colNN(alias, t.v), name: t.v };
    }
    no(`unexpected ${JSON.stringify(t.v)}`);
  }
  bin(op, a, b, ty = "int") { return { e: `(Ex.bin .${op} ${a.e} ${b.e})`, ty, nn: !!(a.nn && b.nn) }; }
  // typing: params take the type of what they meet; INTEGER and TEXT never mix
  base(x) { return x.ty?.startsWith("param:") ? this.params.get(x.ty.slice(6)) : x.ty; }
  setParam(x, ty) { if (x.ty?.startsWith("param:") && ty && ty !== "null") { const n = x.ty.slice(6); const cur = this.params.get(n); if (cur && cur !== ty) no(`parameter :${n} used as both ${cur} and ${ty}`); this.params.set(n, ty); } }
  unify(a, b) {
    const ta = this.base(a), tb = this.base(b);
    if (ta && tb && ta !== "null" && tb !== "null" && ta !== tb) no(`comparing ${ta} with ${tb} (SQLite would apply type affinity): not in the subset`);
    this.setParam(a, tb); this.setParam(b, ta);
  }
  arith(a, b) { for (const x of [a, b]) { const t = this.base(x); if (t === "text" || t === "blob") no("arithmetic on TEXT or BLOB is not in the subset"); this.setParam(x, "int"); } }
  join(ty, x) { const t = this.base(x); return ty === "null" ? t ?? "null" : ty; }
}

function parseQuery(src, tables) {
  const q = new Q(src, tables);
  let lean, kind, orderBy = false;
  const outCols = [];
  if (q.kw("SELECT")) {
    q.i++;
    const distinct = q.eatKw("DISTINCT");
    const items = []; // parsed after FROM (columns need the scope): remember token ranges
    const start = q.i;
    let depth = 0;
    while (q.peek() && !(depth === 0 && q.kw("FROM"))) { if (q.op("(")) depth++; if (q.op(")")) depth--; q.i++; }
    const colToks = q.ts.slice(start, q.i);
    q.needKw("FROM");
    const from = [];
    const fromItem = (left) => { const table = q.ident(); q.tableOf(table); q.eatKw("AS"); const alias = q.peek()?.t === "id" && !q.kw("JOIN", "LEFT", "INNER", "WHERE", "GROUP", "ORDER", "LIMIT", "ON", "CROSS") ? q.ident() : table; return { table, alias, left }; };
    from.push(fromItem(false));
    q.scope = [...from];
    for (;;) {
      let left = false;
      if (q.eatKw("LEFT")) { q.eatKw("OUTER"); left = true; q.needKw("JOIN"); }
      else if (q.eatKw("INNER")) q.needKw("JOIN");
      else if (!q.eatKw("JOIN")) { if (q.eatOp(",")) no("comma joins: write JOIN … ON"); break; }
      const f = fromItem(left);
      from.push(f); q.scope = [...from];
      q.needKw("ON");
      f.on = q.expr();
    }
    // the select list, now that every alias is known
    const cq = new Q(colToks, tables, from); cq.params = q.params; cq.optParams = q.optParams;
    const cols = [];
    if (cq.peek()?.t === "op" && cq.peek().v === "*" && cq.ts.length === 1) {
      for (const f of from) for (const c of q.tableOf(f.table).cols) {
        cols.push(`(Ex.col ${JSON.stringify(f.alias)} ${JSON.stringify(c.name)})`);
        outCols.push({ name: c.name, ty: c.type, nn: cq.colNN(f.alias, c.name) });
      }
    } else {
      for (;;) {
        const x = cq.expr();
        let name = x.name ?? `col${cols.length + 1}`;
        if (cq.eatKw("AS")) name = cq.ident(); else if (cq.peek()?.t === "id") name = cq.ident();
        cols.push(x.e);
        outCols.push({ name, ty: cq.base(x) ?? "text", nn: !!x.nn });
        if (!cq.eatOp(",")) break;
      }
      if (cq.peek()) no(`unexpected ${JSON.stringify(cq.peek().v)} in the select list`);
    }
    if (new Set(outCols.map((c) => c.name)).size !== outCols.length) no("result columns need distinct names (use AS)");
    let where = null, groupBy = [], ob = [], limit = null;
    if (q.eatKw("WHERE")) where = q.expr();
    if (q.eatKw("GROUP")) { q.needKw("BY"); groupBy.push(q.expr()); while (q.eatOp(",")) groupBy.push(q.expr()); }
    if (q.kw("HAVING")) no("HAVING is not in the subset");
    if (q.eatKw("ORDER")) { q.needKw("BY"); for (;;) { const e = q.expr(); const desc = q.eatKw("DESC"); if (!desc) q.eatKw("ASC"); ob.push(`(${e.e}, ${desc})`); if (!q.eatOp(",")) break; } orderBy = true; }
    if (q.eatKw("LIMIT")) { const t = q.peek(); if (t?.t !== "num") no("LIMIT takes an integer literal"); q.i++; limit = t.v; }
    q.done();
    kind = "select";
    lean = `{ distinct := ${distinct}, cols := [${cols.join(", ")}], from_ := [${from.map((f) => `{ table := ${JSON.stringify(f.table)}, «alias» := ${JSON.stringify(f.alias)}, on := ${f.on ? `some ${f.on.e}` : "none"}, left := ${f.left} }`).join(", ")}], where_ := ${where ? `some ${where.e}` : "none"}, groupBy := [${groupBy.map((g) => g.e).join(", ")}], aggregated := ${cq.hasAgg || q.hasAgg}, orderBy := [${ob.join(", ")}], limit := ${limit === null ? "none" : `some ${limit}`} }`;
  } else if (q.kw("INSERT")) {
    q.i++; if (q.eatKw("OR")) no("INSERT OR … is not in the subset (use ON CONFLICT)");
    q.needKw("INTO");
    const table = q.ident(); const t = q.tableOf(table);
    const cols = list(q);
    q.scope = [{ table, alias: table }];
    q.needKw("VALUES"); q.needOp("(");
    const vals = [];
    for (const c of cols) { if (vals.length) q.needOp(","); const v = q.expr(); const col = t.cols.find((x) => x.name === c); if (!col) no(`unknown column ${table}.${c}`); q.unify({ ty: col.type }, v); vals.push(v.e); }
    q.needOp(")");
    let conflict = "OnConflict.abort";
    if (q.eatKw("ON")) {
      q.needKw("CONFLICT"); const target = list(q); q.needKw("DO");
      if (q.eatKw("NOTHING")) conflict = `(OnConflict.nothing [${target.map((x) => JSON.stringify(x)).join(", ")}])`;
      else {
        q.needKw("UPDATE"); q.needKw("SET");
        q.allowExcluded = table;
        const sets = [];
        for (;;) { const c = q.ident(); q.needOp("="); const v = q.expr(); const col = t.cols.find((x) => x.name === c); if (!col) no(`unknown column ${c}`); q.unify({ ty: col.type }, v); sets.push(`(${JSON.stringify(c)}, ${v.e})`); if (!q.eatOp(",")) break; }
        const w = q.eatKw("WHERE") ? q.expr() : null;
        conflict = `(OnConflict.update [${target.map((x) => JSON.stringify(x)).join(", ")}] [${sets.join(", ")}] ${w ? `(some ${w.e})` : "none"})`;
      }
    }
    q.done();
    kind = "stmt";
    lean = `Stmt.insert ${JSON.stringify(table)} [${cols.map((c) => JSON.stringify(c)).join(", ")}] [${vals.join(", ")}] ${conflict}`;
  } else if (q.kw("UPDATE")) {
    q.i++; const table = q.ident(); const t = q.tableOf(table); q.scope = [{ table, alias: table }];
    q.needKw("SET");
    const sets = [];
    for (;;) { const c = q.ident(); q.needOp("="); const v = q.expr(); const col = t.cols.find((x) => x.name === c); if (!col) no(`unknown column ${c}`); q.unify({ ty: col.type }, v); sets.push(`(${JSON.stringify(c)}, ${v.e})`); if (!q.eatOp(",")) break; }
    const w = q.eatKw("WHERE") ? q.expr() : null;
    q.done();
    kind = "stmt";
    lean = `Stmt.update ${JSON.stringify(table)} [${sets.join(", ")}] ${w ? `(some ${w.e})` : "none"}`;
  } else if (q.kw("DELETE")) {
    q.i++; q.needKw("FROM"); const table = q.ident(); q.tableOf(table); q.scope = [{ table, alias: table }];
    const w = q.eatKw("WHERE") ? q.expr() : null;
    q.done();
    kind = "stmt";
    lean = `Stmt.delete ${JSON.stringify(table)} ${w ? `(some ${w.e})` : "none"}`;
  } else no("only SELECT, INSERT, UPDATE, DELETE");
  // a parameter written :name? may be NULL (Option in Lean, T | undefined in bindings)
  // parameters in order of appearance, except :user (the tenant) always first
  const params = [...q.params].sort(([a], [b]) => (a === "user" ? -1 : b === "user" ? 1 : 0));
  return { kind, lean, params: params.map(([n, ty]) => [n, ty ?? "text", q.optParams.has(n)]), orderBy, cols: outCols };
}

// ── main ──────────────────────────────────────────────────────────────────────────────────────
const camelId = (s) => s.replace(/[^A-Za-z0-9_]/g, "_");
const schemaSrc = fs.readFileSync(path.join(dir, "schema.sql"), "utf8");
const querySrc = fs.readFileSync(path.join(dir, "queries.sql"), "utf8");
let tables, queries = [];
const errors = [];
try { tables = parseSchema(schemaSrc); } catch (e) { if (e instanceof SqlReject) { console.error(`✖ schema.sql: ${e.message}`); process.exit(1); } throw e; }
for (const m of querySrc.split(/^--\s*name:\s*/m).slice(1)) {
  const name = m.match(/^(\w+)/)[1];
  // whole-line comments (section headers, notes) are not part of the statement SQLite runs
  const text = m.slice(name.length).split("\n").filter((l) => !/^\s*--/.test(l)).join("\n").trim();
  // what SQLite runs: `:name?` (nullable parameter) is plain `:name` there
  const sql = text.replace(/([:@$][A-Za-z_]\w*)\?/g, "$1");
  try { queries.push({ name, sql, ...parseQuery(text, tables) }); }
  catch (e) { if (e instanceof SqlReject) errors.push(`${name}: ${e.message}`); else throw e; }
}
if (errors.length) { for (const e of errors) console.error("✖ outside the pdd-sql subset:", e); process.exit(1); }

const valLean = (v) => (v === null || v?.k === "null" ? "Value.null" : v.k === "int" ? `(Value.int (${v.v}))` : `(Value.text ${JSON.stringify(v.v)})`);
const tLean = (t) => `{ name := ${JSON.stringify(t.name)}, cols := [${t.cols.map((c) => `{ name := ${JSON.stringify(c.name)}, notNull := ${c.notNull}, default := ${valLean(c.default)} }`).join(", ")}], key := [${t.key.map((k) => JSON.stringify(k)).join(", ")}], rowidKey := ${t.rowidKey}, uniques := [${t.uniques.map((u) => `[${u.map((x) => JSON.stringify(x)).join(", ")}]`).join(", ")}], fks := [${t.fks.map((f) => `{ cols := [${f.cols.map((c) => JSON.stringify(c)).join(", ")}], refTable := ${JSON.stringify(f.refTable)}, refCols := [${f.refCols.map((c) => JSON.stringify(c)).join(", ")}], cascade := ${f.cascade} }`).join(", ")}], checks := [${t.checks.map((c) => c.e).join(", ")}] }`;
const ns = `sql.${path.basename(path.resolve(dir))}`;
const L = [
  `-- GENERATED by tools/pdd-sql from ${path.relative(process.cwd(), dir)}/{schema,queries}.sql. Do not edit.`,
  "import PDD.SQL", "import PDD.Eff", ...(/^--\s*pdd-sql:\s*tenant\s+\w+/m.test(schemaSrc) ? ["import PDD.Tenancy"] : []), `namespace ${ns}`, "open PDD.SQL", "",
  ...tables.map((t) => `def table_${camelId(t.name)} : TableSchema :=\n  ${tLean(t)}\n`),
  `def schema : List TableSchema := [${tables.map((t) => `table_${camelId(t.name)}`).join(", ")}]`, "",
  `def empty : DB := [${tables.map((t) => `(${JSON.stringify(t.name)}, [])`).join(", ")}]`, "",
];
const LKW0 = new Set(["fun", "let", "in", "if", "then", "else", "match", "with", "do", "end", "at", "by", "have", "show", "from", "where", "def", "type", "open", "namespace", "structure", "return", "for", "mut", "true", "false", "Type", "Prop", "some", "none", "instance", "deriving", "to", "try", "catch", "finally", "break", "continue"]);
const pid = (n) => (LKW0.has(n) ? `«${n}»` : n);
for (const q of queries) {
  const ps = q.params.map(([n]) => `(${pid(camelId(n))} : Value)`).join(" ");
  const pl = `[${q.params.map(([n]) => `(${JSON.stringify(n)}, ${pid(camelId(n))})`).join(", ")}]`;
  L.push(`/-- ${q.sql.replace(/\s+/g, " ").replace(/-\/|\/-/g, "")} -/`);
  if (q.kind === "select") L.push(`def ${q.name}_q : Select := ${q.lean}`, `def ${q.name} (db : DB) ${ps} : List Row := runSelect schema db ${pl} ${q.name}_q`, "");
  else L.push(`def ${q.name}_q : Stmt := ${q.lean}`, `def ${q.name} (db : DB) ${ps} : Except String DB := exec schema db ${pl} ${q.name}_q`, "");
}
// typed rows, decoders, typed functions and the query port (language-agnostic: every language
// binding maps its own row types and port interface onto these)
const LKW = LKW0;
const lid = (n) => (LKW.has(n) || !/^[A-Za-z_][A-Za-z0-9_]*$/.test(n) ? `«${n}»` : n);
const tyL = (ty, nn) => { const b = ty === "int" ? "Int" : ty === "blob" ? "(List UInt8)" : "String"; return nn ? b : `(Option ${b})`; };
const dec = (ty, nn) => {
  const k = ty === "int" ? "Int" : ty === "blob" ? "Blob" : "Text";
  return nn ? `Value.as${k}` : `Value.asOpt${k}`;
};
const enc = (ty) => (ty === "int" ? "Value.int" : ty === "blob" ? "Value.blob" : "Value.text");
const encArg = ([n, ty, opt]) => (opt ? `(Option.elim ${lid(camelId(n))} Value.null ${enc(ty)})` : `(${enc(ty)} ${lid(camelId(n))})`);
for (const q of queries) {
  const ps = q.params.map(([n, ty, opt]) => `(${lid(camelId(n))} : ${tyL(ty, !opt)})`).join(" ");
  const args = q.params.map(encArg).join(" ");
  if (q.kind === "select") {
    const R = `${q.name}_Row`;
    L.push(`structure ${R} where`, ...q.cols.map((c) => `  ${lid(c.name)} : ${tyL(c.ty, c.nn)}`), "  deriving DecidableEq, Repr, Inhabited", "");
    const vs = q.cols.map((_, i) => `v${i}`);
    L.push(`def ${R}.decode : Row → Option ${R}`,
      `  | [${vs.join(", ")}] => do`,
      ...q.cols.map((c, i) => `    let x${i} ← ${dec(c.ty, c.nn)} v${i}`),
      `    pure ⟨${q.cols.map((_, i) => `x${i}`).join(", ")}⟩`,
      `  | _ => none`, "");
    L.push(`def ${q.name}_t (db : DB) ${ps} : List ${R} := (${q.name} db ${args}).filterMap ${R}.decode`, "");
  } else {
    L.push(`def ${q.name}_t (db : DB) ${ps} : Except String DB := ${q.name} db ${args}`, "");
  }
}
const fieldTy = (q) => q.params.map(([, ty, opt]) => `${tyL(ty, !opt)} → `).join("") + `PDD.Eff.M σ ${q.kind === "select" ? `(List ${q.name}_Row)` : "Unit"}`;
L.push("/-- The queries as a port: what code in any language calls to reach the database. -/",
  "structure Queries (σ : Type) where", ...queries.map((q) => `  ${lid(q.name)} : ${fieldTy(q)}`), "");
L.push("/-- The port's meaning: each query runs on the database (the state) by PDD.SQL; a write that",
  "violates a constraint fails with SQLite's error, like the real driver. -/",
  "def Queries.ofDB : Queries DB where");
for (const q of queries) {
  const ps = q.params.map(([n]) => lid(camelId(n))).join(" ");
  const lam = ps ? `fun ${ps} => ` : "";
  if (q.kind === "select") L.push(`  ${lid(q.name)} := ${lam}do pure (${q.name}_t (← get) ${ps})`);
  else L.push(`  ${lid(q.name)} := ${lam}do`, `    match ${q.name}_t (← get) ${ps} with`, `    | .ok db => set db`, `    | .error e => throw e`);
}
L.push("");
// Tenant schemas (`-- pdd-sql: tenant <owner column>` in schema.sql): every query must be scoped to
// `:user`; the checks run in Lean (`decide`), and each query gets its isolation theorems from
// PDD.Tenancy, so a query that forgets the owner filter does not build.
const tenant = (schemaSrc.match(/^--\s*pdd-sql:\s*tenant\s+(\w+)/m) ?? [])[1];
if (tenant) {
  const noUser = queries.filter((q) => !q.params.some(([n]) => n === "user"));
  if (noUser.length) { for (const q of noUser) console.error(`✖ tenant schema (${tenant}): query ${q.name} does not take :user, so it cannot be scoped to one user`); process.exit(1); }
  const T = "PDD.SQL.Tenancy", uc = JSON.stringify(tenant);
  L.push(`/-! ## Tenancy: every table is owned by \`${tenant}\`; every query is scoped to \`:user\` -/`, "",
    `theorem tenant_schema : ${T}.tenantSchema schema ${uc} = true := by decide`, "");
  for (const q of queries) {
    const ps = q.params.map(([n]) => `(${pid(camelId(n))} : Value)`).join(" ");
    const args = q.params.map(([n]) => pid(camelId(n))).join(" ");
    const pl = `[${q.params.map(([n]) => `(${JSON.stringify(n)}, ${pid(camelId(n))})`).join(", ")}]`;
    const hps = `(by simp [${T}.paramOf])`;
    if (q.kind === "select") {
      L.push(`theorem ${q.name}_scoped : ${T}.scopedSelect schema ${uc} ${q.name}_q = true := by decide`,
        `/-- Read isolation: ${q.name} returns what it returns on the user's own rows. -/`,
        `theorem ${q.name}_isolated (db : DB) ${ps} :`,
        `    ${q.name} db ${args} = ${q.name} (${T}.restrict schema ${uc} user db) ${args} :=`,
        `  ${T}.select_isolated schema ${uc} user ${pl} ${hps} ${q.name}_q ${q.name}_scoped db`, "");
    } else {
      L.push(`theorem ${q.name}_scoped : ${T}.scopedStmt schema ${uc} ${q.name}_q = true := by decide`,
        `/-- Write isolation: ${q.name} never changes another user's rows. -/`,
        `theorem ${q.name}_others (db db' : DB) ${ps} (h : ${q.name} db ${args} = .ok db') (t : String) :`,
        `    ${T}.theirs schema ${uc} user db' t = ${T}.theirs schema ${uc} user db t :=`,
        `  ${T}.exec_others schema ${uc} user ${pl} tenant_schema ${hps} ${q.name}_q ${q.name}_scoped db db' h t`, "");
      const thm = q.lean.startsWith("Stmt.insert") ? "insert_isolated" : q.lean.startsWith("Stmt.delete") ? "delete_isolated" : null;
      if (thm) L.push(`/-- No oracle: ${q.name}'s outcome for the user is the same on the user's own rows alone. -/`,
        `theorem ${q.name}_isolated (db : DB) ${ps} :`,
        `    ${T}.SameFor schema ${uc} user (${q.name} db ${args}) (${q.name} (${T}.restrict schema ${uc} user db) ${args}) :=`,
        `  ${T}.${thm} schema ${uc} user ${pl} tenant_schema ${hps} _ _ ${thm === "insert_isolated" ? "_ _ " : ""}${q.name}_scoped db`, "");
    }
  }
}
L.push(`end ${ns}`, "");
// language-neutral description for bindings (tools/pdd-sql/bind-*.mjs)
fs.mkdirSync(path.join(process.cwd(), ".lake"), { recursive: true });
fs.writeFileSync(path.join(process.cwd(), ".lake", `sql-${path.basename(path.resolve(dir))}.json`), JSON.stringify({
  ns, leanModule, queries: queries.map((q) => ({ name: q.name, kind: q.kind, sql: q.sql, params: q.params, cols: q.cols })),
}, null, 1));
// generated Lean goes to the unit holding sql/<db> (lib/<name> or examples/<name>)
const genPath = path.join(path.resolve(dir, "..", ".."), ...leanModule.split(".")) + ".lean";
fs.mkdirSync(path.dirname(genPath), { recursive: true });
fs.writeFileSync(genPath, L.join("\n"));
console.log(`▶ ${path.basename(dir)}: ${tables.length} tables, ${queries.length} queries → ${path.relative(process.cwd(), genPath)}`);

// ── differential check against SQLite ─────────────────────────────────────────────────────────
if (checkN > 0) {
  let seed = 4242;
  const rnd = () => ((seed = (seed * 1103515245 + 12345) & 0x7fffffff) / 0x7fffffff);
  const pick = (xs) => xs[Math.floor(rnd() * xs.length)];
  const TXT = ["a", "b", "c", "", "u1", "u2"];
  const genVal = (ty, nullable) =>
    nullable && rnd() < 0.15 ? null
    : ty === "int" ? BigInt(Math.floor(rnd() * 9) - 2)
    : ty === "blob" ? Buffer.from(Array.from({ length: Math.floor(rnd() * 4) }, () => pick([0, 1, 127, 128, 255])))
    : pick(TXT);
  // tables in foreign-key order
  const order = [];
  const visit = (t, stack = new Set()) => { if (order.includes(t) || stack.has(t)) return; stack.add(t); for (const f of t.fks) visit(tables.find((x) => x.name === f.refTable), stack); order.push(t); };
  tables.forEach((t) => visit(t));
  const lines = [`import ${leanModule}`, `open PDD.SQL ${ns}`, ""];
  const show = (v) => (v === null ? "Value.null" : typeof v === "bigint" ? `(Value.int (${v}))`
    : v instanceof Uint8Array ? `(Value.blob [${[...v].join(", ")}])` : `(Value.text ${JSON.stringify(v)})`);
  const showRows = (rs) => `[${rs.map((r) => `[${r.map(show).join(", ")}]`).join(", ")}]`;
  const norm = (v) => (typeof v === "number" ? BigInt(v) : v instanceof Uint8Array ? Buffer.from(v) : v);
  let cases = 0;
  for (let k = 0; k < checkN; k++) {
    const db = new DatabaseSync(":memory:");
    db.exec("PRAGMA foreign_keys = ON");
    db.exec(schemaSrc);
    const data = new Map();
    for (const t of order) {
      const rows = [];
      const n = Math.floor(rnd() * 5);
      for (let r = 0; r < n; r++) {
        const row = t.cols.map((c) => genVal(c.type, !c.notNull && !t.key.includes(c.name)));
        // each foreign key mostly points at one random parent row (all its columns); otherwise random values
        for (const fk of t.fks) {
          const parent = data.get(fk.refTable) ?? [];
          const pt = tables.find((x) => x.name === fk.refTable);
          const pr = parent.length && rnd() < 0.85 ? parent[Math.floor(rnd() * parent.length)] : null;
          if (pr) fk.cols.forEach((c, i) => { row[t.cols.findIndex((x) => x.name === c)] = pr[pt.cols.findIndex((x) => x.name === fk.refCols[i])]; });
        }
        try {
          db.prepare(`INSERT INTO ${t.name} (${t.cols.map((c) => c.name).join(", ")}) VALUES (${t.cols.map(() => "?").join(", ")})`).run(...row);
          rows.push(row);
        } catch { /* violates a constraint: not part of this state */ }
      }
      data.set(t.name, rows);
    }
    const dbLean = `[${tables.map((t) => `(${JSON.stringify(t.name)}, ${showRows(data.get(t.name) ?? [])})`).join(", ")}]`;
    const dump = () => tables.map((t) => [t.name, db.prepare(`SELECT ${t.cols.map((c) => c.name).join(", ")} FROM ${t.name}`).all().map((r) => t.cols.map((c) => norm(r[c.name])))]);
    for (const q of queries) {
      const args = q.params.map(([, ty]) => genVal(ty, rnd() < 0.1));
      const bindArgs = Object.fromEntries(q.params.map(([n], i) => [n, args[i]]));
      const call = `(${q.name} ${dbLean} ${args.map(show).join(" ")})`;
      if (q.kind === "select") {
        const res = db.prepare(q.sql).all(bindArgs).map((r) => Object.values(r).map(norm));
        lines.push(`#guard canonRows ${call} == canonRows ${showRows(res)}`);
        // every row decodes to the typed row (the nullability pdd-sql inferred is right)
        lines.push(`#guard (${q.name}_t ${dbLean} ${q.params.map(([, ty], i) => (args[i] === null ? null : ty === "int" ? `(${args[i]})` : JSON.stringify(args[i]))).every((x) => x !== null) ? q.params.map(([, ty], i) => (ty === "int" ? `(${args[i]} : Int)` : ty === "blob" ? `([${[...args[i]].join(", ")}] : List UInt8)` : JSON.stringify(args[i]))).join(" ") : "__skip__"}).length == ${res.length}`.replace(/^#guard .*__skip__.*$/, "-- (a NULL argument: the typed function takes non-null values)"));
      } else {
        db.exec("SAVEPOINT s");
        let after = null;
        try { db.prepare(q.sql).run(bindArgs); after = dump(); } catch { after = null; }
        db.exec("ROLLBACK TO s; RELEASE s");
        lines.push(after === null
          ? `#guard match ${call} with | .error _ => true | .ok _ => false`
          : `#guard match ${call} with | .ok d => canonDB d == canonDB [${after.map(([t, rs]) => `(${JSON.stringify(t)}, ${showRows(rs)})`).join(", ")}] | .error _ => false`);
      }
      cases++;
    }
    db.close();
  }
  const cp = path.join(process.cwd(), ".lake", "sql-check", `${leanModule.split(".").at(-1)}.lean`);
  fs.mkdirSync(path.dirname(cp), { recursive: true });
  fs.writeFileSync(cp, lines.join("\n") + "\n");
  execFileSync("lake", ["build", leanModule], { stdio: "inherit" });
  const out = (() => { try { return execFileSync("lake", ["env", "lean", cp], { encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] }); } catch (e) { return (e.stdout ?? "") + (e.stderr ?? ""); } })();
  const fails = out.split("\n").filter((l) => /error/.test(l) && !/module system/.test(l));
  if (fails.length) { console.log(fails.slice(0, 12).join("\n")); console.log(`✖ ${fails.length} of ${cases} cases: Lean (PDD.SQL) and SQLite disagree`); process.exit(1); }
  console.log(`  ✔ SQLite ≡ PDD.SQL on ${cases} random cases (${checkN} databases × ${queries.length} queries)`);
}

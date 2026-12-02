// The pdd-ts regex subset: parse a JavaScript regex literal into PDD.Regex.Re (as a Lean term).
// Subset: characters, escapes (\d \D \w \W \s \S \t \n \r \v \f \uXXXX, escaped punctuation),
// classes [..] / [^..] with ranges and \d\w\s, `.`, groups (…) and (?:…), alternation, quantifiers
// * + ? {n} {n,} {n,m} (lazy `?` allowed: same result for .test), ^ at the start and $ at the end,
// flag `i` (ASCII case folding). Not in the subset (rejected with a reason): lookaround,
// backreferences, \b, named groups, flags g/y/m/s/u/d, anchors elsewhere.

export class RegexReject extends Error {}
const no = (msg) => { throw new RegexReject(msg); };

const JS_SPACE = [9, 10, 11, 12, 13, 32, 160, 5760, 8192, 8193, 8194, 8195, 8196, 8197, 8198, 8199, 8200, 8201, 8202, 8232, 8233, 8239, 8287, 12288, 65279];
const R = (lo, hi = lo) => [typeof lo === "string" ? lo.codePointAt(0) : lo, typeof hi === "string" ? hi.codePointAt(0) : hi];
const DIGIT = [R("0", "9")], WORD = [R("0", "9"), R("A", "Z"), R("_"), R("a", "z")], SPACE = JS_SPACE.map((c) => R(c));
const LINE_TERM = [R(10), R(13), R(8232), R(8233)];
const MAX_REPEAT = 32;

/** Parse `/source/flags` → { re, anchorStart, anchorEnd } (re: AST). */
export function parseRegex(literal) {
  const m = literal.match(/^\/(.*)\/([a-z]*)$/s);
  if (!m) no("not a regex literal");
  let [, src, flags] = m;
  for (const f of flags) if (f !== "i") no(`flag \`${f}\` is not in the subset (only i; g/y make .test stateful)`);
  const fold = flags.includes("i");
  let anchorStart = false, anchorEnd = false;
  if (src.startsWith("^")) { anchorStart = true; src = src.slice(1); }
  if (src.endsWith("$") && !src.endsWith("\\$")) { anchorEnd = true; src = src.slice(0, -1); }
  let i = 0;
  const peek = () => src[i], eof = () => i >= src.length;
  const cls = (ranges, neg = false) => ({ t: "cls", ranges, neg, fold });
  const seq = (a, b) => (a.t === "eps" ? b : b.t === "eps" ? a : { t: "seq", a, b });
  const alt = (a, b) => ({ t: "alt", a, b });
  const star = (a) => ({ t: "star", a });
  const EPS = { t: "eps" };

  function parseAlt(depth) {
    let r = parseSeq(depth);
    while (peek() === "|") {
      if (depth === 0 && (anchorStart || anchorEnd)) no("anchors with a top-level | apply to one branch only; group it: ^(a|b)$");
      i++; r = alt(r, parseSeq(depth));
    }
    return r;
  }
  function parseSeq(depth) {
    let r = EPS;
    while (!eof() && peek() !== "|" && peek() !== ")") r = seq(r, parseQuant(depth));
    return r;
  }
  function parseQuant(depth) {
    const a = parseAtom(depth);
    if (eof()) return a;
    let lo, hi;
    const c = peek();
    if (c === "*") { i++; lo = 0; hi = Infinity; }
    else if (c === "+") { i++; lo = 1; hi = Infinity; }
    else if (c === "?") { i++; lo = 0; hi = 1; }
    else if (c === "{") {
      const q = src.slice(i).match(/^\{(\d+)(,(\d*))?\}/);
      if (!q) return a; // a literal "{" in JS (Annex B)
      i += q[0].length; lo = +q[1]; hi = q[2] === undefined ? lo : q[3] === "" ? Infinity : +q[3];
      if (hi < lo) no("{n,m} with m < n");
      if (lo > MAX_REPEAT || (hi !== Infinity && hi > MAX_REPEAT)) no(`repetition counts above ${MAX_REPEAT} are not in the subset`);
    } else return a;
    if (peek() === "?") i++; // lazy: same language
    let r = EPS;
    for (let k = 0; k < lo; k++) r = seq(r, a);
    if (hi === Infinity) return seq(r, star(a));
    for (let k = lo; k < hi; k++) r = seq(r, alt(a, EPS));
    return r;
  }
  function escape(inClass) {
    const c = src[i++];
    if (c === undefined) no("trailing backslash");
    switch (c) {
      case "d": return { ranges: DIGIT };
      case "w": return { ranges: WORD };
      case "s": return { ranges: SPACE };
      case "D": case "W": case "S":
        if (inClass) no(`\\${c} inside a class is not in the subset`);
        return { ranges: c === "D" ? DIGIT : c === "W" ? WORD : SPACE, neg: true };
      case "t": return { ranges: [R(9)] };
      case "n": return { ranges: [R(10)] };
      case "r": return { ranges: [R(13)] };
      case "v": return { ranges: [R(11)] };
      case "f": return { ranges: [R(12)] };
      case "x": {
        const h = src.slice(i, i + 2);
        if (!/^[0-9a-fA-F]{2}$/.test(h)) no("\\x needs 2 hex digits");
        i += 2; return { ranges: [R(parseInt(h, 16))] };
      }
      case "u": {
        const h = src.slice(i, i + 4);
        if (!/^[0-9a-fA-F]{4}$/.test(h)) no("\\u needs 4 hex digits");
        i += 4; return { ranges: [R(parseInt(h, 16))] };
      }
      case "b": if (inClass) return { ranges: [R(8)] }; no("\\b (word boundary) is not in the subset");
      case "B": no("\\B is not in the subset");
      default:
        if (/[0-9]/.test(c)) no("backreferences are not in the subset");
        if (/[A-Za-z]/.test(c)) no(`escape \\${c} is not in the subset`);
        return { ranges: [R(c)] };
    }
  }
  function parseClass() {
    i++; // [
    let neg = false;
    if (peek() === "^") { neg = true; i++; }
    const ranges = [];
    let first = true;
    while (!eof() && (peek() !== "]" || first && false)) {
      first = false;
      let lo;
      if (peek() === "\\") { i++; const e = escape(true); if (e.ranges.length !== 1 || e.ranges[0][0] !== e.ranges[0][1]) { ranges.push(...e.ranges); continue; } lo = e.ranges[0][0]; }
      else lo = src.codePointAt(i++);
      if (peek() === "-" && src[i + 1] !== undefined && src[i + 1] !== "]") {
        i++;
        let hi;
        if (peek() === "\\") { i++; const e = escape(true); if (e.ranges.length !== 1 || e.ranges[0][0] !== e.ranges[0][1]) no("a range end must be one character"); hi = e.ranges[0][0]; }
        else hi = src.codePointAt(i++);
        if (hi < lo) no("range out of order");
        ranges.push([lo, hi]);
      } else ranges.push([lo, lo]);
    }
    if (peek() !== "]") no("unterminated class");
    i++;
    return cls(ranges, neg);
  }
  function parseAtom(depth) {
    const c = peek();
    if (c === "(") {
      i++;
      if (src.startsWith("?:", i)) i += 2;
      else if (peek() === "?") no("lookaround and named groups are not in the subset");
      const r = parseAlt(depth + 1);
      if (peek() !== ")") no("unbalanced (");
      i++;
      return r;
    }
    if (c === "[") return parseClass();
    if (c === ".") { i++; return cls(LINE_TERM, true); }
    if (c === "\\") { i++; const e = escape(false); return cls(e.ranges, !!e.neg); }
    if (c === "^" || c === "$") no("anchors are only allowed at the very start/end");
    if (c === "*" || c === "+" || c === "?") no("nothing to repeat");
    if (c === ")") no("unbalanced )");
    const cp = src.codePointAt(i);
    i += cp > 0xffff ? 2 : 1;
    return cls([[cp, cp]]);
  }
  const re = parseAlt(0);
  if (!eof()) no(`unexpected \`${peek()}\``);
  return { re, anchorStart, anchorEnd };
}

const ch = (cp) => `(Char.ofNat ${cp})`;
/** The AST as a Lean term of type PDD.Regex.Re. */
export function reToLean(r) {
  switch (r.t) {
    case "eps": return "PDD.Regex.Re.eps";
    case "cls": return `(PDD.Regex.Re.cls { neg := ${r.neg}, ranges := [${r.ranges.map(([a, b]) => `(${ch(a)}, ${ch(b)})`).join(", ")}], fold := ${r.fold} })`;
    case "seq": return `(PDD.Regex.Re.seq ${reToLean(r.a)} ${reToLean(r.b)})`;
    case "alt": return `(PDD.Regex.Re.alt ${reToLean(r.a)} ${reToLean(r.b)})`;
    case "star": return `(PDD.Regex.Re.star ${reToLean(r.a)})`;
  }
  throw new Error(`bad regex node ${r.t}`);
}

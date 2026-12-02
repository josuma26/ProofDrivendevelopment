// Parsers in the style of finance-dashboard's forms.ts / p2p.ts, inside the pdd-ts subset.
const PLAIN_AMOUNT = /^\d+(\.\d{1,2})?$/;
const P2P_APP = /(venmo|zelle|cash ?app|square cash|paypal)/i;
const HEX_COLOR = /^#[0-9a-fA-F]{6}$/;
const PERSON = /^[A-Za-z][A-Za-z\x27.-]+( [A-Za-z][A-Za-z\x27.-]*){1,2}$/;

/** Is this a plain non-negative amount with at most two decimals ("12", "12.5")? */
export function isPlainAmount(s: string): boolean {
  return PLAIN_AMOUNT.test(s.trim());
}

export function mentionsP2PApp(description: string): boolean {
  return P2P_APP.test(description);
}

export function isHexColor(s: string): boolean {
  return HEX_COLOR.test(s);
}

export function looksLikePerson(s: string): boolean {
  return PERSON.test(s.trim()) && !/(transfer|deposit|payment|bank)/i.test(s);
}

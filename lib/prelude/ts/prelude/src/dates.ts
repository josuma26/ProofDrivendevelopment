// Dates for provable code (recipe R5 inject-time): no `Date`, no ambient time zone.
// LocalDate = days since 1970-01-01 (proleptic Gregorian calendar); Instant = milliseconds since
// 1970-01-01T00:00:00Z. Conversions use H. Hinnant's civil-calendar algorithms (integer only).

export type LocalDate = { readonly day: bigint };
export type Instant = { readonly ms: bigint };
export type Ymd = { readonly y: bigint; readonly m: bigint; readonly d: bigint };

/** Division rounding toward −∞ (bigint `/` rounds toward 0); 0 when b ≤ 0. */
export function floorDiv(a: bigint, b: bigint): bigint {
  if (b <= 0n) {
    return 0n;
  }
  const q = a / b;
  return a % b < 0n ? q - 1n : q;
}

/** Remainder with the sign of b (0 ≤ r < b for b > 0). */
export function floorMod(a: bigint, b: bigint): bigint {
  return a - floorDiv(a, b) * b;
}

export function isLeapYear(y: bigint): boolean {
  return floorMod(y, 4n) === 0n && (floorMod(y, 100n) !== 0n || floorMod(y, 400n) === 0n);
}

/** Days in month m (1–12) of year y; 0 for an invalid month. */
export function daysInMonth(y: bigint, m: bigint): bigint {
  if (m === 2n) {
    return isLeapYear(y) ? 29n : 28n;
  }
  if (m === 4n || m === 6n || m === 9n || m === 11n) {
    return 30n;
  }
  return m >= 1n && m <= 12n ? 31n : 0n;
}

export function isValidYmd(v: Ymd): boolean {
  return v.m >= 1n && v.m <= 12n && v.d >= 1n && v.d <= daysInMonth(v.y, v.m);
}

/** Days since 1970-01-01 of a calendar date (Hinnant, days_from_civil). */
export function fromYmd(v: Ymd): LocalDate {
  const y = v.m <= 2n ? v.y - 1n : v.y;
  const era = floorDiv(y, 400n);
  const yoe = y - era * 400n;
  const mp = v.m > 2n ? v.m - 3n : v.m + 9n;
  const doy = (153n * mp + 2n) / 5n + v.d - 1n;
  const doe = yoe * 365n + yoe / 4n - yoe / 100n + doy;
  return { day: era * 146097n + doe - 719468n };
}

/** The calendar date of a day number (Hinnant, civil_from_days). */
export function toYmd(t: LocalDate): Ymd {
  const z = t.day + 719468n;
  const era = floorDiv(z, 146097n);
  const doe = z - era * 146097n;
  const yoe = (doe - doe / 1460n + doe / 36524n - doe / 146096n) / 365n;
  const doy = doe - (365n * yoe + yoe / 4n - yoe / 100n);
  const mp = (5n * doy + 2n) / 153n;
  const d = doy - (153n * mp + 2n) / 5n + 1n;
  const m = mp < 10n ? mp + 3n : mp - 9n;
  const y = yoe + era * 400n;
  return { y: m <= 2n ? y + 1n : y, m: m, d: d };
}

export function addDays(t: LocalDate, n: bigint): LocalDate {
  return { day: t.day + n };
}

/** Same day n months later, clamped to the month's last day (Jan 31 + 1 month = Feb 28/29). */
export function addMonths(t: LocalDate, n: bigint): LocalDate {
  const v = toYmd(t);
  const k = v.y * 12n + (v.m - 1n) + n;
  const y = floorDiv(k, 12n);
  const m = floorMod(k, 12n) + 1n;
  const last = daysInMonth(y, m);
  return fromYmd({ y: y, m: m, d: v.d < last ? v.d : last });
}

/** The last day of t's month. */
export function monthEnd(t: LocalDate): LocalDate {
  const v = toYmd(t);
  return fromYmd({ y: v.y, m: v.m, d: daysInMonth(v.y, v.m) });
}

/** 0 = Sunday … 6 = Saturday (1970-01-01 was a Thursday). */
export function dayOfWeek(t: LocalDate): bigint {
  return floorMod(t.day + 4n, 7n);
}

/** The local calendar date of an instant, at a UTC offset in minutes (e.g. −300 for UTC−5). */
export function localDate(at: Instant, offsetMinutes: bigint): LocalDate {
  return { day: floorDiv(at.ms + offsetMinutes * 60000n, 86400000n) };
}

function pad(n: bigint, width: string): string {
  return width === "4" ? String(n).padStart(4, "0") : String(n).padStart(2, "0");
}

/** YYYY-MM-DD (years 0–9999). */
export function iso(t: LocalDate): string {
  const v = toYmd(t);
  return `${pad(v.y, "4")}-${pad(v.m, "2")}-${pad(v.d, "2")}`;
}

function digit(c: string): bigint | undefined {
  return c === "0" ? 0n : c === "1" ? 1n : c === "2" ? 2n : c === "3" ? 3n : c === "4" ? 4n
    : c === "5" ? 5n : c === "6" ? 6n : c === "7" ? 7n : c === "8" ? 8n : c === "9" ? 9n : undefined;
}

function num2(a: string, b: string): bigint | undefined {
  const x = digit(a);
  const y = digit(b);
  return x === undefined ? undefined : y === undefined ? undefined : x * 10n + y;
}

/** Parses YYYY-MM-DD; undefined for anything else or an invalid date. */
export function parseIso(s: string): LocalDate | undefined {
  const hi = num2(s.slice(0, 1), s.slice(1, 2));
  const lo = num2(s.slice(2, 3), s.slice(3, 4));
  const m = num2(s.slice(5, 6), s.slice(6, 7));
  const d = num2(s.slice(8, 9), s.slice(9, 10));
  if (s.slice(4, 5) !== "-" || s.slice(7, 8) !== "-" || s.slice(10) !== "") {
    return undefined;
  }
  if (hi === undefined) {
    return undefined;
  }
  if (lo === undefined) {
    return undefined;
  }
  if (m === undefined) {
    return undefined;
  }
  if (d === undefined) {
    return undefined;
  }
  const v: Ymd = { y: hi * 100n + lo, m: m, d: d };
  return isValidYmd(v) ? fromYmd(v) : undefined;
}

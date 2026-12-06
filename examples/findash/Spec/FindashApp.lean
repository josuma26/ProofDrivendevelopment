import PDD
import Gen.TS.FindashApp
import Gen.TS.FindashAppTesting
import Mathlib.Data.List.Dedup
/-!
# Spec: findash_app — finance-dashboard's own core code (src/core)

Statements about the code that runs in maxly/finance-dashboard (extracted by pdd-ts from
`src/core/`, linked as ts/findash_app), not about a model. Proofs: `proofs/Proofs/FindashApp.lean`.
-/
open PDD ts.findash_app

namespace Spec.FindashApp

/-- A1 (Q1): closed accounts change none of the dashboard's totals or its allocation. -/
@[req "findash_app#A1"]
def A1 : Prop := ∀ accts : List Holdings, portfolio accts = portfolio (accts.filter fun a => !a.closed)

/-- A2 (Q7): allocation slices plus the offset add up exactly to assets. -/
@[req "findash_app#A2"]
def A2 : Prop := ∀ accts : List Holdings,
  ((portfolio accts).allocation.map (·.cents)).sum + (portfolio accts).allocationOffset = (portfolio accts).assets

/-- A3 (Q9): only connections owning an open brokerage/retirement account are refreshed. -/
@[req "findash_app#A3"]
def A3 : Prop := ∀ (ids : List String) (accts : List LinkedAccount), ∀ i ∈ investmentItemIds ids accts,
  ∃ a ∈ accts, a.itemId = some i ∧ a.closed = false ∧ (a.type = .brokerage ∨ a.type = .retirement)

/-- S1 (Q2): a sync never loses a transaction of a known account. -/
@[req "findash_app#S1"]
def S1 : Prop := ∀ (known : List String) (added modified : List TxnRef) (removed : List String),
  ∀ t ∈ added, t.accountId ∈ known →
    t ∈ (planTxnChanges known added modified removed).upserts ∧
    (t.id ∉ removed → t.id ∉ (planTxnChanges known added modified removed).deletes)

/-- S2 (Q10, same sync): a posted charge takes over its pending charge's edits, which are not parked. -/
@[req "findash_app#S2"]
def S2 : Prop := ∀ (known : List String) (added modified : List TxnRef) (removed : List String),
  ∀ t ∈ added, t.accountId ∈ known → pendingOf t ≠ "" →
    ({ «from» := pendingOf t, «to» := t.id } : Carry) ∈ (planTxnChanges known added modified removed).carries ∧
    pendingOf t ∉ (planTxnChanges known added modified removed).parks

/-- S3 (Q10, later sync): a removed charge whose posted charge has not arrived keeps its edits (parked). -/
@[req "findash_app#S3"]
def S3 : Prop := ∀ (known : List String) (added modified : List TxnRef) (removed : List String),
  ∀ id ∈ removed, (∀ c ∈ (planTxnChanges known added modified removed).carries, c.«from» ≠ id) →
    id ∈ (planTxnChanges known added modified removed).parks

/-- R1 (Q3): manual edits win: rules leave a manual override as it is and add no tags. -/
@[req "findash_app#R1"]
def R1 : Prop := ∀ (rules : List RuleSpec) (t : TxnText) (o : Override), o.byRule = false →
  (runRules rules t (some o)).override = some o ∧ (runRules rules t (some o)).tags = []

/-- R2 (Q3): rules never un-exclude: `excluded` never decreases. -/
@[req "findash_app#R2"]
def R2 : Prop := ∀ (rules : List RuleSpec) (t : TxnText) (o o' : Override),
  (runRules rules t (some o)).override = some o' → o.excluded ≤ o'.excluded

/-- R3 (Q3): without edits, the result is excluded exactly when some matching rule excludes. -/
@[req "findash_app#R3"]
def R3 : Prop := ∀ (rules : List RuleSpec) (t : TxnText) (o : Override),
  (runRules rules t none).override = some o →
    (0 < o.excluded ↔ ∃ r ∈ rules, ruleMatches r t = true ∧ 0 < r.excluded)

/-- S4 (Q2, the writes): writing one sync's plan for a user through the checked queries keeps every
added transaction of a known account that the sync did not remove, as that user's row. (The shell
carries and parks edits between the two writes with its own SQL, which does not touch
`transactions`: trusted, G21.) -/
@[req "findash_app#S4"]
def S4 : Prop := ∀ (user : String) (known : List String) (added modified : List TxnRef) (removed : List String)
    (db db' : PDD.SQL.DB),
  "transactions" ∈ db.map Prod.fst →
  PDD.Eff.run (do
      writeUpserts sql.findash_app.Queries.ofDB user (planTxnChanges known added modified removed)
      writeDeletes sql.findash_app.Queries.ofDB user (planTxnChanges known added modified removed)) db = .ok ((), db') →
  ∀ t ∈ added, t.accountId ∈ known → t.id ∉ removed →
    ∃ r ∈ PDD.SQL.rowsOf db' "transactions", PDD.SQL.getCol sql.findash_app.table_transactions r "id" = .text t.id ∧
      PDD.SQL.getCol sql.findash_app.table_transactions r "user_id" = .text user

/-- Q4: a split charge never counts for more money out than the charge (the `shownAmount` query,
the same expression as the app's `v_txns` view). -/
@[req "findash_app#Q4"]
def Q4 : Prop := ∀ (db : PDD.SQL.DB) (user : String) (r : sql.findash_app.shownAmount_Row),
  r ∈ sql.findash_app.shownAmount_t db user →
  ∀ a, r.amount_cents = some a → r.original_cents < 0 → r.original_cents ≤ a

/-- M1: a Plaid snapshot records exactly the accounts with some balance, with the balance Plaid
reports (current, else available); an account with no balance is left out. -/
@[req "findash_app#M1"]
def M1 : Prop := ∀ (accts : List PlaidAccountIn) (hs : List HoldingIn),
  (∀ a ∈ snapshotAccounts accts hs, ∃ p ∈ accts, hasBalance p = true ∧ a.accountId = p.accountId ∧
      a.balanceCents = (match p.currentCents with | some c => c | none => p.availableCents.getD 0)) ∧
  (∀ p ∈ accts, hasBalance p = true → ∃ a ∈ snapshotAccounts accts hs, a.accountId = p.accountId) ∧
  (∀ p ∈ accts, hasBalance p = true ↔ (p.currentCents.isSome ∨ p.availableCents.isSome))

/-- M2: merged positions: the value is the sum of the merged holdings' values, the cost basis
their sum when every one has a basis and unknown otherwise; every holding is in a merged position. -/
@[req "findash_app#M2"]
def M2 : Prop := ∀ hs : List HoldingIn,
  (∀ g ∈ mergeHoldings hs,
    g.valueCents = ((hs.filter (samePosition g ·)).map (·.valueCents)).sum ∧
    ((∀ h ∈ hs.filter (samePosition g ·), h.basisCents.isSome) →
      g.basisCents = some ((hs.filter (samePosition g ·)).map (·.basisCents.getD 0)).sum) ∧
    ((∃ h ∈ hs.filter (samePosition g ·), h.basisCents = none) → g.basisCents = none)) ∧
  (∀ h ∈ hs, ∃ g ∈ mergeHoldings hs, samePosition g h = true)

/-- M3: money out is stored negative; paying your own card is its own category. -/
@[req "findash_app#M3"]
def M3 : Prop := ∀ t : PlaidTxnIn,
  (toTxnRef t).amountCents = - t.plaidAmountCents ∧
  (t.detailedCategory = some "LOAN_PAYMENTS_CREDIT_CARD_PAYMENT" → (toTxnRef t).category = some "CREDIT_CARD_PAYMENT") ∧
  (t.detailedCategory ≠ some "LOAN_PAYMENTS_CREDIT_CARD_PAYMENT" → (toTxnRef t).category = t.primaryCategory)

/-- MS1: spending, as the design defines it (the five categories written out here, not taken from
the code): money out of non-excluded transactions outside income, transfers, loan and card
payments, minus person-to-person money coming back. -/
@[req "findash_app#MS1"]
def MS1 : Prop := ∀ (ts : List PeriodTxn) (e : List Expected),
  let outside := fun t : PeriodTxn => categoryOf t ∉ ["INCOME", "TRANSFER_IN", "TRANSFER_OUT", "LOAN_PAYMENTS", "CREDIT_CARD_PAYMENT"]
  (monthFigures ts e).spent =
    ((ts.filter fun t => !t.excluded ∧ outside t ∧ t.amountCents < 0).map (- ·.amountCents)).sum -
    ((ts.filter fun t => !t.excluded ∧ categoryOf t = "P2P" ∧ 0 < t.amountCents).map (·.amountCents)).sum

/-- MS2: an excluded transaction counts nowhere in the month's figures. -/
@[req "findash_app#MS2"]
def MS2 : Prop := ∀ (ts : List PeriodTxn) (e : List Expected),
  monthFigures ts e = monthFigures (ts.filter fun t => !t.excluded) e

/-- MS3: spending by category adds up exactly to the month's spending. -/
@[req "findash_app#MS3"]
def MS3 : Prop := ∀ (ts : List PeriodTxn) (e : List Expected),
  ((monthFigures ts e).categories.map (·.spentCents)).sum = (monthFigures ts e).spent

/-- MS4: what's left, and saved as the savings transactions listed for it minus bills due from savings. -/
@[req "findash_app#MS4"]
def MS4 : Prop := ∀ (ts : List PeriodTxn) (e : List Expected),
  let f := monthFigures ts e
  f.left = f.incomeReceived + f.incomeExpected - f.spent - f.stillDue - f.saved - f.invested ∧
  f.savingsIds = (ts.filter isSavingsFlow).map (·.id) ∧
  f.saved = ((ts.filter isSavingsFlow).map (·.amountCents)).sum - f.dueFromSavings

/-- Q6 (the month): every drill-down adds up exactly to the figure it opens: its total is the
listed rows with their sign plus its adjustments, and that is the month's figure. -/
@[req "findash_app#Q6"]
def Q6 : Prop := ∀ (ts : List PeriodTxn) (e : List Expected) (part : MonthPart),
  let d := monthDrill ts e part
  d.total = d.sign * d.rowCents.sum + d.adjustments.sum ∧
  d.total = figureOf (monthFigures ts e) part

/-- SP1: spending over a day or a month (budget page, cash flow, calendar, alerts) is the month
view's spending on the transactions of that day or month: one definition everywhere. -/
@[req "findash_app#SP1"]
def SP1 : Prop := ∀ (ts : List PeriodTxn) (p : String),
  spentIn ts p = (monthFigures (ts.filter fun t => PDD.Str.startsWith t.date p) []).spent

/-- SP2: spending by merchant adds up exactly to spending. -/
@[req "findash_app#SP2"]
def SP2 : Prop := ∀ ts : List PeriodTxn,
  ((byMerchant ts).map (·.spentCents)).sum = (monthFigures ts []).spent

/-- SP3: the suggested budget is the three-month average rounded up to a multiple of $10. -/
@[req "findash_app#SP3"]
def SP3 : Prop := ∀ s : Int,
  suggestedBudget s % 1000 = 0 ∧ s ≤ 3 * suggestedBudget s ∧ 3 * (suggestedBudget s - 1000) < s

/-- SP4: the large-charge alert lists exactly the spending transactions of at least the amount. -/
@[req "findash_app#SP4"]
def SP4 : Prop := ∀ (ts : List PeriodTxn) (m : Int) (t : PeriodTxn),
  t ∈ largeCharges ts m ↔ t ∈ ts ∧ isSpending t = true ∧ m ≤ - t.amountCents

/-- AD (Q6 for accounts): the accounts drill adds up exactly, and to the dashboard's figures. -/
@[req "findash_app#AD"]
def AD : Prop := ∀ accts : List Holdings,
  (∀ f, (accountsDrill accts f).total = (accountsDrill accts f).cents.sum) ∧
  (accountsDrill accts .all).total = (portfolio accts).netWorth ∧
  (accountsDrill accts .assets).total = (portfolio accts).assets ∧
  (accountsDrill accts .liabilities).total = (portfolio accts).liabilities

/-- H1: net worth history has one point per day, in date order. -/
@[req "findash_app#H1"]
def H1 : Prop := ∀ (rows : List HistBalance) (cls : List Closure),
  List.Pairwise (fun p q => p.day < q.day) (netWorthHistory rows cls)

/-- An account's latest balance after the events `es`: its last recorded balance, or nothing once
its last event is a closure (or it has no events). -/
def latestAfter (es : List HistEvent) (a : String) : Option Int :=
  es.foldl (fun m e => if e.accountId = a then (if e.isClosure then none else some e.cents) else m) none

/-- Net worth after the events `es`: the sum, over the accounts that appear, of their latest balance. -/
def nwAfter (es : List HistEvent) : Int :=
  ((es.map (·.accountId)).dedup.map fun a => (latestAfter es a).getD 0).sum

/-- H2: each day's point is the net worth right after an event of that day, and every later event
of that day leaves the net worth unchanged (so the point is the day's closing net worth). -/
@[req "findash_app#H2"]
def H2 : Prop := ∀ (rows : List HistBalance) (cls : List Closure), ∀ p ∈ netWorthHistory rows cls,
  ∃ pre e post, historyEvents rows cls = pre ++ e :: post ∧ e.day = p.day ∧
    p.cents = nwAfter (pre ++ [e]) ∧
    ∀ mid e' post', post = mid ++ e' :: post' → e'.day = p.day →
      nwAfter (pre ++ e :: mid ++ [e']) = nwAfter (pre ++ e :: mid)

/-- AS1 (Q6, Assets tab): the classes shown plus the negative-class adjustment add up to total assets. -/
@[req "findash_app#AS1"]
def AS1 : Prop := ∀ ls : List WhatLine,
  ((shownClasses ls).map (·.cents)).sum + classOffset ls = lineTotal ls

/-- AS2 (Q6, Assets tab): each class's parts add up exactly to the class. -/
@[req "findash_app#AS2"]
def AS2 : Prop := ∀ (ls : List WhatLine) (k : AssetClass),
  ((classParts ls k).map (·.cents)).sum = classValue ls k

/-- FA1: the advisor's and the brief's net worth figures are the dashboard's (their spending
figures are `spentIn` / `byCategory`, covered by SP1 and MS3). -/
@[req "findash_app#FA1"]
def FA1 : Prop := ∀ accts : List Holdings,
  (netWorthFacts accts).assets = (portfolio accts).assets ∧
  (netWorthFacts accts).debts = (portfolio accts).liabilities ∧
  (netWorthFacts accts).netWorth = (portfolio accts).netWorth ∧
  (netWorthFacts accts).invested = (accountsDrill accts .investments).total

/-! ## Sign-in (the decisions; the cryptography is assumed) -/

/-- L1: a token resolves only to the user of a live stored session with exactly its hash; with a
collision-free hash, only the token issued for that session does. -/
@[req "findash_app#L1"]
def L1 : Prop :=
  (∀ (ss : List StoredSession) (h now u : String), sessionUser ss h now = some u →
    ∃ s ∈ ss, s.tokenHash = h ∧ s.userId = u ∧ now < s.expiresAt) ∧
  (∀ (hash : String → String), Function.Injective hash →
    ∀ (issued : List (String × String × String)) (t now u : String),
      sessionUser (issued.map fun (tok, usr, exp) => ⟨hash tok, usr, exp⟩) (hash t) now = some u →
      ∃ e, (t, u, e) ∈ issued ∧ now < e)

/-- L2: unknown email and wrong password: the same answer, and one hash checked either way. -/
@[req "findash_app#L2"]
def L2 : Prop :=
  (∀ (d : String) (m : Bool) (f : Int) (u : AuthUser),
    loginResult (loginPlan none d) m f = loginResult (loginPlan (some u) d) false f) ∧
  (∀ (d : String) (u : AuthUser),
    (loginPlan (some u) d).verifyAgainst = u.passwordHash.getD d) ∧
  (∀ d : String, (loginPlan none d).verifyAgainst = d)

/-- L3: signed in only with a match against the user's own hash, under the failure limit. -/
@[req "findash_app#L3"]
def L3 : Prop := ∀ (user : Option AuthUser) (d : String) (m : Bool) (f : Int) (i : String),
  (loginResult (loginPlan user d) m f).userId = some i →
    m = true ∧ f < 10 ∧ ∃ u h, user = some u ∧ u.passwordHash = some h ∧ u.id = i

/-- L6: an attempt counts against the limit only when its password was checked (the email was
under the limit) and it signed nobody in; refusals because of the limit never count. -/
@[req "findash_app#L6"]
def L6 : Prop := ∀ (p : LoginPlan) (m : Bool) (f : Int),
  (loginResult p m f).countsAsFailure = true ↔ (f < maxFailures ∧ (loginResult p m f).userId = none)

/-- L4: signing up refuses a used email, claims only the unclaimed owner, and never writes to an account
someone has claimed. -/
@[req "findash_app#L4"]
def L4 : Prop := ∀ (users : List AuthUser) (email ownerId newId : String),
  let p := signUpPlan users email ownerId newId
  (p.kind = .taken ↔ ∃ u ∈ users, u.email = some (normalizeEmail email)) ∧
  (p.kind = .claim → p.userId = ownerId ∧ ∃ u ∈ users, u.id = ownerId ∧ u.passwordHash = none ∧ u.email = none) ∧
  (p.kind = .create → p.userId = newId) ∧
  -- user ids are unique (PRIMARY KEY) and the new id is fresh (a random UUID): then the account a
  -- sign-up writes is never one someone has claimed
  ((users.map (·.id)).Nodup → newId ∉ users.map (·.id) →
    ∀ u ∈ users, p.kind ≠ .taken → u.id = p.userId → u.passwordHash = none ∧ u.email = none)

/-- L5: the accepted password lengths. -/
@[req "findash_app#L5"]
def L5 : Prop := ∀ n : Int, passwordProblem n = none ↔ 12 ≤ n ∧ n ≤ 256

/-- B1: each account's current balance is its latest recorded one: one per account, exactly the
accounts with a balance, each one of that account's rows, and no row of that account later. -/
@[req "findash_app#B1"]
def B1 : Prop := ∀ rows : List BalanceRow,
  ((latestBalances rows).map (·.accountId)).Nodup ∧
  (∀ a, (∃ r ∈ rows, r.accountId = a) ↔ (∃ b ∈ latestBalances rows, b.accountId = a)) ∧
  (∀ b ∈ latestBalances rows, b ∈ rows ∧ ∀ r ∈ rows, r.accountId = b.accountId → laterThan r b = false)

/-- The transaction a tag is on, when it is among `ts`. -/
def taggedTxn (ts : List PeriodTxn) (g : TxnTag) : Option PeriodTxn := ts.find? (·.id == g.txnId)

/-- What a tagged transaction adds to its tag's spending (the month view's definition). -/
def tagSpend (ts : List PeriodTxn) (g : TxnTag) : Int :=
  match taggedTxn ts g with
  | some t => if isSpending t then -t.amountCents else 0
  | none => 0

/-- T1: one total per tag key in use on the period's transactions; its count is the number of
those tags, its spending the sum of their transactions' spending. -/
@[req "findash_app#T1"]
def T1 : Prop := ∀ (ts : List PeriodTxn) (tags : List TxnTag),
  ((tagTotals ts tags).map (·.key)).Nodup ∧
  (∀ k, (∃ x ∈ tagTotals ts tags, x.key = k) ↔ (∃ g ∈ tags, g.key = k ∧ (taggedTxn ts g).isSome)) ∧
  (∀ x ∈ tagTotals ts tags,
    x.count = ((tags.filter fun g => g.key == x.key && (taggedTxn ts g).isSome).length : Int) ∧
    x.spentCents = ((tags.filter fun g => g.key == x.key).map (tagSpend ts)).sum)

/-- C1: edits already on the posted charge win: carrying leaves its overrides exactly as they were. -/
@[req "findash_app#C1"]
def C1 : Prop := ∀ (s : CarryPlan) (c : Carry) (parked : List Parked),
  hasOverride s c.«to» = true → (carryOne s c parked).overrides = s.overrides

/-- C2: an edit leaves the pending charge only by landing on the posted one. -/
@[req "findash_app#C2"]
def C2 : Prop := ∀ (s : CarryPlan) (c : Carry) (parked : List Parked) (o : OverrideRow),
  s.overrides.find? (·.txnId == c.«from») = some o → hasOverride s c.«to» = false → c.«from» ≠ c.«to» →
  (carryOne s c parked).overrides = (s.overrides ++ [({ txnId := c.«to», edit := o.edit } : OverrideRow)]).filter (·.txnId != c.«from»)

/-- C3: tags merge by key: the posted charge keeps its tags and gets every key of the pending one. -/
@[req "findash_app#C3"]
def C3 : Prop := ∀ (s : CarryPlan) (c : Carry) (parked : List Parked), c.«from» ≠ c.«to» →
  (∀ g ∈ s.tags, g.txnId = c.«to» → g ∈ (carryOne s c parked).tags) ∧
  (∀ k, hasTag s c.«from» k = true → hasTag (carryOne s c parked) c.«to» k = true)

/-- What writing one operation does to the overrides and tags, as the checked queries do it:
`restoreOverride` and `addTag` leave an existing row alone (ON CONFLICT DO NOTHING). -/
def applyOp (st : List OverrideRow × List TagRow) (o : CarryOp) : List OverrideRow × List TagRow :=
  match o.kind with
  | .restore => if st.1.any (·.txnId == o.txnId) then st else (st.1 ++ [{ txnId := o.txnId, edit := o.edit }], st.2)
  | .clearOverride => (st.1.filter (·.txnId != o.txnId), st.2)
  | .addTag => if st.2.any (fun g => g.txnId == o.txnId && g.key == o.key) then st
      else (st.1, st.2 ++ [{ txnId := o.txnId, tag := o.tag, key := o.key, source := o.source }])
  | .clearTag => (st.1, st.2.filter (fun g => !(g.txnId == o.txnId && g.key == o.key)))
  | .unpark => st
  | .park => st

/-- C4: writing the planned operations in order gives exactly the overrides and tags planned. -/
@[req "findash_app#C4"]
def C4 : Prop := ∀ (overrides : List OverrideRow) (tags : List TagRow) (parked : List Parked) (carries : List Carry)
    (parks pendingIds : List String),
  let p := planCarries overrides tags parked carries parks pendingIds
  p.ops.foldl applyOp (overrides, tags) = (p.overrides, p.tags)

/-- P2P1: the classifier never labels, nor clears, a transaction the user edited by hand. -/
@[req "findash_app#P2P1"]
def P2P1 : Prop := ∀ (txns : List P2PTxn) (overrides : List OverrideRow) (id : String) (o : OverrideRow),
  overrides.find? (·.txnId == id) = some o → o.edit.source ≠ "rule" →
  id ∉ (planP2P txns overrides).label ∧ id ∉ (planP2P txns overrides).clear

/-- P2P2: it only clears an override that is exactly its own label. -/
@[req "findash_app#P2P2"]
def P2P2 : Prop := ∀ (txns : List P2PTxn) (overrides : List OverrideRow) (id : String),
  id ∈ (planP2P txns overrides).clear → ∃ o, overrides.find? (·.txnId == id) = some o ∧ isP2PLabelOnly o = true

/-- P2P3: money to or from a brokerage or exchange is never person-to-person. -/
@[req "findash_app#P2P3"]
def P2P3 : Prop := ∀ (d : String) (c : Int), namesBroker (PDD.Str.trim d) = true → isP2PDescription d c = false

/-- SR1: a search with no filters lists every transaction. -/
@[req "findash_app#SR1"]
def SR1 : Prop := ∀ t : SearchTxn,
  matchesQuery { text := none, category := none, tag := none, account := none, «from» := none, «to» := none } t = true

/-- SR2: a tag filter compares by key: it lists exactly the transactions carrying the tag's key. -/
@[req "findash_app#SR2"]
def SR2 : Prop := ∀ (q : TxnQuery) (t : SearchTxn) (g : String), q.tag = some g →
  (matchesTag q t = true ↔ tagKey g ∈ t.tagKeys)

/-- Y1: the years offered are exactly the dates' years, newest first, each once. -/
@[req "findash_app#Y1"]
def Y1 : Prop := ∀ dates : List String,
  (yearsDesc dates).Pairwise (· > ·) ∧ ∀ y, y ∈ yearsDesc dates ↔ ∃ d ∈ dates, PDD.Str.slice d 0 (some 4) = y

end Spec.FindashApp

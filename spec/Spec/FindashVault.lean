import PDD
/-!
# Spec: findash_vault — nobody but the user can read their data

finance-dashboard's key and storage layout (src/lib/vault.ts, src/lib/auth-store.ts), as
symbolic messages (PDD.Secrecy: perfect cryptography). `stored u …` is every value the server
keeps for user `u` — in the shared database and in its vault and inbox tables — built exactly as
the code builds it; `test/vault-layout.test.ts` in the app runs the real code with a symbolic
crypto port and checks that what it writes has exactly these shapes.

Attackers (they hold everything stored, for every user):
* `K₁`: anyone with the database, its backups or logs, plus every *other* user's secrets;
* `K₂`: the same, plus the server's token key (an administrator with the key manager).
Assumed: the cryptographic primitives are sound, and passwords are hard enough to guess (scrypt
slows down trying them against a stolen verifier). Proofs: `proofs/Proofs/FindashVault.lean`.
-/
namespace Spec.FindashVault
open PDD.Secrecy

def val (nm owner : String) (n : Nat := 0) : Msg := .atom nm owner n

def pw (u : String) := val "password" u
def saltVerify (u : String) := val "salt-verify" u
def saltKek (u : String) := val "salt-kek" u
def sk (u : String) := val "private-key" u
def dataKey (u : String) := val "data-key" u
def vaultImage (u : String) (n : Nat) := val "vault" u n
def batch (u : String) (n : Nat) := val "batch" u n
def token (u : String) (i : Nat) := val "session-token" u i
def plaidToken (u : String) := val "plaid-token" u
def tokenKey := val "token-key" "server"
def sessionInfo := val "hkdf-info" "public"

/-- The stored password verifier (scrypt with its own salt). -/
def verifier (u : String) := Msg.kdf "scrypt" (pw u) (saltVerify u)
/-- The key that wraps the private key under the password (scrypt with another, independent salt). -/
def passwordKek (u : String) := Msg.kdf "scrypt" (pw u) (saltKek u)
/-- How a session is looked up (SHA-256 of the token, domain-tagged). -/
def sessionId (u : String) (i : Nat) := Msg.hash "session-id" (token u i)
/-- The key that wraps the private key for a session (HKDF of the token). -/
def sessionKek (u : String) (i : Nat) := Msg.kdf "hkdf" (token u i) sessionInfo

/-- Everything stored for user `u`: the user row, one row per live session, the vault (every
version written), the inbox (every batch sealed to the user), and the Plaid token. -/
def stored (u : String) (sessions versions batches : List Nat) : List Msg :=
  [verifier u, saltVerify u, saltKek u, .pk (sk u), .enc (passwordKek u) (sk u),
    .box (.pk (sk u)) (dataKey u), .enc tokenKey (plaidToken u)] ++
  sessions.flatMap (fun i => [sessionId u i, .enc (sessionKek u i) (sk u)]) ++
  versions.map (fun n => .enc (dataKey u) (vaultImage u n)) ++
  batches.map (fun n => .box (.pk (sk u)) (batch u n))

/-- A server: users with their live sessions, vault versions and inbox batches. -/
abbrev World := List (String × List Nat × List Nat × List Nat)

def Stored (w : World) (m : Msg) : Prop := ∃ e ∈ w, m ∈ stored e.1 e.2.1 e.2.2.1 e.2.2.2

/-- `m` is `u`'s value called `nm`. -/
def isVal (u nm : String) : Msg → Bool
  | .atom nm' o _ => nm' == nm && o == u
  | _ => false

/-- What only `u` may know: their password, tokens, private key, data key, vault and inbox
contents, Plaid token (and the token key, `withToken`), and the keys derived from their password
(with the wrapping salt) and from their session tokens. -/
def secretOf (u : String) (withToken : Bool) : Msg → Bool
  | .atom nm o _ =>
    (o == u && (nm == "password" || nm == "session-token" || nm == "private-key" || nm == "data-key" ||
      nm == "vault" || nm == "batch")) ||
    (withToken && o == u && nm == "plaid-token") || (withToken && nm == "token-key" && o == "server")
  | .kdf t m s => (t == "scrypt" && isVal u "password" m && isVal u "salt-kek" s) ||
      (t == "hkdf" && isVal u "session-token" m)
  | _ => false

/-- The attackers' knowledge: everything stored, every value of every other user, public values,
and (`admin`) the token key. -/
def Knows (u : String) (admin : Bool) (w : World) (m : Msg) : Prop :=
  Stored w m ∨ (∃ nm v n, v ≠ u ∧ v ≠ "server" ∧ m = .atom nm v n) ∨ m = sessionInfo ∨
    (admin ∧ m = tokenKey)

/-- V1: with the database, backups, logs and every other user's secrets, nobody can derive a
user's password, session tokens, private key, data key, vault, inbox or Plaid token, nor the
keys derived from their password or tokens. -/
@[req "findash_vault#V1"]
def V1 : Prop := ∀ (w : World) (u : String), u ≠ "server" → u ≠ "public" →
  ∀ m, secretOf u true m = true → ¬ Derives (Knows u false w) m

/-- V2: an administrator who also holds the token key still can't derive a user's password,
private key, data key, vault or inbox (they can use the Plaid token to ask Plaid for new data). -/
@[req "findash_vault#V2"]
def V2 : Prop := ∀ (w : World) (u : String), u ≠ "server" → u ≠ "public" →
  ∀ m, secretOf u false m = true → ¬ Derives (Knows u true w) m

end Spec.FindashVault

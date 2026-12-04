# finance-dashboard: nobody but the user can read their data

The key and storage layout of finance-dashboard's multi-user server (docs/system-design.md, "Keys
and the vault"). Threat model: the server's code is trusted (its rules are proven); nobody else
is: not other users, not anyone with the database, its backups or its logs, and not an
administrator. The cryptography is assumed sound, and passwords are assumed hard enough to guess.

- Each user's private key is stored only encrypted: under a key derived from their password with
  its own salt, and under a key derived from each live session's token. The password verifier
  uses a different, independent salt, and sessions are looked up by a different derivation of the
  token than the one that encrypts the key.
- A user's data key is stored only sealed to their public key; their vault is stored only
  encrypted under the data key; the results of syncs are stored only sealed to their public key;
  their Plaid token is stored only encrypted under the server's token key.
- With the database, its backups and logs and every other user's secrets, nobody can derive a
  user's password, session tokens, private key, data key, vault, inbox or Plaid token.
- An administrator who also holds the server's token key still cannot derive a user's password,
  private key, data key, vault or inbox.

package pdd.ledger

import java.math.BigInteger

// Kotlin port of ts/ledger (tier C: tested against the Lean model, not proven).
// Money is BigInteger cents: exact, like the model's Int. (A Long port would overflow on the
// conformance vectors, which include amounts beyond 64 bits.)

@Suppress("EnumEntryName")
enum class AccountType { depository, credit, loan, investment }

data class Account(val id: String, val type: AccountType, val balanceCents: BigInteger)

data class Txn(val id: String, val accountId: String, val amountCents: BigInteger,
               val pending: Boolean, val category: String)

fun isLiability(t: AccountType): Boolean = t == AccountType.credit || t == AccountType.loan

fun netWorthCents(accounts: List<Account>): BigInteger =
    accounts.fold(BigInteger.ZERO) { s, a -> if (isLiability(a.type)) s - a.balanceCents else s + a.balanceCents }

fun spendingCents(txns: List<Txn>, category: String): BigInteger =
    txns.filter { !it.pending && it.category == category && it.amountCents > BigInteger.ZERO }
        .fold(BigInteger.ZERO) { s, t -> s + t.amountCents }

fun applySync(current: List<Txn>, added: List<Txn>, modified: List<Txn>, removed: List<String>): List<Txn> {
    val mentioned = removed.toSet() + modified.map { it.id } + added.map { it.id }
    return current.filter { it.id !in mentioned } +
        modified.filter { it.id !in removed } + added.filter { it.id !in removed }
}

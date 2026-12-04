package pdd.ledger

import com.fasterxml.jackson.databind.DeserializationFeature
import com.fasterxml.jackson.databind.JsonNode
import com.fasterxml.jackson.module.kotlin.jacksonObjectMapper
import com.fasterxml.jackson.module.kotlin.convertValue
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.Test
import java.io.File

/** Replays the vectors that `tools/pdd conform` generates from the Lean model. */
class ConformanceTest {
    private val mapper = jacksonObjectMapper().enable(DeserializationFeature.USE_BIG_INTEGER_FOR_INTS)
    private inline fun <reified T> arg(n: JsonNode, i: Int): T = mapper.convertValue(n["args"][i])

    private fun run(n: JsonNode): Any = when (val fn = n["fn"].asText()) {
        "netWorthCents" -> netWorthCents(arg(n, 0))
        "spendingCents" -> spendingCents(arg(n, 0), arg(n, 1))
        "applySync" -> applySync(arg(n, 0), arg(n, 1), arg(n, 2), arg(n, 3))
        else -> error("no Kotlin binding for $fn")
    }

    @Test
    fun matchesLeanModel() {
        val file = File(System.getProperty("pdd.vectors") ?: "target/vectors.jsonl")
        assertTrue(file.exists(), "no vectors: run tools/pdd conform ledger")
        val failures = mutableListOf<String>()
        var count = 0
        file.forEachLine { line ->
            val n = mapper.readTree(line)
            val got = mapper.readTree(mapper.writeValueAsString(run(n)))
            count++
            if (got != n["expected"]) failures += "${n["fn"]}(${n["args"]}): Kotlin $got, Lean model ${n["expected"]}"
        }
        println("conformance: $count vectors, ${failures.size} mismatches")
        assertTrue(failures.isEmpty(), failures.take(3).joinToString("\n"))
    }
}

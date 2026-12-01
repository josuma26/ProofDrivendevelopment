import Spec.DijkstraPrecise
open Aeneas Aeneas.Std Result

/-! Proofs for `Spec.DijkstraPrecise`. -/

namespace Spec.DijkstraPrecise

/-! ## O5, R4, R9 -/

theorem O5_proof : O5 := by
  intro w w' n
  simp only [SameExceptSelfLoops, sameExceptSelfLoopsB, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h i hi j hj
    by_cases hij : i = j
    · exact Or.inl hij
    · exact Or.inr (h i hi j hj hij)
  · intro h i hi j hj hij
    exact (h i hi j hj).resolve_left hij

theorem R4_proof : R4 := by
  simp [R4, dijkstra.INF, U64.rMax]

theorem R9_proof : R9 := by
  intro w n v L
  constructor
  · rintro ⟨ds, hlen, hsum, -⟩
    simp at hlen; subst hlen; simpa using hsum.symm
  · rintro rfl
    exact ⟨[], by simp, by simp, by simp⟩

end Spec.DijkstraPrecise

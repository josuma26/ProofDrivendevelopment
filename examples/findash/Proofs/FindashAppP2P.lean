import Spec.FindashApp
/-! Proofs for `Spec.FindashApp.P2P1`–`P2P3`: the person-to-person classifier (src/core/p2p.ts). -/
namespace Proofs.FindashAppP2P
open PDD ts.findash_app Spec.FindashApp

theorem not_open (txns : List P2PTxn) (overrides : List OverrideRow) (id : String) (o : OverrideRow)
    (hf : overrides.find? (·.txnId == id) = some o) (hs : o.edit.source ≠ "rule") (t : P2PTxn) (ht : t.id = id) :
    ¬ (((t.category == some "TRANSFER_IN") || (t.category == some "TRANSFER_OUT")) &&
        (match overrides.find? (fun x => x.txnId == t.id) with | none => true | some o => o.edit.source == "rule")) = true := by
  rw [ht, hf]; simp [hs]

theorem _root_.Spec.FindashApp.P2P1_proof : Spec.FindashApp.P2P1 := by
  intro txns overrides id o hf hs
  unfold planP2P; simp only
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
    have := (List.mem_filter.mp (List.mem_filter.mp ht).1).2
    exact not_open txns overrides _ o hf hs t rfl this
  · intro h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
    have := (List.mem_filter.mp (List.mem_filter.mp ht).1).2
    exact not_open txns overrides _ o hf hs t rfl this

theorem _root_.Spec.FindashApp.P2P2_proof : Spec.FindashApp.P2P2 := by
  intro txns overrides id h
  unfold planP2P at h; simp only at h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
  have hc := (List.mem_filter.mp ht).2
  cases hf : overrides.find? (fun x => x.txnId == t.id) with
  | none => rw [hf] at hc; simp at hc
  | some o => rw [hf] at hc; simp at hc; exact ⟨o, rfl, hc.2⟩

theorem _root_.Spec.FindashApp.P2P3_proof : Spec.FindashApp.P2P3 := by
  intro d c h
  unfold isP2PDescription; simp [h]

end Proofs.FindashAppP2P

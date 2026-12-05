import Spec.FindashTenant
/-! Proofs for `Spec.FindashTenant`: each query passes the tenancy check (by `decide`, in the
generated module), so PDD.Tenancy's theorems apply to it. -/
namespace Proofs.FindashTenant
open PDD.SQL sql.findash_tenant

theorem _root_.Spec.FindashTenant.T1_proof : Spec.FindashTenant.T1 := fun db user start e =>
  ⟨knownAccounts_isolated db user, shownAmount_isolated db user, periodTxns_isolated db user start e⟩

theorem _root_.Spec.FindashTenant.T2_proof : Spec.FindashTenant.T2 := fun db db' user t =>
  ⟨fun id a d s m c me p h => upsertTxn_others db db' user id a d s m c me p h t,
   fun id h => deleteTxn_others db db' user id h t,
   fun x c m e h => ruleOverride_others db db' user x c m e h t,
   fun n x h => setNote_others db db' user n x h t⟩

theorem _root_.Spec.FindashTenant.T3_proof : Spec.FindashTenant.T3 := fun db user =>
  ⟨fun id a d s m c me p => upsertTxn_isolated db user id a d s m c me p,
   fun id => deleteTxn_isolated db user id,
   fun x c m e => ruleOverride_isolated db user x c m e⟩

end Proofs.FindashTenant

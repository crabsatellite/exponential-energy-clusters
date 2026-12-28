import ExponentialEnergyKernel.AboveOneCoupledConsumer

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset Set Filter
open scoped Topology

/-- Original q=1 endpoint-cluster pair predicate: both points are in the same
literal endpoint cluster of the critical minimizer. -/
def endpointClusterPair {N : ℕ} (T : ℝ) (p : Fin (N+1) × Fin (N+1)) : Prop :=
  (actualPowerMinimizer N T 1 p.1 = 0 ∧ actualPowerMinimizer N T 1 p.2 = 0) ∨
  (actualPowerMinimizer N T 1 p.1 = T ∧ actualPowerMinimizer N T 1 p.2 = T)

def endpointClusterPairs (N : ℕ) (T : ℝ) : Finset (Fin (N+1) × Fin (N+1)) := by
  classical
  exact (pairs N).filter (endpointClusterPair T)

def regularPairs (N : ℕ) (T : ℝ) : Finset (Fin (N+1) × Fin (N+1)) := by
  classical
  exact (pairs N).filter (fun p => ¬ endpointClusterPair T p)

theorem endpointClusterPairs_union_regularPairs (N : ℕ) (T : ℝ) :
    endpointClusterPairs N T ∪ regularPairs N T = pairs N := by
  classical
  unfold endpointClusterPairs regularPairs
  exact Finset.filter_union_filter_not_eq _ _

theorem endpointClusterPairs_disjoint_regularPairs (N : ℕ) (T : ℝ) :
    Disjoint (endpointClusterPairs N T) (regularPairs N T) := by
  classical
  unfold endpointClusterPairs regularPairs
  exact Finset.disjoint_filter_filter_not _ _ _

/-- Exact original energy partition into endpoint-cluster pairs and all other
original pairs; no pair, multiplicity, or diagonal term is dropped. -/
theorem positionalPowerEnergy_endpoint_partition {N : ℕ} {T q : ℝ}
    (z : FreeEndpointIndex N T → ℝ) (y : OldInteriorIndex N T → ℝ) :
    positionalPowerEnergy q (endpointInteriorConfiguration N T z y) =
      (∑ p ∈ endpointClusterPairs N T, powerKernel q
        (endpointInteriorConfiguration N T z y p.2-
          endpointInteriorConfiguration N T z y p.1)) +
      (∑ p ∈ regularPairs N T, powerKernel q
        (endpointInteriorConfiguration N T z y p.2-
          endpointInteriorConfiguration N T z y p.1)) := by
  classical
  unfold positionalPowerEnergy
  rw [← endpointClusterPairs_union_regularPairs N T]
  rw [Finset.sum_union (endpointClusterPairs_disjoint_regularPairs N T)]

#print axioms positionalPowerEnergy_endpoint_partition

run_cmd do
  for name in [``endpointClusterPairs_union_regularPairs,
      ``endpointClusterPairs_disjoint_regularPairs,
      ``positionalPowerEnergy_endpoint_partition] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ABOVE_ONE_ENERGY_PARTITION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

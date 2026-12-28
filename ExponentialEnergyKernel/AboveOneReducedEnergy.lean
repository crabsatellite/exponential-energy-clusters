import ExponentialEnergyKernel.AboveOneRegularMixedBound

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset Set Filter
open scoped Topology

/-- Endpoint coordinates in the original chart do not depend on old interiors. -/
theorem endpointInteriorConfiguration_endpoint_independent {N : ℕ} {T : ℝ}
    (z : FreeEndpointIndex N T → ℝ) (y y' : OldInteriorIndex N T → ℝ)
    (j : Fin (N+1))
    (hj : actualPowerMinimizer N T 1 j = 0 ∨ actualPowerMinimizer N T 1 j = T) :
    endpointInteriorConfiguration N T z y j =
      endpointInteriorConfiguration N T z y' j := by
  have hnot : ¬ (0 < actualPowerMinimizer N T 1 j ∧
      actualPowerMinimizer N T 1 j < T) := by
    intro hinside
    rcases hj with hj0 | hjT
    · rw [hj0] at hinside
      exact (lt_irrefl 0 hinside.1)
    · rw [hjT] at hinside
      exact (lt_irrefl T hinside.2)
  unfold endpointInteriorConfiguration
  rw [dif_neg hnot,dif_neg hnot]

/-- Literal H_q(z): all pairs inside the two original endpoint groups. -/
def endpointClusterEnergy {N : ℕ} (T q : ℝ) (z : FreeEndpointIndex N T → ℝ) : ℝ :=
  ∑ p ∈ endpointClusterPairs N T, powerKernel q
    (endpointInteriorConfiguration N T z (actualOldInteriorCoordinates N T) p.2-
      endpointInteriorConfiguration N T z (actualOldInteriorCoordinates N T) p.1)

theorem endpointClusterEnergy_independent_old_coordinates {N : ℕ} {T q : ℝ}
    (z : FreeEndpointIndex N T → ℝ) (y : OldInteriorIndex N T → ℝ) :
    (∑ p ∈ endpointClusterPairs N T, powerKernel q
      (endpointInteriorConfiguration N T z y p.2-
        endpointInteriorConfiguration N T z y p.1)) = endpointClusterEnergy T q z := by
  classical
  unfold endpointClusterEnergy
  apply Finset.sum_congr rfl
  intro p hp
  have hc : endpointClusterPair T p := (Finset.mem_filter.mp hp).2
  have h1 : actualPowerMinimizer N T 1 p.1 = 0 ∨
      actualPowerMinimizer N T 1 p.1 = T := hc.elim
    (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have h2 : actualPowerMinimizer N T 1 p.2 = 0 ∨
      actualPowerMinimizer N T 1 p.2 = T := hc.elim
    (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  rw [endpointInteriorConfiguration_endpoint_independent z y (actualOldInteriorCoordinates N T) p.2 h2,
    endpointInteriorConfiguration_endpoint_independent z y (actualOldInteriorCoordinates N T) p.1 h1]

theorem endpointClusterEnergy_zero {N : ℕ} {T q : ℝ} (hq : 0 < q) :
    endpointClusterEnergy (N := N) T q 0 =
      ∑ _p ∈ endpointClusterPairs N T, (1 : ℝ) := by
  classical
  unfold endpointClusterEnergy
  apply Finset.sum_congr rfl
  intro p hp
  rw [endpointInteriorConfiguration_at_zero,oldInteriorFace_at_critical]
  have hc : endpointClusterPair T p := (Finset.mem_filter.mp hp).2
  have hd : actualPowerMinimizer N T 1 p.2-actualPowerMinimizer N T 1 p.1 = 0 := by
    rcases hc with h | h <;> rw [h.1,h.2,sub_self]
  rw [hd,powerKernel,Real.zero_rpow (ne_of_gt hq),neg_zero,Real.exp_zero]

/-- Exact reconstructed reduced configuration using the original coupled branch. -/
def reducedBranchConfiguration {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (u : ℝ×(FreeEndpointIndex N T → ℝ)) : Fin (N+1) → ℝ :=
  endpointInteriorConfiguration N T u.2 (actualCoupledAnalyticBranch hN hT u)

theorem reducedBranchConfiguration_at_base {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    reducedBranchConfiguration hN hT (1,0) = actualPowerMinimizer N T 1 := by
  unfold reducedBranchConfiguration
  rw [actualCoupledAnalyticBranch_at_base,endpointInteriorConfiguration_at_zero,
    oldInteriorFace_at_critical]

/-- Literal H_q(z)+R_q(z) equals the full original finite pair energy. -/
theorem reducedBranchConfiguration_energy {N : ℕ} (hN : 0 < N) {T q : ℝ} (hT : 0 < T)
    (z : FreeEndpointIndex N T → ℝ) :
    positionalPowerEnergy q (reducedBranchConfiguration hN hT (q,z)) =
      endpointClusterEnergy T q z+regularBranchEnergy hN hT (q,z) := by
  have hp := positionalPowerEnergy_endpoint_partition (q := q) z (actualCoupledAnalyticBranch hN hT (q,z))
  rw [endpointClusterEnergy_independent_old_coordinates] at hp
  exact hp

/-- The source critical nonnegative reduced gap follows from original q=1
global minimality whenever the original reconstructed configuration is feasible. -/
theorem reducedBranch_critical_energy_gap_nonneg {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (z : FreeEndpointIndex N T → ℝ)
    (hz : feasible T (reducedBranchConfiguration hN hT (1,z))) :
    0 ≤ (endpointClusterEnergy T 1 z+regularBranchEnergy hN hT (1,z))-
      (endpointClusterEnergy (N := N) T 1 0+regularBranchEnergy hN hT (1,0)) := by
  have hm := (actualPowerMinimizer_at_one_spec N (le_of_lt hT)).2 _ hz
  rw [← reducedBranchConfiguration_at_base hN hT,
    ← positionalPowerEnergy_at_one,← positionalPowerEnergy_at_one] at hm
  rw [reducedBranchConfiguration_energy,reducedBranchConfiguration_energy] at hm
  exact sub_nonneg.mpr hm

#print axioms reducedBranchConfiguration_energy
#print axioms reducedBranch_critical_energy_gap_nonneg

run_cmd do
  for name in [``endpointInteriorConfiguration_endpoint_independent,
      ``endpointClusterEnergy_independent_old_coordinates, ``endpointClusterEnergy_zero,
      ``reducedBranchConfiguration_at_base, ``reducedBranchConfiguration_energy,
      ``reducedBranch_critical_energy_gap_nonneg] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ABOVE_ONE_REDUCED_ENERGY_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

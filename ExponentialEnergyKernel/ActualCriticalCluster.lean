import ExponentialEnergyKernel.PowerClusterCut
import ExponentialEnergyKernel.GeneralAllEndpointValue

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- Literal critical endpoint multiplicity in the actual original q=1 minimum. -/
def criticalMultiplicity (N : ℕ) (T : ℝ) : ℕ := endpointMultiplicity (actualPowerMinimizer N T 1)

/-- Literal external force on one critical zero point, excluding the actual zero cluster. -/
def criticalExternalForce (N : ℕ) (T : ℝ) : ℝ :=
  ∑ j : Fin (N+1), if criticalMultiplicity N T ≤ j.val then Real.exp (-actualPowerMinimizer N T 1 j) else 0

theorem actualCritical_firstPositive {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∃ i : Fin (N+1), firstPositive (actualPowerMinimizer N T 1) i ∧ i.val = criticalMultiplicity N T := by
  have h := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  obtain ⟨i, hi⟩ := minimizer_firstPositive_exists hN hT h.1 h.2
  exact ⟨i, hi, (firstPositive_index_eq_multiplicity h.1 hi).symm⟩

theorem criticalMultiplicity_bounds {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    0 < criticalMultiplicity N T ∧ criticalMultiplicity N T ≤ N := by
  obtain ⟨i, hi, hm⟩ := actualCritical_firstPositive hN hT
  have h := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hip : 0 < i := minimizer_firstPositive_index_positive hN h.1 h.2 hi
  have hiv : 0 < i.val := hip
  have hiN := i.isLt
  rw [hm] at hiv hiN
  exact ⟨hiv, by omega⟩

theorem actualCritical_zero_iff {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) (j : Fin (N+1)) :
    actualPowerMinimizer N T 1 j = 0 ↔ j.val < criticalMultiplicity N T := by
  obtain ⟨i, hi, hm⟩ := actualCritical_firstPositive hN hT
  have h := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have he := firstPositive_zero_iff h.1 hi j
  change actualPowerMinimizer N T 1 j = 0 ↔ j.val < i.val at he
  rwa [hm] at he

theorem actualCritical_external_positive {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (j : Fin (N+1)) (hj : criticalMultiplicity N T ≤ j.val) :
    0 < actualPowerMinimizer N T 1 j := by
  have h := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hn : actualPowerMinimizer N T 1 j ≠ 0 := by
    intro hz
    have hlt := (actualCritical_zero_iff hN hT j).mp hz
    omega
  exact lt_of_le_of_ne (h.1.1 j).1 (Ne.symm hn)

theorem criticalExternalForce_at_firstPositive {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {i : Fin (N+1)} (hi : firstPositive (actualPowerMinimizer N T 1) i) :
    criticalExternalForce N T = boundaryExternalForce (actualPowerMinimizer N T 1) i := by
  have h := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hm := firstPositive_index_eq_multiplicity h.1 hi
  unfold criticalExternalForce criticalMultiplicity boundaryExternalForce
  rw [hm]
  rfl

theorem criticalExternalForce_positive {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    0 < criticalExternalForce N T := by
  unfold criticalExternalForce
  apply Finset.sum_pos'
  · intro j _
    split_ifs <;> positivity
  · refine ⟨Fin.last N, Finset.mem_univ _, ?_⟩
    have hm : criticalMultiplicity N T ≤ (Fin.last N).val := (criticalMultiplicity_bounds hN hT).2
    simpa only [if_pos hm] using Real.exp_pos (-actualPowerMinimizer N T 1 (Fin.last N))

/-- Source cluster cut is bound to the actual critical endpoint count, rather than a free m. -/
theorem actualCritical_cluster_cut {N : ℕ} (hN : 0 < N) {T q : ℝ} (hT : 0 < T)
    (hq : 0 < q) (hq1 : q < 1) (r : ℕ) (hr : 0 < r) :
    clusterCutWeight q (actualPowerMinimizer N T q) r (criticalMultiplicity N T) =
      clusterExternalWeight q (actualPowerMinimizer N T q) r (criticalMultiplicity N T) := by
  have h := actualPowerMinimizer_spec N (le_of_lt hT) hq
  exact positionalPower_minimizer_cluster_cut hN hT hq hq1 h.1 h.2 r
    (criticalMultiplicity N T) hr (criticalMultiplicity_bounds hN hT).2

#print axioms actualCritical_cluster_cut

run_cmd do
  for name in [``actualCritical_firstPositive, ``criticalMultiplicity_bounds, ``actualCritical_zero_iff,
      ``actualCritical_external_positive, ``criticalExternalForce_at_firstPositive,
      ``criticalExternalForce_positive, ``actualCritical_cluster_cut] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_CLUSTER_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

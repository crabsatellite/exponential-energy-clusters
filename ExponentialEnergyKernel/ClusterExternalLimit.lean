import ExponentialEnergyKernel.ActualCriticalCluster
import ExponentialEnergyKernel.PowerPairLimits

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset Set Filter
open scoped Topology

/-- Original external pairs are precisely the rectangular source stationary block times its exterior. -/
theorem clusterExternalWeight_rectangle {N : ℕ} (q : ℝ) (x : Fin (N+1) → ℝ) (r m : ℕ) :
    clusterExternalWeight q x r m =
      ∑ i ∈ clusterStationaryBlock N r m, ∑ j : Fin (N+1),
        if m ≤ j.val then powerPairWeight q (x j-x i) else 0 := by
  classical
  have he : (pairs N).filter (fun p => r ≤ p.1.val ∧ p.1.val < m ∧ m ≤ p.2.val) =
      (clusterStationaryBlock N r m) ×ˢ (Finset.univ.filter fun j : Fin (N+1) => m ≤ j.val) := by
    ext p
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      clusterStationaryBlock]
    constructor
    · intro h
      exact ⟨⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩
    · intro h
      have hlt : p.1 < p.2 := by change p.1.val < p.2.val; omega
      exact ⟨hlt, h.1.1, h.1.2, h.2⟩
  unfold clusterExternalWeight
  rw [← Finset.sum_filter, he, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_filter]

theorem clusterStationaryBlock_card {N r m : ℕ} (hrm : r ≤ m) (hm : m ≤ N) :
    (clusterStationaryBlock N r m).card = m-r := by
  let a : Fin (N+1) := ⟨r, by omega⟩
  let b : Fin (N+1) := ⟨m, by omega⟩
  have he : clusterStationaryBlock N r m = Finset.Ico a b := by
    ext j
    simp only [clusterStationaryBlock, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    rfl
  rw [he, Fin.card_Ico]

/-- Exact critical external sum, on the actual original endpoint cluster and external force. -/
theorem clusterExternalWeight_critical_value {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (r : ℕ) (hrm : r ≤ criticalMultiplicity N T) :
    clusterExternalWeight 1 (actualPowerMinimizer N T 1) r (criticalMultiplicity N T) =
      ((criticalMultiplicity N T-r : ℕ) : ℝ)*criticalExternalForce N T := by
  rw [clusterExternalWeight_rectangle]
  have he : (∑ i ∈ clusterStationaryBlock N r (criticalMultiplicity N T), ∑ j : Fin (N+1),
      if criticalMultiplicity N T ≤ j.val then powerPairWeight 1
        (actualPowerMinimizer N T 1 j-actualPowerMinimizer N T 1 i) else 0) =
      ∑ _i ∈ clusterStationaryBlock N r (criticalMultiplicity N T), criticalExternalForce N T := by
    apply Finset.sum_congr rfl
    intro i hi
    have hiM : i.val < criticalMultiplicity N T := (Finset.mem_filter.mp hi).2.2
    have hiz := (actualCritical_zero_iff hN hT i).mpr hiM
    unfold criticalExternalForce
    apply Finset.sum_congr rfl
    intro j _
    rw [hiz]
    simp only [powerPairWeight, sub_self, Real.rpow_zero, Real.rpow_one, one_mul, sub_zero]
  rw [he, Finset.sum_const, nsmul_eq_mul,
    clusterStationaryBlock_card hrm (criticalMultiplicity_bounds hN hT).2]

theorem actualCritical_cross_distance_positive {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (i j : Fin (N+1)) (hi : i.val < criticalMultiplicity N T)
    (hj : criticalMultiplicity N T ≤ j.val) : 0 < actualPairDistance N T 1 i j := by
  unfold actualPairDistance
  rw [(actualCritical_zero_iff hN hT i).mpr hi, sub_zero]
  exact actualCritical_external_positive hN hT j hj

/-- The source's actual external-force finite sum limit (m-r)B, without a free force premise. -/
theorem actual_clusterExternalWeight_tendsto {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (r : ℕ) (hrm : r ≤ criticalMultiplicity N T) :
    Tendsto (fun q : ℝ => clusterExternalWeight q (actualPowerMinimizer N T q) r (criticalMultiplicity N T))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (((criticalMultiplicity N T-r : ℕ) : ℝ)*criticalExternalForce N T)) := by
  rw [← clusterExternalWeight_critical_value hN hT r hrm]
  unfold clusterExternalWeight
  apply tendsto_finsetSum
  intro p _
  by_cases hp : r ≤ p.1.val ∧ p.1.val < criticalMultiplicity N T ∧ criticalMultiplicity N T ≤ p.2.val
  · simp only [if_pos hp]
    have hd := actualCritical_cross_distance_positive hN hT p.1 p.2 hp.2.1 hp.2.2
    have h := actual_positive_pair_weight_tendsto hN hT p.1 p.2 hd
    simpa only [actualPairDistance, powerPairWeight, sub_self, Real.rpow_zero, Real.rpow_one, one_mul] using h
  · simp only [if_neg hp]
    exact tendsto_const_nhds

#print axioms actual_clusterExternalWeight_tendsto

run_cmd do
  for name in [``clusterExternalWeight_rectangle, ``clusterStationaryBlock_card,
      ``clusterExternalWeight_critical_value, ``actualCritical_cross_distance_positive,
      ``actual_clusterExternalWeight_tendsto] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CLUSTER_EXTERNAL_LIMIT_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

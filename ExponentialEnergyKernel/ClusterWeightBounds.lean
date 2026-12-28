import ExponentialEnergyKernel.ClusterExternalLimit

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter Finset
open scoped Topology

theorem actualCritical_inside_distance_tendsto_zero {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (i j : Fin (N+1)) (hi : i.val < criticalMultiplicity N T) (hj : j.val < criticalMultiplicity N T) :
    Tendsto (fun q : ℝ => actualPairDistance N T q i j) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have h := actualPairDistance_tendsto hN hT i j
  simpa only [actualPairDistance, (actualCritical_zero_iff hN hT i).mpr hi,
    (actualCritical_zero_iff hN hT j).mpr hj, sub_self] using h

theorem actualCritical_inside_kernel_tendsto_one {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (i j : Fin (N+1)) (hi : i.val < criticalMultiplicity N T) (hj : j.val < criticalMultiplicity N T) :
    Tendsto (fun q : ℝ => powerKernel q (actualPairDistance N T q i j))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  have hq : Tendsto (fun q : ℝ => q) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := nhdsWithin_le_nhds
  have hd := actualCritical_inside_distance_tendsto_zero hN hT i j hi hj
  have hr := hd.rpow hq (Or.inr (by norm_num : (0 : ℝ) < 1))
  have h := Real.continuous_exp.continuousAt.tendsto.comp hr.neg
  simpa only [powerKernel, Real.rpow_one, neg_zero, Real.exp_zero] using h

theorem actual_pair_weight_le_cluster_cut {N : ℕ} (hN : 0 < N) {T q : ℝ} (hT : 0 < T)
    (hq : 0 < q) (hq1 : q < 1) (i j : Fin (N+1)) (hij : i < j)
    (hj : j.val < criticalMultiplicity N T) :
    powerPairWeight q (actualPairDistance N T q i j) ≤
      clusterCutWeight q (actualPowerMinimizer N T q) j.val (criticalMultiplicity N T) := by
  have hp : (i,j) ∈ pairs N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  have hmask : i.val < j.val ∧ j.val ≤ j.val ∧ j.val < criticalMultiplicity N T := ⟨hij, le_rfl, hj⟩
  unfold clusterCutWeight
  have hnonneg : ∀ p ∈ pairs N,
      0 ≤ if p.1.val < j.val ∧ j.val ≤ p.2.val ∧ p.2.val < criticalMultiplicity N T then
        powerPairWeight q (actualPowerMinimizer N T q p.2-actualPowerMinimizer N T q p.1) else 0 := by
    intro p hpair
    split_ifs
    · exact le_of_lt (powerPairWeight_positive (actualPairDistance_positive hN hT hq hq1 p.1 p.2 (Finset.mem_filter.mp hpair).2))
    · exact le_rfl
  have hsum := Finset.single_le_sum hnonneg hp
  simpa only [if_pos hmask, actualPairDistance] using hsum

/-- Actual source pair weights are bounded because each crosses its own actual cluster cut. -/
theorem actualCritical_pair_weight_eventual_bound {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (i j : Fin (N+1)) (hij : i < j) (hj : j.val < criticalMultiplicity N T) :
    ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      powerPairWeight q (actualPairDistance N T q i j) ≤
        ((criticalMultiplicity N T-j.val : ℕ) : ℝ)*criticalExternalForce N T+1 := by
  have hlim := actual_clusterExternalWeight_tendsto hN hT j.val (le_of_lt hj)
  have hupper := hlim.eventually (eventually_lt_nhds (by linarith :
    ((criticalMultiplicity N T-j.val : ℕ) : ℝ)*criticalExternalForce N T <
      ((criticalMultiplicity N T-j.val : ℕ) : ℝ)*criticalExternalForce N T+1))
  have hpos : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  filter_upwards [hupper, hpos, hlt] with q hupper hq hq1
  have hr : 0 < j.val := by have horder : i.val < j.val := hij; omega
  have hcut := actual_pair_weight_le_cluster_cut hN hT hq hq1 i j hij hj
  rw [actualCritical_cluster_cut hN hT hq hq1 j.val hr] at hcut
  exact hcut.trans (le_of_lt hupper)

/-- Actual d^(-epsilon) is bounded separately, after consuming the source kernel limit one. -/
theorem actualCritical_inverse_power_eventual_bound {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (i j : Fin (N+1)) (hij : i < j) (hj : j.val < criticalMultiplicity N T) :
    ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      (actualPairDistance N T q i j)^(q-1) ≤
        2*(((criticalMultiplicity N T-j.val : ℕ) : ℝ)*criticalExternalForce N T+1) := by
  have hi : i.val < criticalMultiplicity N T := lt_trans hij hj
  have hk := actualCritical_inside_kernel_tendsto_one hN hT i j hi hj
  have hkernel := hk.eventually (eventually_gt_nhds (by norm_num : (1/2 : ℝ) < 1))
  have hweight := actualCritical_pair_weight_eventual_bound hN hT i j hij hj
  have hpos : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  filter_upwards [hkernel, hweight, hpos, hlt] with q hkernel hweight hq hq1
  have hd := actualPairDistance_positive hN hT hq hq1 i j hij
  have hD : 0 ≤ (actualPairDistance N T q i j)^(q-1) := le_of_lt (Real.rpow_pos_of_pos hd _)
  unfold powerKernel at hkernel
  unfold powerPairWeight at hweight
  have hm := mul_le_mul_of_nonneg_left (le_of_lt hkernel) hD
  nlinarith

#print axioms actualCritical_inverse_power_eventual_bound

run_cmd do
  for name in [``actualCritical_inside_distance_tendsto_zero, ``actualCritical_inside_kernel_tendsto_one,
      ``actual_pair_weight_le_cluster_cut, ``actualCritical_pair_weight_eventual_bound,
      ``actualCritical_inverse_power_eventual_bound] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CLUSTER_WEIGHT_BOUNDS_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

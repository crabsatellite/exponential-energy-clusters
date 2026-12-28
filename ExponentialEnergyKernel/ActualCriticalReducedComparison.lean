import ExponentialEnergyKernel.CriticalEndpointComparison
import ExponentialEnergyKernel.EndpointInteriorSensitivity
import ExponentialEnergyKernel.CoupledBranchConsumers

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology NNReal

theorem actualCritical_coupled_parameter_distance_le {N : ℕ} (hN : 0 < N) {T q : ℝ} (hT : 0 < T)
    (hq : 0 < q) (hq1 : q < 1) :
    dist (q,actualEndpointDisplacements N T q)
      (1,criticalReducedEndpointDisplacements hN hT (actualCriticalOuterCoordinate hN hT q)) ≤
        (1-q)+actualCriticalInnerRadius hN hT q := by
  rw [Prod.dist_eq,Real.dist_eq,dist_eq_norm]
  have he : |q-1| = 1-q := by rw [abs_of_neg (sub_neg.mpr hq1)]; ring
  rw [he]
  have hrho := actualCriticalInnerRadius_nonnegative hN hT hq
  have herror := actualCriticalEndpointDisplacements_norm_error_le_inner hN hT hq hq1
  apply max_le
  · linarith
  · linarith

/-- Actual old minimum coordinates differ from the original q=1 reduced optimizer by O(epsilon+rho). -/
theorem actualCritical_old_coordinates_reduced_error_bound {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      ‖actualCurrentOldCoordinates N T q-
        actualCriticalReducedOldCoordinates hN hT (actualCriticalOuterCoordinate hN hT q)‖ ≤
          C*((1-q)+actualCriticalInnerRadius hN hT q) := by
  obtain ⟨K,s,hs,hLip⟩ := actualCoupledAnalyticBranch_local_lipschitz hN hT
  have hq : Tendsto (fun q : ℝ => q) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := nhdsWithin_le_nhds
  have hactualIn := (hq.prodMk_nhds (actualEndpointDisplacements_tendsto_at_one hN hT)).eventually hs
  have hredz := (criticalReducedEndpointDisplacements_analyticAt hN hT).continuousAt.tendsto.comp
    (actualCriticalOuterCoordinate_tendsto_zero hN hT)
  rw [criticalReducedEndpointDisplacements_zero] at hredz
  have hredIn := ((tendsto_const_nhds (x := (1 : ℝ))).prodMk_nhds hredz).eventually hs
  have hactual := actualMinimum_oldCoordinates_eq_coupled_eventually hN hT
  have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  refine ⟨(K : ℝ)+1,by positivity,?_⟩
  filter_upwards [hactualIn,hredIn,hactual,hq0,hq1] with q hactualIn hredIn hactual hq hq1
  have h := hLip.dist_le_mul (q,actualEndpointDisplacements N T q) hactualIn
    (1,criticalReducedEndpointDisplacements hN hT (actualCriticalOuterCoordinate hN hT q)) hredIn
  rw [← hactual] at h
  change dist (actualCurrentOldCoordinates N T q)
    (actualCriticalReducedOldCoordinates hN hT (actualCriticalOuterCoordinate hN hT q)) ≤ _ at h
  rw [dist_eq_norm] at h
  have hp := actualCritical_coupled_parameter_distance_le hN hT hq hq1
  have hdelta : 0 ≤ (1-q)+actualCriticalInnerRadius hN hT q :=
    add_nonneg (le_of_lt (sub_pos.mpr hq1)) (actualCriticalInnerRadius_nonnegative hN hT hq)
  exact (h.trans (mul_le_mul_of_nonneg_left hp K.coe_nonneg)).trans (by nlinarith only [hdelta])

/-- The full actual original configuration has the same source O(epsilon+rho) reduced comparison. -/
theorem actualCritical_configuration_reduced_error_bound {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      ‖actualPowerMinimizer N T q-
        actualCriticalReducedConfiguration hN hT (actualCriticalOuterCoordinate hN hT q)‖ ≤
          C*((1-q)+actualCriticalInnerRadius hN hT q) := by
  obtain ⟨C,hC,hOld⟩ := actualCritical_old_coordinates_reduced_error_bound hN hT
  refine ⟨C+1,by linarith,?_⟩
  have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  filter_upwards [hOld,hq0,hq1] with q hOld hq hq1
  have h := endpointInteriorConfiguration_norm_difference_le (actualEndpointDisplacements N T q)
    (criticalReducedEndpointDisplacements hN hT (actualCriticalOuterCoordinate hN hT q))
    (actualCurrentOldCoordinates N T q) (actualCriticalReducedOldCoordinates hN hT (actualCriticalOuterCoordinate hN hT q))
  rw [endpointInteriorConfiguration_actual hN hT hq] at h
  change ‖actualPowerMinimizer N T q-actualCriticalReducedConfiguration hN hT (actualCriticalOuterCoordinate hN hT q)‖ ≤ _ at h
  have hparam := actualCriticalEndpointDisplacements_norm_error_le_inner hN hT hq hq1
  have he : 0 ≤ 1-q := le_of_lt (sub_pos.mpr hq1)
  have hrho := actualCriticalInnerRadius_nonnegative hN hT hq
  have hdelta : 0 ≤ (1-q)+actualCriticalInnerRadius hN hT q := add_nonneg he hrho
  have hCD := mul_nonneg (le_of_lt hC) hdelta
  apply h.trans
  apply max_le
  · exact hparam.trans (by nlinarith only [he,hCD])
  · exact hOld.trans (by nlinarith only [hdelta])

#print axioms actualCritical_configuration_reduced_error_bound

run_cmd do
  for name in [``actualCritical_coupled_parameter_distance_le, ``actualCritical_old_coordinates_reduced_error_bound,
      ``actualCritical_configuration_reduced_error_bound] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_REDUCED_COMPARISON_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

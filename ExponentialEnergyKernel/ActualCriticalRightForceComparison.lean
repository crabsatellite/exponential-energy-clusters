import ExponentialEnergyKernel.ActualCriticalReducedComparison
import ExponentialEnergyKernel.CriticalOuterRightForceAnalytic
import ExponentialEnergyKernel.ActualCriticalReducedResidual
import ExponentialEnergyKernel.ActualCriticalSeparation

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology NNReal

/-- True normalized q<1 right force differs from its original q=1 reduced right force by O(epsilon+rho). -/
theorem actualCritical_outer_right_force_reduced_error_bound {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      |powerRightForce q (actualPowerMinimizer N T q) (criticalOuterIndex hN hT)-
        rightForce (actualCriticalReducedConfiguration hN hT (actualCriticalOuterCoordinate hN hT q)) (criticalOuterIndex hN hT)| ≤
          C*((1-q)+actualCriticalInnerRadius hN hT q) := by
  obtain ⟨K,s,hs,hLip⟩ := critical_outer_right_force_local_lipschitz hN hT
  obtain ⟨C,hC,hconfig⟩ := actualCritical_configuration_reduced_error_bound hN hT
  have hq : Tendsto (fun q : ℝ => q) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := nhdsWithin_le_nhds
  have hactualIn := (hq.prodMk_nhds (actualPowerMinimizer_tendsto_at_one hN hT)).eventually hs
  have hred := (actualCriticalReducedConfiguration_tendsto_at_zero hN hT).comp (actualCriticalOuterCoordinate_tendsto_zero hN hT)
  have hredIn := ((tendsto_const_nhds (x := (1 : ℝ))).prodMk_nhds hred).eventually hs
  have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  refine ⟨(K : ℝ)*(C+1)+1,by positivity,?_⟩
  filter_upwards [hactualIn,hredIn,hconfig,hq0,hq1] with q hactualIn hredIn hconfig hq hq1
  have h := hLip.dist_le_mul (q,actualPowerMinimizer N T q) hactualIn
    (1,actualCriticalReducedConfiguration hN hT (actualCriticalOuterCoordinate hN hT q)) hredIn
  change dist (powerRightForce q (actualPowerMinimizer N T q) (criticalOuterIndex hN hT))
    (powerRightForce 1 (actualCriticalReducedConfiguration hN hT (actualCriticalOuterCoordinate hN hT q)) (criticalOuterIndex hN hT)) ≤ _ at h
  rw [Real.dist_eq,powerRightForce_at_one] at h
  have he : 0 ≤ 1-q := le_of_lt (sub_pos.mpr hq1)
  have hrho := actualCriticalInnerRadius_nonnegative hN hT hq
  have hdelta : 0 ≤ (1-q)+actualCriticalInnerRadius hN hT q := add_nonneg he hrho
  have hCD := mul_nonneg (le_of_lt hC) hdelta
  have hparam : dist (q,actualPowerMinimizer N T q)
      (1,actualCriticalReducedConfiguration hN hT (actualCriticalOuterCoordinate hN hT q)) ≤
        (C+1)*((1-q)+actualCriticalInnerRadius hN hT q) := by
    rw [Prod.dist_eq,Real.dist_eq,dist_eq_norm]
    rw [abs_of_neg (sub_neg.mpr hq1)]
    apply max_le
    · nlinarith only [hrho,hCD]
    · exact hconfig.trans (by nlinarith only [hdelta])
  exact (h.trans (mul_le_mul_of_nonneg_left hparam K.coe_nonneg)).trans (by nlinarith only [hdelta])

/-- Actual source right force equals the true reduced residual F(a)+l(a), with the same controlled error. -/
theorem actualCritical_outer_right_force_residual_error_bound {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      |powerRightForce q (actualPowerMinimizer N T q) (criticalOuterIndex hN hT)-
        (actualCriticalReducedResidual hN hT (actualCriticalOuterCoordinate hN hT q)+
          criticalReducedEndpointWeight N T (actualCriticalOuterCoordinate hN hT q))| ≤
          C*((1-q)+actualCriticalInnerRadius hN hT q) := by
  obtain ⟨C,hC,hbound⟩ := actualCritical_outer_right_force_reduced_error_bound hN hT
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with q hbound
  have hr : rightForce (actualCriticalReducedConfiguration hN hT (actualCriticalOuterCoordinate hN hT q)) (criticalOuterIndex hN hT) =
      actualCriticalReducedResidual hN hT (actualCriticalOuterCoordinate hN hT q)+
        criticalReducedEndpointWeight N T (actualCriticalOuterCoordinate hN hT q) := by
    unfold actualCriticalReducedResidual
    rw [actualCriticalReduced_outer_left_force hN hT hm]
    ring
  rwa [hr] at hbound

/-- Actual rho=o(epsilon) absorbs the source smooth right-force error into O(epsilon). -/
theorem actualCritical_outer_right_force_epsilon_error_bound {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      |powerRightForce q (actualPowerMinimizer N T q) (criticalOuterIndex hN hT)-
        (actualCriticalReducedResidual hN hT (actualCriticalOuterCoordinate hN hT q)+
          criticalReducedEndpointWeight N T (actualCriticalOuterCoordinate hN hT q))| ≤ C*(1-q) := by
  obtain ⟨C,hC,hbound⟩ := actualCritical_outer_right_force_residual_error_bound hN hT hm
  have hrho := (actualCriticalInnerRadius_exponential_error hN hT hm hlength).div_epsilon.tendsto_zero
  have hratio := hrho.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hbound,hratio,hq1] with q hbound hratio hq1
  have he : 0 < 1-q := sub_pos.mpr hq1
  have hinner : actualCriticalInnerRadius hN hT q ≤ 1-q := le_of_lt ((div_lt_one he).mp hratio)
  exact hbound.trans (by nlinarith [mul_le_mul_of_nonneg_left hinner (le_of_lt hC)])

#print axioms actualCritical_outer_right_force_epsilon_error_bound

run_cmd do
  for name in [``actualCritical_outer_right_force_reduced_error_bound,
      ``actualCritical_outer_right_force_residual_error_bound, ``actualCritical_outer_right_force_epsilon_error_bound] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_RIGHT_FORCE_COMPARISON_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

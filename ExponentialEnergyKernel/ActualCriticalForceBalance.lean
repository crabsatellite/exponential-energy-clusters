import ExponentialEnergyKernel.ActualCriticalLeftForceApproximation
import ExponentialEnergyKernel.ActualCriticalRightForceComparison
import ExponentialEnergyKernel.CriticalSourceSummandIdentity

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

theorem actualCritical_outer_stationary_eventually {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) :
    ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      powerLeftForce q (actualPowerMinimizer N T q) (criticalOuterIndex hN hT) =
        powerRightForce q (actualPowerMinimizer N T q) (criticalOuterIndex hN hT) := by
  have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  filter_upwards [hq0,hq1] with q hq hq1
  have hmin := actualPowerMinimizer_spec N (le_of_lt hT) hq
  have ho0 := criticalOuterIndex_positive hN hT hm
  have hoN : criticalOuterIndex hN hT < Fin.last N := by
    change criticalMultiplicity N T-1 < N
    have hM := (criticalMultiplicity_bounds hN hT).2
    omega
  have hoT := positionalPower_minimizer_strictMono hN hT hq hq1 hmin.1 hmin.2 hoN
  have hopos := actual_coordinate_positive hN hT hq hq1 _ ho0
  have hspan := positionalPower_minimizer_full_span hN hq hmin.1 hmin.2
  have hoT' : actualPowerMinimizer N T q (criticalOuterIndex hN hT) < T := by
    calc
      _ < actualPowerMinimizer N T q (Fin.last N) := hoT
      _ = T := hspan.2
  have hobal := positionalPower_minimizer_interior_balanced hN hT hq hq1 hmin.1 hmin.2 _ hopos hoT'
  exact hobal

theorem actualCritical_force_balance_epsilon_error {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      |(actualCriticalReducedResidual hN hT (actualCriticalOuterCoordinate hN hT q)+
          criticalReducedEndpointWeight N T (actualCriticalOuterCoordinate hN hT q))-
        ((criticalMultiplicity N T : ℝ)-1)*powerPairWeight q (actualCriticalOuterCoordinate hN hT q)| ≤ C*(1-q) := by
  obtain ⟨Cr,hCr,hr⟩ := actualCritical_outer_right_force_epsilon_error_bound hN hT hm hlength
  obtain ⟨Cl,hCl,hl⟩ := actualCritical_left_force_eventual_epsilon_error hN hT hm hlength
  have hs := actualCritical_outer_stationary_eventually hN hT hm
  refine ⟨Cr+Cl,by positivity,?_⟩
  filter_upwards [hr,hl,hs] with q hr hl hs
  have he : (actualCriticalReducedResidual hN hT (actualCriticalOuterCoordinate hN hT q)+
      criticalReducedEndpointWeight N T (actualCriticalOuterCoordinate hN hT q))-
      ((criticalMultiplicity N T : ℝ)-1)*powerPairWeight q (actualCriticalOuterCoordinate hN hT q) =
      -(powerRightForce q (actualPowerMinimizer N T q) (criticalOuterIndex hN hT)-
        (actualCriticalReducedResidual hN hT (actualCriticalOuterCoordinate hN hT q)+
          criticalReducedEndpointWeight N T (actualCriticalOuterCoordinate hN hT q))) +
      (powerLeftForce q (actualPowerMinimizer N T q) (criticalOuterIndex hN hT)-
        ((criticalMultiplicity N T : ℝ)-1)*powerPairWeight q (actualCriticalOuterCoordinate hN hT q)) := by
    rw [hs]
    ring
  rw [he]
  calc
    _ ≤ Cr*(1-q)+Cl*(1-q) := (abs_add_le _ _).trans (add_le_add (by simpa only [abs_neg] using hr) hl)
    _ = (Cr+Cl)*(1-q) := by ring

#print axioms actualCritical_force_balance_epsilon_error

run_cmd do
  for name in [``actualCritical_outer_stationary_eventually, ``actualCritical_force_balance_epsilon_error] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_FORCE_BALANCE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

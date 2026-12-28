import ExponentialEnergyKernel.ActualCoupledAnalyticBranch
import ExponentialEnergyKernel.ActualAnalyticFaceBranch
import ExponentialEnergyKernel.ActualDisplacementLimits

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Zero displacement in the actual coupled branch is the same original fixed-face analytic branch. -/
theorem actualCoupledBranch_at_zero_eq_face_eventually {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ q : ℝ in nhds 1, actualCoupledAnalyticBranch hN hT (q,0) = actualAnalyticFaceBranch hN hT q := by
  have hq : Tendsto (fun q : ℝ => q) (nhds 1) (nhds 1) := tendsto_id
  have hz : Tendsto (fun _q : ℝ => (0 : FreeEndpointIndex N T → ℝ)) (nhds 1) (nhds 0) := tendsto_const_nhds
  have htraj := (hq.prodMk_nhds hz).prodMk_nhds (actualAnalyticFaceBranch_tendsto_at_one hN hT)
  have huniq := htraj.eventually (actualCoupledAnalyticBranch_eventually_unique hN hT)
  have hstat := actualAnalyticFaceBranch_eventually_stationary hN hT
  filter_upwards [huniq, hstat] with q huniq hstat
  have hcoupled : coupledOldInteriorStationaryEquation N T ((q,0),actualAnalyticFaceBranch hN hT q) = 0 := by
    rw [coupledStationaryEquation_at_zero]
    exact hstat
  exact huniq.mp hcoupled

/-- Actual original minima supply the true coupled stationary equations on every old source interior index. -/
theorem actualMinimum_coupled_eventually_stationary {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      coupledOldInteriorStationaryEquation N T
        ((q,actualEndpointDisplacements N T q),actualCurrentOldCoordinates N T q) = 0 := by
  have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
  have hpoint : ∀ k : OldInteriorIndex N T, ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      0 < actualPowerMinimizer N T q k.val ∧ actualPowerMinimizer N T q k.val < T := by
    intro k
    have hlim := actualPowerMinimizer_coordinate_tendsto hN hT k.val
    exact (hlim.eventually (eventually_gt_nhds k.property.1)).and
      (hlim.eventually (eventually_lt_nhds k.property.2))
  have hall := Filter.eventually_all.mpr hpoint
  filter_upwards [hq0, hq1, hall] with q hq hq1 hinside
  funext k
  have h := actualPowerMinimizer_spec N (le_of_lt hT) hq
  have hb := positionalPower_minimizer_interior_balanced hN hT hq hq1 h.1 h.2 k.val (hinside k).1 (hinside k).2
  unfold coupledOldInteriorStationaryEquation
  rw [endpointInteriorConfiguration_actual hN hT hq, hb, sub_self]
  rfl

/-- The exact actual source minimizing old coordinates are values of the constructed coupled branch. -/
theorem actualMinimum_oldCoordinates_eq_coupled_eventually {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      actualCurrentOldCoordinates N T q = actualCoupledAnalyticBranch hN hT (q,actualEndpointDisplacements N T q) := by
  have huniq := (actualDisplacementOldTrajectory_tendsto hN hT).eventually
    (actualCoupledAnalyticBranch_eventually_unique hN hT)
  have hstat := actualMinimum_coupled_eventually_stationary hN hT
  filter_upwards [huniq, hstat] with q huniq hstat
  exact (huniq.mp hstat).symm

#print axioms actualMinimum_oldCoordinates_eq_coupled_eventually

run_cmd do
  for name in [``actualCoupledBranch_at_zero_eq_face_eventually, ``actualMinimum_coupled_eventually_stationary,
      ``actualMinimum_oldCoordinates_eq_coupled_eventually] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_COUPLED_BRANCH_CONSUMERS_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

import ExponentialEnergyKernel.AboveOneInteriorBalance
import ExponentialEnergyKernel.AboveOneDisplacementLimits
import ExponentialEnergyKernel.ActualCoupledAnalyticBranch

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- The q=1 simple old-interior slots stay simple for the actual selected
above-one minimizer family by two-sided compact localization. -/
theorem actualMinimum_oldInterior_simple_eventually_above_one {N : ℕ}
    (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ q : ℝ in nhds 1, ∀ k : OldInteriorIndex N T,
      simpleInterior T (actualPowerMinimizer N T q) k.val := by
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hpoint : ∀ k : OldInteriorIndex N T, ∀ᶠ q : ℝ in nhds 1,
      simpleInterior T (actualPowerMinimizer N T q) k.val := by
    intro k
    have hkcrit := minimizer_interior_simple hcrit.1 hcrit.2 k.val k.property.1 k.property.2
    have hlimk := (continuous_apply k.val).continuousAt.tendsto.comp
      (actualPowerMinimizer_tendsto_at_one_two_sided hN hT)
    have hinside := (hlimk.eventually (eventually_gt_nhds k.property.1)).and
      (hlimk.eventually (eventually_lt_nhds k.property.2))
    have hneq : ∀ j : Fin (N+1), j ≠ k.val →
        ∀ᶠ q : ℝ in nhds 1,
          actualPowerMinimizer N T q j ≠ actualPowerMinimizer N T q k.val := by
      intro j hj
      have hcritneq : actualPowerMinimizer N T 1 j ≠ actualPowerMinimizer N T 1 k.val :=
        hkcrit.2.2 j hj
      have hdiff : Tendsto (fun q : ℝ =>
          actualPowerMinimizer N T q j-actualPowerMinimizer N T q k.val)
          (nhds 1) (nhds (actualPowerMinimizer N T 1 j-
            actualPowerMinimizer N T 1 k.val)) :=
          ((continuous_apply j).continuousAt.tendsto.comp
            (actualPowerMinimizer_tendsto_at_one_two_sided hN hT)).sub
          ((continuous_apply k.val).continuousAt.tendsto.comp
            (actualPowerMinimizer_tendsto_at_one_two_sided hN hT))
      have hval : actualPowerMinimizer N T 1 j-
          actualPowerMinimizer N T 1 k.val ≠ 0 := sub_ne_zero.mpr hcritneq
      exact (hdiff.eventually (eventually_ne_nhds hval)).mono
        (fun q hq => sub_ne_zero.mp hq)
    have hall : ∀ᶠ q : ℝ in nhds 1, ∀ j : Fin (N+1), j ≠ k.val →
        actualPowerMinimizer N T q j ≠ actualPowerMinimizer N T q k.val := by
      apply Filter.eventually_all.mpr
      intro j
      by_cases hj : j = k.val
      · exact Eventually.of_forall (fun _ hn => (hn hj).elim)
      · exact (hneq j hj).mono (fun _ hn _ => hn)
    filter_upwards [hinside, hall] with q hq hqneq
    refine ⟨hq.1,hq.2,?_⟩
    intro j hj
    exact hqneq j hj
  exact Filter.eventually_all.mpr hpoint

/-- Above-one actual minima supply the exact original coupled old-interior
stationary equation, including coincident endpoint pairs. -/
theorem actualMinimum_coupled_eventually_stationary_above_one {N : ℕ}
    (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Ioi 1),
      coupledOldInteriorStationaryEquation N T
        ((q,actualEndpointDisplacements N T q),actualCurrentOldCoordinates N T q) = 0 := by
  have hwithin : nhdsWithin (1 : ℝ) (Set.Ioi 1) ≤ nhds 1 := nhdsWithin_le_nhds
  have hsimple := (actualMinimum_oldInterior_simple_eventually_above_one hN hT).filter_mono hwithin
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Ioi 1), q ∈ Set.Ioi 1 := self_mem_nhdsWithin
  have hq : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Ioi 1), 0 < q :=
    hq1.mono (fun q hq => by
      have hq' : 1 < q := hq
      linarith)
  filter_upwards [hsimple,hq] with q hsimple hq
  funext k
  have hmin := actualPowerMinimizer_spec N (le_of_lt hT) hq
  have hb := positionalPower_minimizer_simple_interior_balanced_above_one hT hq
    hmin.1 hmin.2 k.val (hsimple k)
  dsimp [coupledOldInteriorStationaryEquation, actualCurrentOldCoordinates]
  rw [endpointInteriorConfiguration_actual hN hT hq]
  linarith

/-- The true above-one old coordinates are values of the original coupled
analytic branch, with no above-one uniqueness assumption inserted. -/
theorem actualMinimum_oldCoordinates_eq_coupled_eventually_above_one {N : ℕ}
    (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Ioi 1),
      actualCurrentOldCoordinates N T q =
        actualCoupledAnalyticBranch hN hT
          (q,actualEndpointDisplacements N T q) := by
  have huniq := (actualDisplacementOldTrajectory_tendsto_at_one_two_sided hN hT).eventually
    (actualCoupledAnalyticBranch_eventually_unique hN hT)
  have hwithin : nhdsWithin (1 : ℝ) (Set.Ioi 1) ≤ nhds 1 := nhdsWithin_le_nhds
  have huniq' := huniq.filter_mono hwithin
  have hstat := actualMinimum_coupled_eventually_stationary_above_one hN hT
  filter_upwards [huniq',hstat] with q huniq hstat
  exact (huniq.mp hstat).symm

#print axioms actualMinimum_oldCoordinates_eq_coupled_eventually_above_one

run_cmd do
  for name in [``actualMinimum_oldInterior_simple_eventually_above_one,
      ``actualMinimum_coupled_eventually_stationary_above_one,
      ``actualMinimum_oldCoordinates_eq_coupled_eventually_above_one] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ABOVE_ONE_COUPLED_CONSUMER_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

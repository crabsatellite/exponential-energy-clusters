import ExponentialEnergyKernel.PowerMinimumLocalization
import ExponentialEnergyKernel.ActualEndpointDisplacements

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Compact localization upgrades the selected original q-minimizer to a two-sided
q->1 limit; no q<1 convexity or above-one uniqueness is used here. -/
theorem actualPowerMinimizer_tendsto_at_one_two_sided {N : ℕ} (hN : 0 < N)
    {T : ℝ} (hT : 0 < T) :
    Tendsto (actualPowerMinimizer N T)
      (nhds 1) (nhds (actualPowerMinimizer N T 1)) := by
  apply positionalPower_minimum_family_tendsto_critical hN hT
    (actualPowerMinimizer N T)
  intro q hq
  exact actualPowerMinimizer_spec N (le_of_lt hT) hq

theorem actualEndpointDisplacements_tendsto_at_one_two_sided {N : ℕ} (hN : 0 < N)
    {T : ℝ} (hT : 0 < T) :
    Tendsto (actualEndpointDisplacements N T) (nhds 1) (nhds 0) := by
  apply tendsto_pi_nhds.mpr
  intro k
  have hlim := (continuous_apply k.val).continuousAt.tendsto.comp
    (actualPowerMinimizer_tendsto_at_one_two_sided hN hT)
  unfold actualEndpointDisplacements
  by_cases hk : actualPowerMinimizer N T 1 k.val = 0
  · simp only [if_pos hk]
    simpa only [hk, Pi.zero_apply] using hlim
  · simp only [if_neg hk]
    have hkT : actualPowerMinimizer N T 1 k.val = T := k.property.1.resolve_left hk
    have h := hlim.const_sub T
    simpa only [hkT, sub_self, Pi.zero_apply] using h

theorem actualCurrentOldCoordinates_tendsto_at_one_two_sided {N : ℕ}
    (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    Tendsto (actualCurrentOldCoordinates N T) (nhds 1)
      (nhds (actualOldInteriorCoordinates N T)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  exact (continuous_apply k.val).continuousAt.tendsto.comp
    (actualPowerMinimizer_tendsto_at_one_two_sided hN hT)

/-- The original above-one minimizer trajectory approaches the exact coupled base. -/
theorem actualDisplacementOldTrajectory_tendsto_at_one_two_sided {N : ℕ}
    (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun q : ℝ =>
      ((q,actualEndpointDisplacements N T q),actualCurrentOldCoordinates N T q))
      (nhds 1) (nhds (((1 : ℝ),0),actualOldInteriorCoordinates N T)) := by
  have hq : Tendsto (fun q : ℝ => q) (nhds 1) (nhds 1) := tendsto_id
  exact (hq.prodMk_nhds (actualEndpointDisplacements_tendsto_at_one_two_sided hN hT)).prodMk_nhds
    (actualCurrentOldCoordinates_tendsto_at_one_two_sided hN hT)

#print axioms actualDisplacementOldTrajectory_tendsto_at_one_two_sided

run_cmd do
  for name in [``actualPowerMinimizer_tendsto_at_one_two_sided,
      ``actualEndpointDisplacements_tendsto_at_one_two_sided,
      ``actualCurrentOldCoordinates_tendsto_at_one_two_sided,
      ``actualDisplacementOldTrajectory_tendsto_at_one_two_sided] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ABOVE_ONE_DISPLACEMENT_LIMITS_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

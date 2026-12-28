import ExponentialEnergyKernel.ActualEndpointDisplacements

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

theorem actualEndpointDisplacements_tendsto_at_one {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    Tendsto (actualEndpointDisplacements N T) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  apply tendsto_pi_nhds.mpr
  intro k
  have hlim := actualPowerMinimizer_coordinate_tendsto hN hT k.val
  unfold actualEndpointDisplacements
  by_cases hk : actualPowerMinimizer N T 1 k.val = 0
  · simp only [if_pos hk]
    simpa only [hk, Pi.zero_apply] using hlim
  · simp only [if_neg hk]
    have hkT : actualPowerMinimizer N T 1 k.val = T := k.property.1.resolve_left hk
    have h := hlim.const_sub T
    simpa only [hkT, sub_self, Pi.zero_apply] using h

theorem actualCurrentOldCoordinates_tendsto_at_one {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    Tendsto (actualCurrentOldCoordinates N T) (nhdsWithin 1 (Set.Iio 1)) (nhds (actualOldInteriorCoordinates N T)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  exact actualPowerMinimizer_coordinate_tendsto hN hT k.val

/-- The original actual minimum trajectory approaches the source coupled base configuration. -/
theorem actualDisplacementOldTrajectory_tendsto {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun q : ℝ => ((q,actualEndpointDisplacements N T q),actualCurrentOldCoordinates N T q))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (((1 : ℝ),0),actualOldInteriorCoordinates N T)) := by
  have hq : Tendsto (fun q : ℝ => q) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := nhdsWithin_le_nhds
  exact (hq.prodMk_nhds (actualEndpointDisplacements_tendsto_at_one hN hT)).prodMk_nhds
    (actualCurrentOldCoordinates_tendsto_at_one hN hT)

#print axioms actualDisplacementOldTrajectory_tendsto

run_cmd do
  for name in [``actualEndpointDisplacements_tendsto_at_one, ``actualCurrentOldCoordinates_tendsto_at_one,
      ``actualDisplacementOldTrajectory_tendsto] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_DISPLACEMENT_LIMITS_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

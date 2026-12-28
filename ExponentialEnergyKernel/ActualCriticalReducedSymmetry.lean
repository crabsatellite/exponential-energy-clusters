import ExponentialEnergyKernel.ActualCriticalReducedOptimizer

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- The original interval reflection remains in exactly the same reduced endpoint chart. -/
theorem actualCriticalReduced_mirror_chart {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (a : ℝ) :
    endpointInteriorConfiguration N T (criticalReducedEndpointDisplacements hN hT a)
      (fun k : OldInteriorIndex N T => T-actualCriticalReducedConfiguration hN hT a k.val.rev) =
      mirror T (actualCriticalReducedConfiguration hN hT a) := by
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  funext j
  by_cases hj : 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T
  · unfold endpointInteriorConfiguration mirror
    rw [dif_pos hj]
  · have hchart : endpointInteriorConfiguration N T (criticalReducedEndpointDisplacements hN hT a)
        (fun k : OldInteriorIndex N T => T-actualCriticalReducedConfiguration hN hT a k.val.rev) j =
        actualCriticalReducedConfiguration hN hT a j := by
      unfold actualCriticalReducedConfiguration endpointInteriorConfiguration
      rw [dif_neg hj,dif_neg hj]
    rw [hchart]
    have hs := ordered_minimizer_coordinate_symmetry hN hcrit.1 hcrit.2 j
    rcases critical_nonInterior_isEndpoint hT j hj with hj0 | hjT
    · have hrevT : actualPowerMinimizer N T 1 j.rev = T := by linarith
      rw [actualCriticalReducedConfiguration_at_critical_zero hN hT hm a j hj0]
      unfold mirror
      rw [actualCriticalReducedConfiguration_at_critical_T hN hT hm a j.rev hrevT]
      have he : j.rev = (criticalOuterIndex hN hT).rev ↔ j = criticalOuterIndex hN hT := by
        constructor
        · intro he
          simpa only [Fin.rev_rev] using congrArg Fin.rev he
        · exact congrArg Fin.rev
      simp only [he]
      split_ifs <;> ring
    · have hrev0 : actualPowerMinimizer N T 1 j.rev = 0 := by linarith
      rw [actualCriticalReducedConfiguration_at_critical_T hN hT hm a j hjT]
      unfold mirror
      rw [actualCriticalReducedConfiguration_at_critical_zero hN hT hm a j.rev hrev0]
      have he : j.rev = criticalOuterIndex hN hT ↔ j = (criticalOuterIndex hN hT).rev := by
        constructor
        · intro he
          simpa only [Fin.rev_rev] using congrArg Fin.rev he
        · intro he
          simpa only [Fin.rev_rev] using congrArg Fin.rev he
      simp only [he]
      split_ifs <;> ring

/-- True old-optimizer uniqueness gives the original reflection symmetry of the actual reduced branch. -/
theorem actualCriticalReducedConfiguration_eventually_symmetric {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) :
    ∀ᶠ a : ℝ in nhds 0, ∀ j : Fin (N+1),
      actualCriticalReducedConfiguration hN hT a j+actualCriticalReducedConfiguration hN hT a j.rev = T := by
  have hs := actualCriticalReducedOldCoordinates_eventually_stationary hN hT
  filter_upwards [hs] with a hs
  let x := actualCriticalReducedConfiguration hN hT a
  let ym : OldInteriorIndex N T → ℝ := fun k => T-x k.val.rev
  have hc := actualCriticalReduced_mirror_chart hN hT hm a
  change endpointInteriorConfiguration N T (criticalReducedEndpointDisplacements hN hT a) ym = mirror T x at hc
  have he : positionalEnergy (endpointInteriorConfiguration N T (criticalReducedEndpointDisplacements hN hT a)
      (actualCriticalReducedOldCoordinates hN hT a)) =
      positionalEnergy (endpointInteriorConfiguration N T (criticalReducedEndpointDisplacements hN hT a) ym) := by
    rw [hc]
    exact (positionalEnergy_mirror T x).symm
  have hy := endpointInterior_stationary_old_unique hN hT _ _ hs ym he
  have hmX : mirror T x = x := by rw [← hc,hy]; rfl
  intro j
  have hpoint := congrFun hmX j
  change T-x j.rev = x j at hpoint
  change x j+x j.rev = T
  linarith

#print axioms actualCriticalReducedConfiguration_eventually_symmetric

run_cmd do
  for name in [``actualCriticalReduced_mirror_chart, ``actualCriticalReducedConfiguration_eventually_symmetric] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_REDUCED_SYMMETRY_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

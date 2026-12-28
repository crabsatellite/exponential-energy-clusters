import ExponentialEnergyKernel.ActualCriticalReducedFeasibility
import ExponentialEnergyKernel.EndpointInteriorUniqueness

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- The original reduced analytic branch is the genuine unique old-coordinate optimizer on its feasible source side. -/
theorem actualCriticalReducedConfiguration_eventually_old_optimizer {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) :
    ∀ᶠ a : ℝ in nhds 0, 0 ≤ a → feasible T (actualCriticalReducedConfiguration hN hT a) ∧
      ∀ ya : OldInteriorIndex N T → ℝ,
        feasible T (endpointInteriorConfiguration N T (criticalReducedEndpointDisplacements hN hT a) ya) →
        positionalEnergy (actualCriticalReducedConfiguration hN hT a) ≤
          positionalEnergy (endpointInteriorConfiguration N T (criticalReducedEndpointDisplacements hN hT a) ya) ∧
        (positionalEnergy (endpointInteriorConfiguration N T (criticalReducedEndpointDisplacements hN hT a) ya) =
          positionalEnergy (actualCriticalReducedConfiguration hN hT a) ↔ ya = actualCriticalReducedOldCoordinates hN hT a) := by
  have hf := actualCriticalReducedConfiguration_eventually_feasible hN hT hm
  have hs := actualCriticalReducedOldCoordinates_eventually_stationary hN hT
  filter_upwards [hf,hs] with a hf hs ha
  refine ⟨hf ha,?_⟩
  intro ya _
  refine ⟨endpointInterior_stationary_old_minimum N T _ _ hs ya,?_⟩
  constructor
  · intro heq
    exact endpointInterior_stationary_old_unique hN hT _ _ hs ya heq.symm
  · intro heq
    rw [heq]
    rfl

#print axioms actualCriticalReducedConfiguration_eventually_old_optimizer

run_cmd do
  for name in [``actualCriticalReducedConfiguration_eventually_old_optimizer] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_REDUCED_OPTIMIZER_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

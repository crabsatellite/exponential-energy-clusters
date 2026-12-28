import ExponentialEnergyKernel.ActualCriticalAllEndpointResidual
import ExponentialEnergyKernel.SourceAnalyticLinearRemainder

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

/-- Both original branches have true F(0)=0 and F'(0)=D, with no omitted p=0 or p=1. -/
theorem actualCriticalReducedResidual_zero_and_derivative {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T) :
    actualCriticalReducedResidual hN hT 0 = 0 ∧
      HasDerivAt (actualCriticalReducedResidual hN hT) (criticalResidualSlope N T) 0 := by
  by_cases hex : ∃ k : Fin (N+1), 0 < actualPowerMinimizer N T 1 k ∧ actualPowerMinimizer N T 1 k < T
  · exact ⟨actualCriticalReducedResidual_zero_of_interior hN hT hm hlength hex,
      actualCriticalReducedResidual_hasDerivAt_of_interior hN hT hm hlength hex⟩
  · have hp0 := noInterior_count_zero hex
    exact ⟨actualCriticalReducedResidual_zero_of_all_endpoint hN hT hm hlength hp0,
      actualCriticalReducedResidual_hasDerivAt_of_all_endpoint hN hT hm hlength hp0⟩

/-- Literal original source residual expansion F(a)=Da+O(a^2), for its actual reduced force. -/
theorem actualCriticalReducedResidual_linear_remainder_bound {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : ℝ in nhds 0,
      |actualCriticalReducedResidual hN hT a-criticalResidualSlope N T*a| ≤ C*a^2 := by
  have hF := actualCriticalReducedResidual_zero_and_derivative hN hT hm hlength
  obtain ⟨C,hC,hbound⟩ := source_analytic_linear_remainder_bound
    (actualCriticalReducedResidual_analyticAt hN hT) hF.2
  refine ⟨C,hC,?_⟩
  simpa only [hF.1,sub_zero] using hbound

/-- Actual source residual expansion and literal D positivity, with original fixed-n/fixed-T quantifiers. -/
theorem actual_original_critical_residual_expansion {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T) :
    0 < criticalResidualSlope N T ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ a : ℝ in nhds 0,
        |actualCriticalReducedResidual hN hT a-criticalResidualSlope N T*a| ≤ C*a^2) :=
  ⟨criticalResidualSlope_positive hN hm,actualCriticalReducedResidual_linear_remainder_bound hN hT hm hlength⟩

#print axioms actual_original_critical_residual_expansion

run_cmd do
  for name in [``actualCriticalReducedResidual_zero_and_derivative,
      ``actualCriticalReducedResidual_linear_remainder_bound, ``actual_original_critical_residual_expansion] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_RESIDUAL_EXPANSION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

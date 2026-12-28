import ExponentialEnergyKernel.TransportCostCuts

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem transportCutIntegral_intervalIntegrable {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (π : TransportPlan μ ν) (T : ℝ) :
    IntervalIntegrable (fun t : ℝ => ∫ p, cutMismatch t p ∂π.measure) volume 0 T := by
  apply intervalIntegrable_iff.mpr
  exact (cutMismatch_joint_integrable π T).integral_prod_left

/-- Every admissible original real-line coupling pays at least the manuscript CDF integral. -/
theorem TransportPlan.cdfIntegral_le_realCost {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (π : TransportPlan μ ν) {T : ℝ} (hT : 0 ≤ T)
    (hμ : μ (Set.Icc 0 T)ᶜ = 0) (hν : ν (Set.Icc 0 T)ᶜ = 0) :
    cdfDiscrepancyIntegral μ ν T ≤ ∫ p : ℝ×ℝ, |p.1-p.2| ∂π.measure := by
  rw [π.realCost_cut_integral hμ hν]
  exact intervalIntegral.integral_mono_on hT (cdfDiscrepancy_intervalIntegrable μ ν T)
    (transportCutIntegral_intervalIntegrable π T) (fun t _ => π.cut_cost_lower t)

/-- Source CDF integral is a proved lower bound for the actual W1 infimum over all plans. -/
theorem cdfIntegral_le_wassersteinOne {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {T : ℝ} (hT : 0 ≤ T)
    (hμ : μ (Set.Icc 0 T)ᶜ = 0) (hν : ν (Set.Icc 0 T)ᶜ = 0) :
    ENNReal.ofReal (cdfDiscrepancyIntegral μ ν T) ≤ wassersteinOne μ ν := by
  unfold wassersteinOne
  apply le_iInf
  intro π
  rw [π.cost_eq_ofReal_realCost hT hμ hν]
  exact ENNReal.ofReal_le_ofReal (π.cdfIntegral_le_realCost hT hμ hν)

#print axioms cdfIntegral_le_wassersteinOne

run_cmd do
  for name in [``transportCutIntegral_intervalIntegrable, ``TransportPlan.cdfIntegral_le_realCost,
      ``cdfIntegral_le_wassersteinOne] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_TRANSPORT_CDF_LOWER_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

import ExponentialEnergyKernel.TransportCDFLowerBound

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- At each real cut a monotone coupling never transports in both directions. -/
def CutOrdered {μ ν : Measure ℝ} (π : TransportPlan μ ν) : Prop :=
  ∀ t : ℝ,
    (∀ᵐ p ∂π.measure, leftCutIndicator p.1 t ≤ leftCutIndicator p.2 t) ∨
    (∀ᵐ p ∂π.measure, leftCutIndicator p.2 t ≤ leftCutIndicator p.1 t)

/-- No opposite cut crossings makes the lower-bound inequality an equality. -/
theorem TransportPlan.ordered_cut_cost {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (π : TransportPlan μ ν) (hordered : CutOrdered π) (t : ℝ) :
    (∫ p : ℝ×ℝ, cutMismatch t p ∂π.measure) = |cdf μ t-cdf ν t| := by
  have hf := transportCut_fst_integrable π t
  have hg := transportCut_snd_integrable π t
  rcases hordered t with hab | hba
  · have he : cutMismatch t =ᵐ[π.measure] fun p : ℝ×ℝ => leftCutIndicator p.2 t-leftCutIndicator p.1 t := by
      filter_upwards [hab] with p hp
      simpa only [cutMismatch, neg_sub] using abs_of_nonpos (sub_nonpos.mpr hp)
    rw [integral_congr_ae he, integral_sub hg hf, π.integral_snd_leftCut, π.integral_fst_leftCut]
    have hle := integral_mono_ae hf hg hab
    rw [π.integral_fst_leftCut, π.integral_snd_leftCut] at hle
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    ring
  · have he : cutMismatch t =ᵐ[π.measure] fun p : ℝ×ℝ => leftCutIndicator p.1 t-leftCutIndicator p.2 t := by
      filter_upwards [hba] with p hp
      exact abs_of_nonneg (sub_nonneg.mpr hp)
    rw [integral_congr_ae he, integral_sub hf hg, π.integral_fst_leftCut, π.integral_snd_leftCut]
    have hle := integral_mono_ae hg hf hba
    rw [π.integral_fst_leftCut, π.integral_snd_leftCut] at hle
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]

/-- Literal W1=CDF identity after consuming an actual ordered transport plan. -/
theorem wassersteinOne_eq_cdfIntegral_of_ordered_plan {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (π : TransportPlan μ ν)
    (hordered : CutOrdered π) {T : ℝ} (hT : 0 ≤ T)
    (hμ : μ (Set.Icc 0 T)ᶜ = 0) (hν : ν (Set.Icc 0 T)ᶜ = 0) :
    wassersteinOne μ ν = ENNReal.ofReal (cdfDiscrepancyIntegral μ ν T) := by
  have hlower := cdfIntegral_le_wassersteinOne hT hμ hν
  have he : (∫ p : ℝ×ℝ, |p.1-p.2| ∂π.measure) = cdfDiscrepancyIntegral μ ν T := by
    rw [π.realCost_cut_integral hμ hν]
    unfold cdfDiscrepancyIntegral
    apply intervalIntegral.integral_congr
    intro t _
    exact π.ordered_cut_cost hordered t
  have hupper := wassersteinOne_le_planCost π
  rw [π.cost_eq_ofReal_realCost hT hμ hν, he] at hupper
  exact le_antisymm hupper hlower

#print axioms wassersteinOne_eq_cdfIntegral_of_ordered_plan

run_cmd do
  for name in [``TransportPlan.ordered_cut_cost, ``wassersteinOne_eq_cdfIntegral_of_ordered_plan] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ORDERED_TRANSPORT_OPTIMALITY_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

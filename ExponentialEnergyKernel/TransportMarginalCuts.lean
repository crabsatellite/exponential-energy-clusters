import ExponentialEnergyKernel.TransportCutIdentity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory

theorem leftCutIndicator_measurable (a : ℝ) : Measurable (fun t : ℝ => leftCutIndicator a t) := by
  unfold leftCutIndicator
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const

theorem pointLeftCut_measurable (t : ℝ) : Measurable (fun a : ℝ => leftCutIndicator a t) := by
  unfold leftCutIndicator
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const

theorem transportCut_fst_measurable (t : ℝ) :
    Measurable (fun p : ℝ×ℝ => leftCutIndicator p.1 t) := (pointLeftCut_measurable t).comp measurable_fst

theorem transportCut_snd_measurable (t : ℝ) :
    Measurable (fun p : ℝ×ℝ => leftCutIndicator p.2 t) := (pointLeftCut_measurable t).comp measurable_snd

theorem transportCut_fst_integrable {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (π : TransportPlan μ ν) (t : ℝ) : Integrable (fun p : ℝ×ℝ => leftCutIndicator p.1 t) π.measure := by
  apply (integrable_const (1 : ℝ)).mono' (transportCut_fst_measurable t).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun p => by unfold leftCutIndicator; split_ifs <;> norm_num)

theorem transportCut_snd_integrable {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (π : TransportPlan μ ν) (t : ℝ) : Integrable (fun p : ℝ×ℝ => leftCutIndicator p.2 t) π.measure := by
  apply (integrable_const (1 : ℝ)).mono' (transportCut_snd_measurable t).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun p => by unfold leftCutIndicator; split_ifs <;> norm_num)

theorem integral_pointLeftCut (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    (∫ a, leftCutIndicator a t ∂μ) = cdf μ t := by
  have he : (fun a : ℝ => leftCutIndicator a t) = Set.indicator (Set.Iic t) (fun _ : ℝ => (1 : ℝ)) := by
    funext a
    simp only [leftCutIndicator, Set.indicator_apply, Set.mem_Iic]
  rw [he, ProbabilityTheory.cdf_eq_real]
  simpa only [smul_eq_mul, mul_one] using integral_indicator_const (μ := μ) (1 : ℝ) measurableSet_Iic

/-- First marginal recovers the actual CDF, on the original real cut. -/
theorem TransportPlan.integral_fst_leftCut {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (π : TransportPlan μ ν) (t : ℝ) :
    (∫ p : ℝ×ℝ, leftCutIndicator p.1 t ∂π.measure) = cdf μ t := by
  have hmap := integral_map_of_stronglyMeasurable (μ := π.measure) measurable_fst
    (pointLeftCut_measurable t).stronglyMeasurable
  rw [π.first_marginal] at hmap
  rw [← hmap, integral_pointLeftCut]

theorem TransportPlan.integral_snd_leftCut {μ ν : Measure ℝ} [IsProbabilityMeasure ν]
    (π : TransportPlan μ ν) (t : ℝ) :
    (∫ p : ℝ×ℝ, leftCutIndicator p.2 t ∂π.measure) = cdf ν t := by
  have hmap := integral_map_of_stronglyMeasurable (μ := π.measure) measurable_snd
    (pointLeftCut_measurable t).stronglyMeasurable
  rw [π.second_marginal] at hmap
  rw [← hmap, integral_pointLeftCut]

/-- Every actual transport plan pays at least the absolute difference of marginal CDFs at each cut. -/
theorem TransportPlan.cut_cost_lower {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : TransportPlan μ ν) (t : ℝ) :
    |cdf μ t-cdf ν t| ≤ ∫ p : ℝ×ℝ, |leftCutIndicator p.1 t-leftCutIndicator p.2 t| ∂π.measure := by
  have hf := transportCut_fst_integrable π t
  have hg := transportCut_snd_integrable π t
  have h := norm_integral_le_integral_norm (μ := π.measure)
    (fun p : ℝ×ℝ => leftCutIndicator p.1 t-leftCutIndicator p.2 t)
  rw [integral_sub hf hg, π.integral_fst_leftCut, π.integral_snd_leftCut] at h
  simpa only [Real.norm_eq_abs] using h

#print axioms TransportPlan.cut_cost_lower

run_cmd do
  for name in [``leftCutIndicator_measurable, ``pointLeftCut_measurable,
      ``transportCut_fst_integrable, ``transportCut_snd_integrable, ``integral_pointLeftCut,
      ``TransportPlan.integral_fst_leftCut, ``TransportPlan.integral_snd_leftCut, ``TransportPlan.cut_cost_lower] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_TRANSPORT_MARGINAL_CUTS_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

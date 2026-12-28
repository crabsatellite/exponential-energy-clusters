import ExponentialEnergyKernel.TransportMarginalCuts
import ExponentialEnergyKernel.MeasureCDFBound

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

def cutMismatch (t : ℝ) (p : ℝ×ℝ) : ℝ :=
  |leftCutIndicator p.1 t-leftCutIndicator p.2 t|

theorem cutMismatch_le_one (t : ℝ) (p : ℝ×ℝ) : cutMismatch t p ≤ 1 := by
  unfold cutMismatch leftCutIndicator
  split_ifs <;> norm_num

theorem cutMismatch_measurable (t : ℝ) : Measurable (cutMismatch t) := by
  simpa only [Real.norm_eq_abs, cutMismatch] using
    ((transportCut_fst_measurable t).sub (transportCut_snd_measurable t)).norm

theorem cutMismatch_joint_measurable :
    Measurable (fun q : ℝ×(ℝ×ℝ) => cutMismatch q.1 q.2) := by
  have hf : Measurable (fun q : ℝ×(ℝ×ℝ) => leftCutIndicator q.2.1 q.1) := by
    unfold leftCutIndicator
    exact Measurable.ite (measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst)
      measurable_const measurable_const
  have hg : Measurable (fun q : ℝ×(ℝ×ℝ) => leftCutIndicator q.2.2 q.1) := by
    unfold leftCutIndicator
    exact Measurable.ite (measurableSet_le (measurable_snd.comp measurable_snd) measurable_fst)
      measurable_const measurable_const
  simpa only [Real.norm_eq_abs, cutMismatch] using (hf.sub hg).norm

theorem cutMismatch_integrable {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (π : TransportPlan μ ν) (t : ℝ) : Integrable (cutMismatch t) π.measure :=
  ((transportCut_fst_integrable π t).sub (transportCut_snd_integrable π t)).abs

theorem cutMismatch_joint_integrable {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (π : TransportPlan μ ν) (T : ℝ) :
    Integrable (fun q : ℝ×(ℝ×ℝ) => cutMismatch q.1 q.2)
      ((volume.restrict (Set.uIoc 0 T)).prod π.measure) := by
  letI : IsFiniteMeasure (volume.restrict (Set.uIoc 0 T)) := by
    apply isFiniteMeasure_restrict.mpr
    rw [Real.volume_uIoc]
    exact ENNReal.ofReal_ne_top
  apply (integrable_const (1 : ℝ)).mono' cutMismatch_joint_measurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ cutMismatch q.1 q.2 from abs_nonneg _)]
    exact cutMismatch_le_one _ _)

/-- Fubini consumes the pointwise real-distance identity for every actual compact-span plan. -/
theorem TransportPlan.realCost_cut_integral {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (π : TransportPlan μ ν) {T : ℝ}
    (hμ : μ (Set.Icc 0 T)ᶜ = 0) (hν : ν (Set.Icc 0 T)ᶜ = 0) :
    (∫ p : ℝ×ℝ, |p.1-p.2| ∂π.measure) = ∫ t in (0 : ℝ)..T, ∫ p, cutMismatch t p ∂π.measure := by
  have hs := π.compact_support hμ hν
  have hae : ∀ᵐ p ∂π.measure, p ∈ (Set.Icc 0 T) ×ˢ (Set.Icc 0 T) := by rw [ae_iff]; exact hs
  have he : (∫ p : ℝ×ℝ, |p.1-p.2| ∂π.measure) =
      ∫ p : ℝ×ℝ, (∫ t in (0 : ℝ)..T, cutMismatch t p) ∂π.measure := by
    apply integral_congr_ae
    filter_upwards [hae] with p hp
    exact (transport_distance_cut_identity hp.1 hp.2).symm
  rw [he]
  exact (intervalIntegral_integral_swap (cutMismatch_joint_integrable π T)).symm

theorem TransportPlan.distance_integrable {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (π : TransportPlan μ ν) {T : ℝ} (hT : 0 ≤ T)
    (hμ : μ (Set.Icc 0 T)ᶜ = 0) (hν : ν (Set.Icc 0 T)ᶜ = 0) :
    Integrable (fun p : ℝ×ℝ => |p.1-p.2|) π.measure := by
  have hm : Measurable (fun p : ℝ×ℝ => |p.1-p.2|) := by
    simpa only [Real.norm_eq_abs] using
      ((measurable_fst : Measurable (Prod.fst : ℝ×ℝ → ℝ)).sub measurable_snd).norm
  apply (integrable_const T).mono' hm.aestronglyMeasurable
  have hs := π.compact_support hμ hν
  have hae : ∀ᵐ p ∂π.measure, p ∈ (Set.Icc 0 T) ×ˢ (Set.Icc 0 T) := by rw [ae_iff]; exact hs
  filter_upwards [hae] with p hp
  rw [Real.norm_eq_abs, abs_abs]
  apply abs_le.mpr
  constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]

theorem TransportPlan.cost_eq_ofReal_realCost {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (π : TransportPlan μ ν) {T : ℝ} (hT : 0 ≤ T)
    (hμ : μ (Set.Icc 0 T)ᶜ = 0) (hν : ν (Set.Icc 0 T)ᶜ = 0) :
    π.cost = ENNReal.ofReal (∫ p : ℝ×ℝ, |p.1-p.2| ∂π.measure) := by
  exact (ofReal_integral_eq_lintegral_ofReal (π.distance_integrable hT hμ hν)
    (Filter.Eventually.of_forall (fun p => abs_nonneg (p.1-p.2)))).symm

#print axioms TransportPlan.realCost_cut_integral

run_cmd do
  for name in [``cutMismatch_le_one, ``cutMismatch_measurable, ``cutMismatch_joint_measurable,
      ``cutMismatch_integrable, ``cutMismatch_joint_integrable, ``TransportPlan.realCost_cut_integral,
      ``TransportPlan.distance_integrable, ``TransportPlan.cost_eq_ofReal_realCost] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_TRANSPORT_COST_CUTS_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

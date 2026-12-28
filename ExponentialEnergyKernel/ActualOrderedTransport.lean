import ExponentialEnergyKernel.EquilibriumQuantile
import ExponentialEnergyKernel.OrderedTransportOptimality

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem monotone_leftCut_nested {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g) (t : ℝ) :
    (∀ s, leftCutIndicator (f s) t ≤ leftCutIndicator (g s) t) ∨
    (∀ s, leftCutIndicator (g s) t ≤ leftCutIndicator (f s) t) := by
  classical
  by_cases h : ∀ s, f s ≤ t → g s ≤ t
  · left
    intro s
    unfold leftCutIndicator
    by_cases hs : f s ≤ t
    · rw [if_pos hs, if_pos (h s hs)]
    · rw [if_neg hs]; split_ifs <;> norm_num
  · simp only [not_forall, Classical.not_imp] at h
    obtain ⟨s, hfs, hgs⟩ := h
    right
    intro r
    have hcut : g r ≤ t → f r ≤ t := by
      intro hgr
      by_cases hrs : r ≤ s
      · exact (hf hrs).trans hfs
      · have hsr : s ≤ r := le_of_lt (lt_of_not_ge hrs)
        exact False.elim (hgs ((hg hsr).trans hgr))
    unfold leftCutIndicator
    by_cases hr : g r ≤ t
    · rw [if_pos hr, if_pos (hcut hr)]
    · rw [if_neg hr]; split_ifs <;> norm_num

/-- The original two quantiles construct a real coupling with the exact original marginals. -/
def actualOrderedTransportPlan {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hT : 0 < T) (hx : Monotone x) : TransportPlan (empiricalMeasure x) (equilibriumMeasure T) where
  measure := unitUniformMeasure.map (fun s => (empiricalQuantile x s, equilibriumQuantile T s))
  first_marginal := by
    have hm := (empiricalQuantile_monotone hx).measurable.prodMk (equilibriumQuantile_monotone hT).measurable
    rw [Measure.map_map measurable_fst hm]
    exact empiricalQuantile_map_eq hx
  second_marginal := by
    have hm := (empiricalQuantile_monotone hx).measurable.prodMk (equilibriumQuantile_monotone hT).measurable
    rw [Measure.map_map measurable_snd hm]
    exact equilibriumQuantile_map_eq hT

theorem actualOrderedTransportPlan_ordered {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hT : 0 < T) (hx : Monotone x) : CutOrdered (actualOrderedTransportPlan hT hx) := by
  intro t
  have hm := (empiricalQuantile_monotone hx).measurable.prodMk (equilibriumQuantile_monotone hT).measurable
  have hnested := monotone_leftCut_nested (empiricalQuantile_monotone hx) (equilibriumQuantile_monotone hT) t
  rcases hnested with h | h
  · left
    apply (ae_map_iff hm.aemeasurable (measurableSet_le (transportCut_fst_measurable t) (transportCut_snd_measurable t))).mpr
    exact Filter.Eventually.of_forall h
  · right
    apply (ae_map_iff hm.aemeasurable (measurableSet_le (transportCut_snd_measurable t) (transportCut_fst_measurable t))).mpr
    exact Filter.Eventually.of_forall h

/-- Premise-free W1=CDF identity for the actual manuscript measures on the original ordered carrier. -/
theorem actual_wassersteinOne_eq_cdfIntegral {N : ℕ} {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x) :
    wassersteinOne (empiricalMeasure x) (equilibriumMeasure T) =
      ENNReal.ofReal (cdfDiscrepancyIntegral (empiricalMeasure x) (equilibriumMeasure T) T) := by
  letI : IsProbabilityMeasure (equilibriumMeasure T) := equilibriumMeasure_isProbability hT
  exact wassersteinOne_eq_cdfIntegral_of_ordered_plan (actualOrderedTransportPlan hT hx.2)
    (actualOrderedTransportPlan_ordered hT hx.2) (le_of_lt hT)
    (empiricalMeasure_compact_support hx) (equilibriumMeasure_compact_support hT)

#print axioms actual_wassersteinOne_eq_cdfIntegral

run_cmd do
  for name in [``monotone_leftCut_nested, ``actualOrderedTransportPlan,
      ``actualOrderedTransportPlan_ordered, ``actual_wassersteinOne_eq_cdfIntegral] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_ORDERED_TRANSPORT_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

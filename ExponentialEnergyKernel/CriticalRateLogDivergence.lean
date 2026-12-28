import ExponentialEnergyKernel.CriticalOuterScale

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Original critical outer logarithm diverges exactly as L=log(1/a). -/
theorem actualCriticalOuter_log_inv_tendsto_atTop {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) :
    Tendsto (fun q : ℝ => Real.log (1/actualCriticalOuterCoordinate hN hT q))
      (nhdsWithin 1 (Set.Iio 1)) atTop := by
  have ha := actualCriticalOuterCoordinate_tendsto_zero hN hT
  have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hapos : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < actualCriticalOuterCoordinate hN hT q := by
    have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), q < 1 := self_mem_nhdsWithin
    filter_upwards [hq0,hq1] with q hq hq1
    exact actual_coordinate_positive hN hT hq hq1 _
      (criticalOuterIndex_positive hN hT hm)
  have hwithin : Tendsto (actualCriticalOuterCoordinate hN hT)
      (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha,hapos⟩
  have hinv : Tendsto (fun q : ℝ => (actualCriticalOuterCoordinate hN hT q)⁻¹)
      (nhdsWithin 1 (Set.Iio 1)) atTop := tendsto_inv_nhdsGT_zero.comp hwithin
  have hlog := Real.tendsto_log_atTop.comp hinv
  apply hlog.congr'
  filter_upwards [hapos] with q hq
  simp only [Function.comp_apply,one_div]

/-- The source t/epsilon divergence is the original L=log(1/a), not a substituted scale. -/
theorem actualCritical_t_over_epsilon_tendsto_atTop {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) :
    Tendsto (fun q : ℝ =>
      ((1-q)*Real.log (1/actualCriticalOuterCoordinate hN hT q))/(1-q))
      (nhdsWithin 1 (Set.Iio 1)) atTop := by
  have hlog := actualCriticalOuter_log_inv_tendsto_atTop hN hT hm
  apply hlog.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  have he : 1-q ≠ 0 := ne_of_gt (sub_pos.mpr hq)
  field_simp [he]

#print axioms actualCritical_t_over_epsilon_tendsto_atTop

run_cmd do
  for name in [``actualCriticalOuter_log_inv_tendsto_atTop, ``actualCritical_t_over_epsilon_tendsto_atTop] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "CRITICAL_RATE_LOG_DIVERGENCE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

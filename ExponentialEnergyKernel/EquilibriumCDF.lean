import ExponentialEnergyKernel.EmpiricalMeasures

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem equilibriumMeasure_Iic_below {T t : ℝ} (hT : 0 < T) (ht : t < 0) :
    equilibriumMeasure T (Set.Iic t) = 0 := by
  have he : Set.Iic t ∩ Set.Icc 0 T = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro s hs
    have hst : s ≤ t := hs.1
    have hs0 := hs.2.1
    linarith
  have hzero : (0 : ℝ) ∉ Set.Iic t := not_le.mpr ht
  have hright : T ∉ Set.Iic t := by change ¬ T ≤ t; linarith
  unfold equilibriumMeasure
  rw [Measure.smul_apply, Measure.add_apply, Measure.add_apply,
    Measure.restrict_apply measurableSet_Iic, he]
  simp only [Measure.dirac_apply, Set.indicator_apply, hzero, hright, if_false,
    measure_empty, zero_add, smul_zero]

theorem equilibriumMeasure_Iic_above {T t : ℝ} (hT : 0 < T) (ht : T ≤ t) :
    equilibriumMeasure T (Set.Iic t) = 1 := by
  have he : Set.Iic t ∩ Set.Icc 0 T = Set.Icc 0 T := by
    apply Set.inter_eq_right.mpr
    intro s hs
    exact hs.2.trans ht
  have hzero : (0 : ℝ) ∈ Set.Iic t := (le_of_lt hT).trans ht
  have hright : T ∈ Set.Iic t := ht
  have hmass := equilibriumMeasure_univ hT
  unfold equilibriumMeasure at hmass ⊢
  rw [Measure.smul_apply, Measure.add_apply, Measure.add_apply,
    Measure.restrict_apply measurableSet_Iic, he]
  rw [Measure.smul_apply, Measure.add_apply, Measure.add_apply, Measure.restrict_apply_univ] at hmass
  simpa only [Measure.dirac_apply_of_mem hzero, Measure.dirac_apply_of_mem hright,
    Measure.dirac_apply_of_mem (Set.mem_univ _)] using hmass

/-- Exact CDF of the literal source equilibrium measure, at every real point and both atoms. -/
theorem equilibriumMeasure_cdf {T : ℝ} (hT : 0 < T) (t : ℝ) :
    cdf (equilibriumMeasure T) t = equilibriumCDF T t := by
  letI : IsProbabilityMeasure (equilibriumMeasure T) := equilibriumMeasure_isProbability hT
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def]
  unfold equilibriumCDF
  by_cases ht0 : t < 0
  · rw [if_pos ht0, equilibriumMeasure_Iic_below hT ht0, ENNReal.toReal_zero]
  · rw [if_neg ht0]
    by_cases htT : t < T
    · rw [if_pos htT, equilibriumMeasure_Iic_interior hT (le_of_not_gt ht0) htT,
        ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal (show 0 ≤ T+2 by linarith),
        ENNReal.toReal_ofReal (show 0 ≤ t+1 by linarith)]
      ring
    · rw [if_neg htT, equilibriumMeasure_Iic_above hT (le_of_not_gt htT), ENNReal.toReal_one]

theorem empiricalMeasure_compact_support {N : ℕ} {T : ℝ} {x : Fin (N+1) → ℝ}
    (hx : feasible T x) : empiricalMeasure x (Set.Icc 0 T)ᶜ = 0 := by
  unfold empiricalMeasure
  rw [Measure.smul_apply, Measure.finsetSum_apply]
  have he : (∑ j : Fin (N+1), Measure.dirac (x j) (Set.Icc 0 T)ᶜ) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hj : x j ∉ (Set.Icc 0 T)ᶜ := by simpa only [Set.mem_compl_iff, not_not] using hx.1 j
    simp only [Measure.dirac_apply, Set.indicator_apply, hj, if_false]
  rw [he, smul_zero]

theorem equilibriumMeasure_compact_support {T : ℝ} (hT : 0 < T) :
    equilibriumMeasure T (Set.Icc 0 T)ᶜ = 0 := by
  have hzero : (0 : ℝ) ∉ (Set.Icc 0 T)ᶜ := by simp only [Set.mem_compl_iff, Set.mem_Icc, le_refl, true_and, not_le]; linarith
  have hright : T ∉ (Set.Icc 0 T)ᶜ := by simp only [Set.mem_compl_iff, Set.mem_Icc, le_refl, and_true, not_le]; linarith
  unfold equilibriumMeasure
  rw [Measure.smul_apply, Measure.add_apply, Measure.add_apply,
    Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty]
  simp only [Measure.dirac_apply, Set.indicator_apply, hzero, hright, if_false, zero_add, smul_zero]

#print axioms equilibriumMeasure_cdf

run_cmd do
  for name in [``equilibriumMeasure_Iic_below, ``equilibriumMeasure_Iic_above,
      ``equilibriumMeasure_cdf, ``empiricalMeasure_compact_support, ``equilibriumMeasure_compact_support] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_EQUILIBRIUM_CDF_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

import ExponentialEnergyKernel.EmpiricalQuantile
import ExponentialEnergyKernel.EquilibriumCDF

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Literal quantile of both source endpoint atoms and its constant interior density. -/
def equilibriumQuantile (T s : ℝ) : ℝ := min T (max 0 ((T+2)*s-1))

theorem equilibriumQuantile_monotone {T : ℝ} (hT : 0 < T) : Monotone (equilibriumQuantile T) := by
  intro s t hst
  unfold equilibriumQuantile
  apply min_le_min le_rfl
  apply max_le_max le_rfl
  have hm := mul_le_mul_of_nonneg_left hst (show 0 ≤ T+2 by linarith)
  linarith

theorem equilibriumQuantile_range {T : ℝ} (hT : 0 < T) (s : ℝ) :
    equilibriumQuantile T s ∈ Set.Icc 0 T := by
  unfold equilibriumQuantile
  exact ⟨le_min (le_of_lt hT) (le_max_left _ _), min_le_left _ _⟩

theorem equilibriumQuantile_cut_interior {T t s : ℝ} (hT : 0 < T) (ht0 : 0 ≤ t) (htT : t < T) :
    equilibriumQuantile T s ≤ t ↔ s ≤ (t+1)/(T+2) := by
  unfold equilibriumQuantile
  rw [min_le_iff, max_le_iff]
  have hA : 0 < T+2 := by linarith
  rw [le_div_iff₀ hA]
  constructor
  · intro h
    rcases h with h | h
    · linarith
    · nlinarith [h.2]
  · intro h
    right
    exact ⟨ht0, by nlinarith⟩

/-- The source equilibrium quantile maps unit uniform mass to the literal source probability measure. -/
theorem equilibriumQuantile_map_eq {T : ℝ} (hT : 0 < T) :
    unitUniformMeasure.map (equilibriumQuantile T) = equilibriumMeasure T := by
  have hm := (equilibriumQuantile_monotone hT).measurable
  haveI : IsProbabilityMeasure (unitUniformMeasure.map (equilibriumQuantile T)) := Measure.isProbabilityMeasure_map hm.aemeasurable
  haveI : IsProbabilityMeasure (equilibriumMeasure T) := equilibriumMeasure_isProbability hT
  apply Measure.eq_of_cdf
  ext t
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, Measure.map_apply hm measurableSet_Iic]
  unfold unitUniformMeasure
  rw [Measure.restrict_apply (hm measurableSet_Iic), equilibriumMeasure_cdf hT]
  unfold equilibriumCDF
  by_cases ht0 : t < 0
  · rw [if_pos ht0]
    have he : equilibriumQuantile T ⁻¹' Set.Iic t ∩ Set.Ico 0 1 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro s hs
      have hst : equilibriumQuantile T s ≤ t := hs.1
      have hq := (equilibriumQuantile_range hT s).1
      linarith
    rw [he, measure_empty, ENNReal.toReal_zero]
  · rw [if_neg ht0]
    by_cases htT : t < T
    · rw [if_pos htT]
      have hA : 0 < T+2 := by linarith
      have hr : 0 ≤ (t+1)/(T+2) := div_nonneg (by linarith) (le_of_lt hA)
      have hr1 : (t+1)/(T+2) < 1 := (div_lt_iff₀ hA).mpr (by linarith)
      have he : equilibriumQuantile T ⁻¹' Set.Iic t ∩ Set.Ico 0 1 = Set.Icc 0 ((t+1)/(T+2)) := by
        ext s
        constructor
        · intro hs
          exact ⟨hs.2.1, (equilibriumQuantile_cut_interior hT (le_of_not_gt ht0) htT).mp hs.1⟩
        · intro hs
          exact ⟨(equilibriumQuantile_cut_interior hT (le_of_not_gt ht0) htT).mpr hs.2,
            hs.1, hs.2.trans_lt hr1⟩
      rw [he, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hr]
    · rw [if_neg htT]
      have he : equilibriumQuantile T ⁻¹' Set.Iic t ∩ Set.Ico 0 1 = Set.Ico 0 1 := by
        apply Set.inter_eq_right.mpr
        intro s _
        exact (equilibriumQuantile_range hT s).2.trans (le_of_not_gt htT)
      rw [he, Real.volume_Ico]
      norm_num

#print axioms equilibriumQuantile_map_eq

run_cmd do
  for name in [``equilibriumQuantile_monotone, ``equilibriumQuantile_range,
      ``equilibriumQuantile_cut_interior, ``equilibriumQuantile_map_eq] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_EQUILIBRIUM_QUANTILE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

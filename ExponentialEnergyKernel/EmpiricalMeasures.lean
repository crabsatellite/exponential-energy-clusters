import ExponentialEnergyKernel.CountCDFGeometry
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset Set MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Literal equal-weight empirical measure of all original points, including repetitions. -/
def empiricalMeasure {N : ℕ} (x : Fin (N+1) → ℝ) : Measure ℝ :=
  ((N+1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ j : Fin (N+1), Measure.dirac (x j)

/-- Literal source equilibrium measure, including both unit endpoint atoms before normalization. -/
def equilibriumMeasure (T : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (T+2))⁻¹ •
    (Measure.dirac (0 : ℝ)+Measure.dirac T+volume.restrict (Set.Icc 0 T))

instance empiricalMeasure_isProbability {N : ℕ} (x : Fin (N+1) → ℝ) :
    IsProbabilityMeasure (empiricalMeasure x) := by
  constructor
  unfold empiricalMeasure
  rw [Measure.smul_apply, Measure.finsetSum_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Nat.succ_ne_zero N) (by simp)

/-- The actual empirical measure's Iic mass is exactly the original full point count. -/
theorem empiricalMeasure_Iic {N : ℕ} (x : Fin (N+1) → ℝ) (t : ℝ) :
    empiricalMeasure x (Set.Iic t) =
      ((N+1 : ℕ) : ℝ≥0∞)⁻¹*(actualCDFCount x t : ℝ≥0∞) := by
  classical
  unfold empiricalMeasure actualCDFCount
  rw [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  congr 1
  simp only [Measure.dirac_apply, Set.indicator_apply, Set.mem_Iic, Pi.one_apply,
    Finset.sum_boole]

/-- The checked finite count is the actual probability CDF, not a substitute statistic. -/
theorem empiricalMeasure_cdf {N : ℕ} (x : Fin (N+1) → ℝ) (t : ℝ) :
    cdf (empiricalMeasure x) t = countCDF x t := by
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, empiricalMeasure_Iic,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  unfold countCDF
  ring

theorem equilibriumMeasure_univ {T : ℝ} (hT : 0 < T) : equilibriumMeasure T Set.univ = 1 := by
  have hA : 0 < T+2 := by linarith
  unfold equilibriumMeasure
  rw [Measure.smul_apply, Measure.add_apply, Measure.add_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero, smul_eq_mul]
  have he : 1+1+ENNReal.ofReal T = ENNReal.ofReal (T+2) := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal (1 : ℝ) by simp,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1),
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1+1) (le_of_lt hT)]
    congr 1
    ring
  rw [he]
  exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hA)) ENNReal.ofReal_ne_top

theorem equilibriumMeasure_isProbability {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (equilibriumMeasure T) := ⟨equilibriumMeasure_univ hT⟩

/-- Interior Iic mass keeps the source's atom at zero and its actual Lebesgue density. -/
theorem equilibriumMeasure_Iic_interior {T t : ℝ} (hT : 0 < T) (ht0 : 0 ≤ t) (htT : t < T) :
    equilibriumMeasure T (Set.Iic t) = (ENNReal.ofReal (T+2))⁻¹*ENNReal.ofReal (t+1) := by
  have he : Set.Iic t ∩ Set.Icc 0 T = Set.Icc 0 t := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · intro hs; exact ⟨hs.2.1, hs.1⟩
    · intro hs; exact ⟨hs.2, hs.1, hs.2.trans (le_of_lt htT)⟩
  unfold equilibriumMeasure
  rw [Measure.smul_apply, Measure.add_apply, Measure.add_apply, Measure.restrict_apply measurableSet_Iic,
    he, Real.volume_Icc]
  have hzero : (0 : ℝ) ∈ Set.Iic t := ht0
  have hnot : T ∉ Set.Iic t := not_le.mpr htT
  rw [Measure.dirac_apply_of_mem hzero]
  simp only [Measure.dirac_apply, Set.indicator_apply, hnot, if_false, add_zero, sub_zero, smul_eq_mul]
  have hadd : 1+ENNReal.ofReal t = ENNReal.ofReal (t+1) := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal (1 : ℝ) by simp,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) ht0]
    congr 1
    ring
  rw [hadd]

#print axioms empiricalMeasure_cdf
#print axioms equilibriumMeasure_Iic_interior

run_cmd do
  for name in [``empiricalMeasure_isProbability, ``empiricalMeasure_Iic, ``empiricalMeasure_cdf,
      ``equilibriumMeasure_univ, ``equilibriumMeasure_isProbability, ``equilibriumMeasure_Iic_interior] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_EMPIRICAL_MEASURES_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

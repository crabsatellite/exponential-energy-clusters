import ExponentialEnergyKernel.EquilibriumCDF
import ExponentialEnergyKernel.CountCDFUniform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory

/-- The manuscript's integral of absolute differences of the two actual probability CDFs. -/
def cdfDiscrepancyIntegral (μ ν : Measure ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, |cdf μ t-cdf ν t|

theorem cdfDiscrepancy_intervalIntegrable (μ ν : Measure ℝ) (T : ℝ) :
    IntervalIntegrable (fun t : ℝ => |cdf μ t-cdf ν t|) volume 0 T :=
  ((monotone_cdf μ).intervalIntegrable.sub (monotone_cdf ν).intervalIntegrable).abs

/-- Literal source integration of the uniform actual CDF estimate. This alone is not W1. -/
theorem cdfDiscrepancyIntegral_le_of_bound {μ ν : Measure ℝ} {T B : ℝ} (hT : 0 ≤ T)
    (hbound : ∀ t : ℝ, |cdf μ t-cdf ν t| ≤ B) :
    0 ≤ cdfDiscrepancyIntegral μ ν T ∧ cdfDiscrepancyIntegral μ ν T ≤ T*B := by
  have hi := cdfDiscrepancy_intervalIntegrable μ ν T
  have hnonneg := intervalIntegral.integral_nonneg_of_forall (μ := volume) hT
    (fun t : ℝ => abs_nonneg (cdf μ t-cdf ν t))
  have hle := intervalIntegral.integral_mono_on hT hi
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => B) volume 0 T)
    (fun t _ => hbound t)
  have hconst : (∫ t in (0 : ℝ)..T, B) = T*B := by
    rw [intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
  rw [hconst] at hle
  exact ⟨hnonneg, hle⟩

/-- Full CDF error of the two literal original probability measures, for every real argument. -/
theorem fixed_length_eventual_actualCDF_bound {T : ℝ} (hT : 0 < T) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 0 < N → ∀ x : Fin (N+1) → ℝ,
      feasible T x →
      (∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y) →
      ∀ t : ℝ, |cdf (empiricalMeasure x) t-cdf (equilibriumMeasure T) t| ≤
        empiricalCDFBudget T/((N+1 : ℕ) : ℝ) := by
  obtain ⟨K, hK⟩ := fixed_length_eventual_countCDF_uniform hT
  refine ⟨K, ?_⟩
  intro N hKN hN x hx hmin t
  rw [empiricalMeasure_cdf, equilibriumMeasure_cdf hT]
  exact hK N hKN hN x hx hmin t

/-- Actual source CDF integration has uniform O_T(1/n), without assuming a transport identity. -/
theorem fixed_length_eventual_actualCDF_integral {T : ℝ} (hT : 0 < T) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 0 < N → ∀ x : Fin (N+1) → ℝ,
      feasible T x →
      (∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y) →
      0 ≤ cdfDiscrepancyIntegral (empiricalMeasure x) (equilibriumMeasure T) T ∧
      cdfDiscrepancyIntegral (empiricalMeasure x) (equilibriumMeasure T) T ≤
        T*empiricalCDFBudget T/((N+1 : ℕ) : ℝ) := by
  obtain ⟨K, hK⟩ := fixed_length_eventual_actualCDF_bound hT
  refine ⟨K, ?_⟩
  intro N hKN hN x hx hmin
  have hi := cdfDiscrepancyIntegral_le_of_bound (le_of_lt hT) (hK N hKN hN x hx hmin)
  have hid : T*(empiricalCDFBudget T/((N+1 : ℕ) : ℝ)) =
      T*empiricalCDFBudget T/((N+1 : ℕ) : ℝ) := by ring
  rw [hid] at hi
  exact hi

#print axioms fixed_length_eventual_actualCDF_integral

run_cmd do
  for name in [``cdfDiscrepancy_intervalIntegrable, ``cdfDiscrepancyIntegral_le_of_bound,
      ``fixed_length_eventual_actualCDF_bound, ``fixed_length_eventual_actualCDF_integral] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CDF_INTEGRAL_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

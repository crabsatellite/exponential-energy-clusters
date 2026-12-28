import ExponentialEnergyKernel.UnitIntervalResidues
import ExponentialEnergyKernel.IntegralLogBounds

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

theorem unitMultiplicity_lower_threshold (n : ℕ) (hn : 3 ≤ n) :
    lengthThreshold n (unitMultiplicity n) < (1 : WithTop ℝ) := by
  have hm := (unitMultiplicity_source_residues n hn).1
  have hmreal : (0 : ℝ) < (unitMultiplicity n : ℝ) := by exact_mod_cast hm
  have harg : 1 < 1+1/(unitMultiplicity n : ℝ) := by
    have hp := one_div_pos.mpr hmreal
    linarith
  have hlog : 0 < Real.log (1+1/(unitMultiplicity n : ℝ)) := Real.log_pos harg
  have hcoef := (unitMultiplicity_real_coefficient_bounds n hn).1
  have hprod := mul_le_mul_of_nonneg_right hcoef (le_of_lt hlog)
  have hbound := (source_logarithmic_bounds hmreal).1
  have hfinite : finiteLengthThreshold n (unitMultiplicity n) < 1 :=
    lt_of_le_of_lt hprod hbound
  have hmne := ne_of_gt hm
  simp only [lengthThreshold, if_neg hmne]
  exact_mod_cast hfinite

theorem unitMultiplicity_upper_finite_threshold (n : ℕ) (hn : 3 ≤ n)
    (hm : 2 ≤ unitMultiplicity n) :
    1 < finiteLengthThreshold n (unitMultiplicity n-1) := by
  have hmr : (2 : ℝ) ≤ (unitMultiplicity n : ℝ) := by exact_mod_cast hm
  have hr : 0 < (unitMultiplicity n : ℝ)-1 := by linarith
  have hsource := (source_logarithmic_bounds hr).2
  have hbound : 1 < (unitMultiplicity n : ℝ)*
      Real.log (1+1/((unitMultiplicity n : ℝ)-1)) := by simpa using hsource
  have harg : 1 < 1+1/((unitMultiplicity n : ℝ)-1) := by
    have hp := one_div_pos.mpr hr
    linarith
  have hlog := Real.log_pos harg
  have hcoef := (unitMultiplicity_real_coefficient_bounds n hn).2
  have hprod := mul_le_mul_of_nonneg_right hcoef (le_of_lt hlog)
  have hmone : 1 ≤ unitMultiplicity n := by omega
  rw [finiteLengthThreshold, Nat.cast_sub hmone, Nat.cast_one]
  have hcoeff : (n : ℝ)-2*((unitMultiplicity n : ℝ)-1)-1 =
      (n : ℝ)-2*(unitMultiplicity n : ℝ)+1 := by ring
  rw [hcoeff]
  exact lt_of_lt_of_le hbound hprod

theorem unitMultiplicity_upper_threshold (n : ℕ) (hn : 3 ≤ n) :
    (1 : WithTop ℝ) < lengthThreshold n (unitMultiplicity n-1) := by
  have hmpos := (unitMultiplicity_source_residues n hn).1
  by_cases hmone : unitMultiplicity n = 1
  · simp [lengthThreshold, hmone]
  · have hm : 2 ≤ unitMultiplicity n := by omega
    have hmne : unitMultiplicity n-1 ≠ 0 := by omega
    simp only [lengthThreshold, if_neg hmne]
    exact_mod_cast unitMultiplicity_upper_finite_threshold n hn hm

/-- The exact source floor is in the paper's admissible strict/inclusive unit-length interval. -/
theorem unitMultiplicity_threshold_data (n : ℕ) (hn : 3 ≤ n) :
    0 < unitMultiplicity n ∧ 2*unitMultiplicity n+1 ≤ n ∧
      lengthThreshold n (unitMultiplicity n) < (1 : WithTop ℝ) ∧
      (1 : WithTop ℝ) ≤ lengthThreshold n (unitMultiplicity n-1) := by
  have hres := unitMultiplicity_source_residues n hn
  exact ⟨hres.1, hres.2.1, unitMultiplicity_lower_threshold n hn,
    le_of_lt (unitMultiplicity_upper_threshold n hn)⟩

#print axioms unitMultiplicity_threshold_data

run_cmd do
  for name in [``unitMultiplicity_lower_threshold, ``unitMultiplicity_upper_threshold,
      ``unitMultiplicity_threshold_data] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

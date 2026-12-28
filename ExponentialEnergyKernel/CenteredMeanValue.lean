import ExponentialEnergyKernel.CenteredDerivativeRemainder
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- The source derivative estimate is bounded away from zero on its large-C range. -/
theorem phaseFixedLengthDerivative_negative {n theta C D : ℝ} (hn : 0 < n)
    (hC : 2 ≤ C) (ht : |theta| ≤ 1/2) (hbudget : n/C ≤ D)
    (hlarge : 2*(D+8) ≤ n*C) :
    phaseFixedLengthDerivative n theta C ≤ -n/(2*C^2) := by
  have hCp : 0 < C := by linarith
  have he := phaseFixedLengthDerivative_remainder (le_of_lt hn) hC ht hbudget
  have hu := (abs_le.mp he).2
  have hterm : (D+8)*(1/C)^3 ≤ n/(2*C^2) := by
    have hid : (D+8)*(1/C)^3 = (D+8)/C^3 := by field_simp [ne_of_gt hCp]
    rw [hid]
    apply (div_le_div_iff₀ (pow_pos hCp 3) (show 0 < 2*C^2 by positivity)).mpr
    have hm := mul_le_mul_of_nonneg_right hlarge (sq_nonneg C)
    nlinarith
  have hid : n/C^2 = 2*(n/(2*C^2)) := by ring
  rw [neg_div]
  rw [hid] at hu
  linarith only [hu, hterm]

/-- Literal mean-value residual-to-parameter transport, with the phase held constant. -/
theorem phaseFixedLength_mean_value_bound {n theta a b c : ℝ} (hab : a < b)
    (ha : 1/2 < a) (ht : |theta| ≤ 1/2) (hc : 0 < c)
    (hderiv : ∀ C ∈ Set.Icc a b, phaseFixedLengthDerivative n theta C ≤ -c) :
    |b-a| ≤ |phaseFixedLength n theta b-phaseFixedLength n theta a|/c := by
  have hcont : ContinuousOn (phaseFixedLength n theta) (Set.Icc a b) := by
    intro C hCab
    exact (hasDerivAt_phaseFixedLength (lt_of_lt_of_le ha hCab.1) ht).continuousAt.continuousWithinAt
  have hderivAt : ∀ C ∈ Set.Ioo a b,
      HasDerivAt (phaseFixedLength n theta) (phaseFixedLengthDerivative n theta C) C := by
    intro C hCab
    exact hasDerivAt_phaseFixedLength (lt_trans ha hCab.1) ht
  obtain ⟨C, hCab, he⟩ := exists_hasDerivAt_eq_slope
    (phaseFixedLength n theta) (phaseFixedLengthDerivative n theta) hab hcont hderivAt
  have hdc := hderiv C ⟨le_of_lt hCab.1, le_of_lt hCab.2⟩
  have hgap : 0 < b-a := sub_pos.mpr hab
  have heprod : phaseFixedLengthDerivative n theta C*(b-a) =
      phaseFixedLength n theta b-phaseFixedLength n theta a :=
    (eq_div_iff (ne_of_gt hgap)).mp he
  have hm := mul_le_mul_of_nonneg_right hdc (le_of_lt hgap)
  have heabs := neg_le_abs (phaseFixedLength n theta b-phaseFixedLength n theta a)
  rw [abs_of_pos hgap]
  apply (le_div_iff₀ hc).mpr
  nlinarith

#print axioms phaseFixedLength_mean_value_bound

run_cmd do
  for name in [``phaseFixedLengthDerivative_negative, ``phaseFixedLength_mean_value_bound] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "PHASE_FIXED_MEAN_VALUE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

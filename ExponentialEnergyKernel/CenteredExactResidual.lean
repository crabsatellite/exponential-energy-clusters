import ExponentialEnergyKernel.CenteredApproximationResidual
import ExponentialEnergyKernel.CenteredLengthDerivative

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

def centerResidualBudget (A : ℝ) : ℝ :=
  8*(3*A*(centerCorrectionBudget A)^2+A^2*centerCorrectionBudget A)+16*A^4*(2*A+8)

/-- The source approximation stays in the guarded exact-length range for large original n. -/
theorem centerApproximation_guards {A n theta : ℝ} (hA : 0 < A) (hn : 1 ≤ n)
    (ht : |theta| ≤ 1/2) (hsmall : centerCorrectionBudget A*(1/n)^2 ≤ 1/2)
    (hnbig : 4*A ≤ n) :
    2 ≤ centerApproximation A n theta ∧
      n/centerApproximation A n theta ≤ 2*A ∧
      1/centerApproximation A n theta ≤ 2*A*(1/n) := by
  have hnp : 0 < n := by linarith
  have ht0 : 0 ≤ 1/n := le_of_lt (one_div_pos.mpr hnp)
  have ht1 : 1/n ≤ 1 := (div_le_iff₀ hnp).mpr (by linarith)
  have hcorr := centerRelativeCorrection_bound hA ht ht0 ht1
  have habs := abs_le.mp (hcorr.trans hsmall)
  have hden : 1/2 ≤ 1+centerRelativeCorrection A (1/n) theta := by linarith
  have hdenp : 0 < 1+centerRelativeCorrection A (1/n) theta := by linarith
  have hfactor := centerApproximation_factor (theta := theta) (ne_of_gt hA) (ne_of_gt hnp)
  have htwo : 2 ≤ (n/A)*(1/2) := by
    have hnA : 4 ≤ n/A := (le_div_iff₀ hA).mpr (by linarith)
    linarith
  have hbig : 2 ≤ centerApproximation A n theta := by
    rw [hfactor]
    exact htwo.trans (mul_le_mul_of_nonneg_left hden (le_of_lt (div_pos hnp hA)))
  have hinv := centerApproximation_inverse (theta := theta)
    (ne_of_gt hA) (ne_of_gt hnp) (ne_of_gt hdenp)
  have hninv : n/centerApproximation A n theta = A/(1+centerRelativeCorrection A (1/n) theta) := by
    rw [div_eq_mul_one_div, hinv]
    field_simp [ne_of_gt hnp, ne_of_gt hdenp]
  have hquot : n/centerApproximation A n theta ≤ 2*A := by
    rw [hninv]
    apply (div_le_iff₀ hdenp).mpr
    have hm := mul_le_mul_of_nonneg_left hden (show 0 ≤ 2*A by positivity)
    nlinarith
  have hzinv : 1/centerApproximation A n theta ≤ 2*A*(1/n) := by
    rw [hinv]
    apply (div_le_iff₀ hdenp).mpr
    have hm := mul_le_mul_of_nonneg_left hden (show 0 ≤ 2*A*(1/n) by positivity)
    nlinarith
  exact ⟨hbig, hquot, hzinv⟩

/-- The exact source right side at its fixed-phase approximation has O(n^-4) residual. -/
theorem centerApproximation_exact_length_residual {A n theta : ℝ} (hA : 0 < A) (hn : 1 ≤ n)
    (ht : |theta| ≤ 1/2) (hsmall : centerCorrectionBudget A*(1/n)^2 ≤ 1/2)
    (hnbig : 4*A ≤ n) :
    |phaseFixedLength n theta (centerApproximation A n theta)+2-A| ≤
      centerResidualBudget A*(1/n)^4 := by
  obtain ⟨hC, hbudget, hzinv⟩ := centerApproximation_guards hA hn ht hsmall hnbig
  have hCp : 0 < centerApproximation A n theta := by linarith
  have hz : 0 < 1/centerApproximation A n theta := one_div_pos.mpr hCp
  have hzh : 1/centerApproximation A n theta ≤ 1/2 :=
    (div_le_iff₀ hCp).mpr (by linarith)
  have hb : n*(1/centerApproximation A n theta) ≤ 2*A := by
    simpa only [mul_one_div] using hbudget
  have hlen := uniform_centered_length_remainder (show 0 ≤ n by linarith) hz hzh ht hb
  rw [phaseFixedLength_transport (by linarith) ht] at hlen
  have hpoly := centerApproximation_polynomial_residual_bound hA hn ht hsmall
  have hzpow : (1/centerApproximation A n theta)^4 ≤ 16*A^4*(1/n)^4 := by
    have hm := pow_le_pow_left₀ (le_of_lt hz) hzinv 4
    convert hm using 1 <;> ring
  have hlen' := mul_le_mul_of_nonneg_left hzpow (show 0 ≤ 2*A+8 by linarith)
  have he : phaseFixedLength n theta (centerApproximation A n theta)+2-A =
      (phaseFixedLength n theta (centerApproximation A n theta)+2-
        centeredLengthPolynomial n theta (1/centerApproximation A n theta))+
      (centeredLengthPolynomial n theta (1/centerApproximation A n theta)-A) := by ring
  rw [he]
  have htri := abs_add_le
    (phaseFixedLength n theta (centerApproximation A n theta)+2-
      centeredLengthPolynomial n theta (1/centerApproximation A n theta))
    (centeredLengthPolynomial n theta (1/centerApproximation A n theta)-A)
  rw [abs_sub_comm (centeredLengthPolynomial n theta (1/centerApproximation A n theta)) A] at htri
  unfold centerResidualBudget
  nlinarith

#print axioms centerApproximation_exact_length_residual

run_cmd do
  for name in [``centerApproximation_guards, ``centerApproximation_exact_length_residual] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "PHASE_FIXED_EXACT_RESIDUAL_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

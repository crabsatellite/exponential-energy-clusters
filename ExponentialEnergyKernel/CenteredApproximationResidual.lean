import ExponentialEnergyKernel.CenteredApproximationAlgebra

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

def centerCorrectionBudget (A : ℝ) : ℝ := A*(2*A+1)

theorem center_phase_coefficients_bound {A theta : ℝ} (hA : 0 < A) (ht : |theta| ≤ 1/2) :
    |centerFirstCoefficient A theta| ≤ A+1 ∧ |centerPhaseCoefficient theta| ≤ 1 ∧
      |1/12-theta^2| ≤ 1 := by
  have hs := mul_self_le_mul_self (abs_nonneg theta) ht
  have hs' : theta^2 ≤ (1/2 : ℝ)^2 := by simpa only [← pow_two, sq_abs] using hs
  have hts : theta^2 ≤ 1/4 := by nlinarith
  have hb : |4*theta^2-1| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg theta]
  refine ⟨?_, ?_, ?_⟩
  · unfold centerFirstCoefficient
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg theta]
  · unfold centerPhaseCoefficient
    rw [abs_div, abs_mul]
    norm_num
    have hm := mul_le_mul ht hb (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/2)
    linarith
  · apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg theta]

theorem centerRelativeCorrection_bound {A theta t : ℝ} (hA : 0 < A)
    (ht : |theta| ≤ 1/2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |centerRelativeCorrection A t theta| ≤ centerCorrectionBudget A*t^2 := by
  obtain ⟨hB, hc, _⟩ := center_phase_coefficients_bound hA ht
  have hp2 := sq_nonneg t
  have hp3 : 0 ≤ t^3 := pow_nonneg ht0 3
  have hpow : t^3 ≤ t^2 := by nlinarith [mul_le_mul_of_nonneg_left ht1 hp2]
  have hfirst : |A*centerFirstCoefficient A theta*t^2| ≤ A*(A+1)*t^2 := by
    rw [abs_mul, abs_mul, abs_of_pos hA, abs_of_nonneg hp2]
    have hm := mul_le_mul_of_nonneg_left hB (le_of_lt hA)
    exact mul_le_mul_of_nonneg_right hm hp2
  have hsecond : |A^2*centerPhaseCoefficient theta*t^3| ≤ A^2*t^2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg A), abs_of_nonneg hp3]
    have hm := mul_le_mul_of_nonneg_left hc (sq_nonneg A)
    have hprod := mul_le_mul_of_nonneg_right hm hp3
    have hprod' : A^2*|centerPhaseCoefficient theta| * t^3 ≤ A^2*t^3 := by
      simpa only [mul_one] using hprod
    exact hprod'.trans (mul_le_mul_of_nonneg_left hpow (sq_nonneg A))
  unfold centerRelativeCorrection centerCorrectionBudget
  have htri := abs_add_le (A*centerFirstCoefficient A theta*t^2) (A^2*centerPhaseCoefficient theta*t^3)
  nlinarith

/-- Quantitative fourth-order numerator bound, uniform in the source phase. -/
theorem centered_residual_numerator_bound {A b e K t : ℝ} (hA : 0 < A) (hb : |b| ≤ 1)
    (hK : 0 ≤ K) (ht : 0 ≤ t) (he : |e| ≤ K*t^2) (hesmall : |e| ≤ 1/2) :
    |2*A*e^2+A*e^3-b*A^2*e*t^2| ≤ (3*A*K^2+A^2*K)*t^4 := by
  have hp2 := sq_nonneg t
  have hp4 : 0 ≤ t^4 := pow_nonneg ht 4
  have hsq : e^2 ≤ K^2*t^4 := by
    have hm := mul_self_le_mul_self (abs_nonneg e) he
    have hm' : e^2 ≤ (K*t^2)^2 := by simpa only [← pow_two, sq_abs] using hm
    nlinarith
  have hfirst : |2*A*e^2| ≤ 2*A*K^2*t^4 := by
    rw [abs_of_nonneg (show 0 ≤ 2*A*e^2 by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2*A by positivity)]
  have hcube : |e^3| ≤ K^2*t^4 := by
    rw [abs_pow]
    have hm := mul_le_mul_of_nonneg_right (show |e| ≤ 1 by linarith) (sq_nonneg |e|)
    rw [sq_abs] at hm
    nlinarith [sq_abs e]
  have hsecond : |A*e^3| ≤ A*K^2*t^4 := by
    rw [abs_mul, abs_of_pos hA]
    nlinarith [mul_le_mul_of_nonneg_left hcube (le_of_lt hA)]
  have hthird : |b*A^2*e*t^2| ≤ A^2*K*t^4 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg A), abs_of_nonneg hp2]
    have h1 := mul_le_mul_of_nonneg_right hb (sq_nonneg A)
    have h1' : |b| * A^2 ≤ A^2 := by simpa only [one_mul] using h1
    have h2 := mul_le_mul h1' he (abs_nonneg e) (sq_nonneg A)
    have h3 := mul_le_mul_of_nonneg_right h2 hp2
    nlinarith
  have htri : |2*A*e^2+A*e^3-b*A^2*e*t^2| ≤
      |2*A*e^2+A*e^3|+|b*A^2*e*t^2| := by
    have heq : 2*A*e^2+A*e^3-b*A^2*e*t^2 = (2*A*e^2+A*e^3)+(-(b*A^2*e*t^2)) := by ring
    rw [heq]
    simpa only [abs_neg] using abs_add_le (2*A*e^2+A*e^3) (-(b*A^2*e*t^2))
  have htri2 := abs_add_le (2*A*e^2) (A*e^3)
  nlinarith

/-- The literal approximate solution has the source's uniform O(n^-4) polynomial residual. -/
theorem centerApproximation_polynomial_residual_bound {A n theta : ℝ} (hA : 0 < A)
    (hn : 1 ≤ n) (ht : |theta| ≤ 1/2)
    (hsmall : centerCorrectionBudget A*(1/n)^2 ≤ 1/2) :
    |A-centeredLengthPolynomial n theta (1/centerApproximation A n theta)| ≤
      8*(3*A*(centerCorrectionBudget A)^2+A^2*centerCorrectionBudget A)*(1/n)^4 := by
  have hnp : 0 < n := by linarith
  have ht0 : 0 ≤ 1/n := le_of_lt (one_div_pos.mpr hnp)
  have ht1 : 1/n ≤ 1 := (div_le_iff₀ hnp).mpr (by linarith)
  have hK : 0 ≤ centerCorrectionBudget A := by unfold centerCorrectionBudget; positivity
  have hcorr := centerRelativeCorrection_bound hA ht ht0 ht1
  have hcorrsmall : |centerRelativeCorrection A (1/n) theta| ≤ 1/2 := hcorr.trans hsmall
  have habs := abs_le.mp hcorrsmall
  have hden : 1/2 ≤ 1+centerRelativeCorrection A (1/n) theta := by linarith
  have hdenp : 0 < 1+centerRelativeCorrection A (1/n) theta := by linarith
  have he := centerApproximation_polynomial_residual_identity (theta := theta)
    (ne_of_gt hA) (ne_of_gt hnp) (ne_of_gt hdenp)
  have hcoef := (center_phase_coefficients_bound hA ht).2.2
  have hnum := centered_residual_numerator_bound hA hcoef hK ht0 hcorr hcorrsmall
  have hcube : 1/8 ≤ (1+centerRelativeCorrection A (1/n) theta)^3 := by
    have hm := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) hden 3
    norm_num at hm
    simpa only [one_div] using hm
  have heabs := congrArg abs he
  rw [abs_mul, abs_of_pos (pow_pos hdenp 3)] at heabs
  have hscale := mul_le_mul_of_nonneg_left hcube
    (abs_nonneg (A-centeredLengthPolynomial n theta (1/centerApproximation A n theta)))
  nlinarith

#print axioms centerApproximation_polynomial_residual_bound

run_cmd do
  for name in [``center_phase_coefficients_bound, ``centerRelativeCorrection_bound,
      ``centered_residual_numerator_bound, ``centerApproximation_polynomial_residual_bound] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "PHASE_FIXED_APPROXIMATION_RESIDUAL_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

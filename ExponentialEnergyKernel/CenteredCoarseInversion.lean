import ExponentialEnergyKernel.ActualLengthExpansion

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

theorem centered_length_polynomial_correction {n theta z D : ℝ} (hn : 0 ≤ n)
    (hz : 0 < z) (hzh : z ≤ 1/2) (ht : |theta| ≤ 1/2) (hbudget : n*z ≤ D) :
    |centeredLengthPolynomial n theta z-n*z| ≤ (D+2)*z^2 := by
  have hD : 0 ≤ D := le_trans (mul_nonneg hn (le_of_lt hz)) hbudget
  have hp2 := sq_nonneg z
  have hp3 : 0 ≤ z^3 := pow_nonneg (le_of_lt hz) 3
  have htheta2 : theta^2 ≤ 1/4 := by
    have hm := mul_self_le_mul_self (abs_nonneg theta) ht
    have hm' : theta^2 ≤ (1/2 : ℝ)^2 := by
      simpa only [← pow_two, sq_abs] using hm
    nlinarith
  have hcoef2 : |1/12-theta^2| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg theta]
  have hcoef3 : |theta*(4*theta^2-1)/6| ≤ 1 := by
    have hb : |4*theta^2-1| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg theta]
    rw [abs_div, abs_mul]
    norm_num
    have hm := mul_le_mul ht hb (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/2)
    linarith
  have hzpow : z^3 ≤ z^2 := by
    have hm := mul_le_mul_of_nonneg_left (show z ≤ 1 by linarith) hp2
    nlinarith
  have hnterm : |n*z^3/12| ≤ D*z^2 := by
    rw [abs_of_nonneg (show 0 ≤ n*z^3/12 by positivity)]
    have hm := mul_le_mul_of_nonneg_right hbudget hp2
    have hp : 0 ≤ n*z^3 := mul_nonneg hn hp3
    nlinarith
  have h2 : |(1/12-theta^2)*z^2| ≤ z^2 := by
    rw [abs_mul, abs_of_nonneg hp2]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef2 hp2
  have h3 : |(theta*(4*theta^2-1)/6)*z^3| ≤ z^2 := by
    rw [abs_mul, abs_of_nonneg hp3]
    have hm := mul_le_mul_of_nonneg_right hcoef3 hp3
    have hm' : |theta*(4*theta^2-1)/6| * z^3 ≤ z^3 := by
      simpa only [one_mul] using hm
    exact hm'.trans hzpow
  have he : centeredLengthPolynomial n theta z-n*z =
      (n*z^3/12+(1/12-theta^2)*z^2)+(theta*(4*theta^2-1)/6)*z^3 := by
    unfold centeredLengthPolynomial
    ring
  rw [he]
  have htri := abs_add_le (n*z^3/12+(1/12-theta^2)*z^2) ((theta*(4*theta^2-1)/6)*z^3)
  have htri2 := abs_add_le (n*z^3/12) ((1/12-theta^2)*z^2)
  nlinarith

theorem centered_leading_length_error {n theta z D A : ℝ} (hn : 0 ≤ n)
    (hz : 0 < z) (hzh : z ≤ 1/2) (ht : |theta| ≤ 1/2) (hbudget : n*z ≤ D)
    (hres : |A-centeredLengthPolynomial n theta z| ≤ (D+8)*z^4) :
    |A-n*z| ≤ (2*D+10)*z^2 := by
  have hcorr := centered_length_polynomial_correction hn hz hzh ht hbudget
  have hD : 0 ≤ D := le_trans (mul_nonneg hn (le_of_lt hz)) hbudget
  have hzsq : z^2 ≤ 1 := by nlinarith
  have hp4 : z^4 ≤ z^2 := by nlinarith [mul_le_mul_of_nonneg_right hzsq (sq_nonneg z)]
  have hm := mul_le_mul_of_nonneg_left hp4 (show 0 ≤ D+8 by linarith)
  have he : A-n*z = (A-centeredLengthPolynomial n theta z)+
      (centeredLengthPolynomial n theta z-n*z) := by ring
  rw [he]
  have htri := abs_add_le (A-centeredLengthPolynomial n theta z)
    (centeredLengthPolynomial n theta z-n*z)
  nlinarith

/-- The source's first inversion estimate, quantitatively and without varying theta. -/
theorem center_close_from_length_error {A n C D B : ℝ} (hA : 0 < A) (hn : 0 < n)
    (hC : 0 < C) (hD : 0 < D) (hB : 0 ≤ B) (hbudget : n/C ≤ D)
    (hres : |A-n/C| ≤ B/C^2) :
    |C-n/A| ≤ B*D/(A*n) := by
  have hCn := ne_of_gt hC
  have hAn := ne_of_gt hA
  have he : C-n/A = (C/A)*(A-n/C) := by field_simp [hCn, hAn] <;> ring
  rw [he, abs_mul, abs_of_pos (div_pos hC hA)]
  have hm := mul_le_mul_of_nonneg_left hres (le_of_lt (div_pos hC hA))
  have hid : (C/A)*(B/C^2) = B/(A*C) := by field_simp [hCn, hAn] <;> ring
  rw [hid] at hm
  have hb : B/(A*C) ≤ B*D/(A*n) := by
    apply (div_le_div_iff₀ (mul_pos hA hC) (mul_pos hA hn)).mpr
    have hbud : n ≤ D*C := (div_le_iff₀ hC).mp hbudget
    have hscale := mul_le_mul_of_nonneg_left hbud (show 0 ≤ B*A by positivity)
    nlinarith
  exact hm.trans hb

/-- Actual C=n/A+O_T(1/n), from the manuscript expansion and actual n/C budget. -/
theorem minimizer_center_first_inversion {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {x : Fin (N+1) → ℝ} (hx : feasible T x)
    (hmin : ∀ y : Fin (N+1) → ℝ, feasible T y → positionalEnergy x ≤ positionalEnergy y)
    {i : Fin (N+1)} (hi : firstInterior T x i) (hubig : 3/2 ≤ leftForce x i) :
    |centerParameter (leftForce x i)-((N+1 : ℕ) : ℝ)/(T+2)| ≤
      (4*(T+5)+10)*(2*(T+5))/((T+2)*((N+1 : ℕ) : ℝ)) := by
  have hz := minimizer_inverseCenter_small hN hx hmin hi hubig
  have hp := minimizer_integer_phase_bounds hN hx hmin hi
  have ht : |integerPhase (endpointMultiplicity x) (leftForce x i)| ≤ 1/2 :=
    abs_le.mpr ⟨by linarith [hp.1], hp.2⟩
  have hn : (0 : ℝ) < ((N+1 : ℕ) : ℝ) := by positivity
  have hb := minimizer_n_over_center_bound hN hT hx hmin hi (by linarith)
  have hb' : ((N+1 : ℕ) : ℝ)*inverseCenter (leftForce x i) ≤ 2*(T+5) := by
    simpa only [inverseCenter, mul_one_div] using hb
  have hres := minimizer_length_expansion_bound hN hT hx hmin hi hubig
  have hleading := centered_leading_length_error (le_of_lt hn) hz.1 hz.2 ht hb' hres
  have hleading' : |T+2-((N+1 : ℕ) : ℝ)/centerParameter (leftForce x i)| ≤
      (4*(T+5)+10)/centerParameter (leftForce x i)^2 := by
    simpa only [inverseCenter, mul_one_div, one_div_pow, ← mul_div_assoc, mul_one,
      show 2*(2*(T+5))+10 = 4*(T+5)+10 by ring] using hleading
  exact center_close_from_length_error (by linarith) hn (by unfold centerParameter; linarith)
    (by linarith) (by linarith) hb hleading'

#print axioms minimizer_center_first_inversion

run_cmd do
  for name in [``centered_length_polynomial_correction, ``centered_leading_length_error,
      ``center_close_from_length_error, ``minimizer_center_first_inversion] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CENTER_FIRST_INVERSION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

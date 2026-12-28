import ExponentialEnergyKernel.CenteredLengthDerivative

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

theorem centered_h_linear_error {z : ℝ} (hz : 0 ≤ z) (hzh : z ≤ 1/2) :
    |centeredH z-z| ≤ 2*z^3 := by
  have hr := uniform_centered_h_remainder hz hzh
  have hp3 : 0 ≤ z^3 := pow_nonneg hz 3
  have hzsq : z^2 ≤ 1 := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hzsq hp3
  have hp5 : z^5 ≤ z^3 := by nlinarith [hm]
  have he : centeredH z-z = (centeredH z-(z+z^3/12))+z^3/12 := by ring
  rw [he]
  have htri := abs_add_le (centeredH z-(z+z^3/12)) (z^3/12)
  have hpdiv : |z^3/12| = z^3/12 := abs_of_nonneg (by positivity)
  rw [hpdiv] at htri
  change |centeredH z-(z+z^3/12)| ≤ z^5 at hr
  linarith

/-- The explicit source derivative error, with its n*z budget and uniformly bounded theta. -/
theorem centered_derivative_error_bound {n theta z D : ℝ} (hn : 0 ≤ n)
    (hz : 0 < z) (hzh : z ≤ 1/2) (ht : |theta| ≤ 1/2) (hbudget : n*z ≤ D) :
    |-n*z^4/(4*(1-z^2/4))-2*(centeredH z-z)+
      2*theta*z^2*(theta*z+z^2/4)/((1-z^2/4)*(1+theta*z))| ≤ (D+8)*z^3 := by
  have hp2 := sq_nonneg z
  have hp3 : 0 ≤ z^3 := pow_nonneg (le_of_lt hz) 3
  have hp4 : 0 ≤ z^4 := pow_nonneg (le_of_lt hz) 4
  have hzsq : z^2 ≤ 1 := by nlinarith
  have hden : 1/2 ≤ 1-z^2/4 := by nlinarith
  have hdenp : 0 < 1-z^2/4 := by linarith
  have htzabs : |theta*z| ≤ 1/4 := by
    rw [abs_mul, abs_of_pos hz]
    have hmul := mul_le_mul ht hzh (le_of_lt hz) (by norm_num : (0 : ℝ) ≤ 1/2)
    nlinarith
  have hphase : 1/2 ≤ 1+theta*z := by have ha := neg_abs_le (theta*z); linarith
  have hphasep : 0 < 1+theta*z := by linarith
  have hprod : 1/4 ≤ (1-z^2/4)*(1+theta*z) := by
    have hm := mul_le_mul hden hphase (by norm_num : (0 : ℝ) ≤ 1/2) (le_of_lt hdenp)
    nlinarith
  have hprodp : 0 < (1-z^2/4)*(1+theta*z) := mul_pos hdenp hphasep
  have hnz : n*z^4 ≤ D*z^3 := by
    have hm := mul_le_mul_of_nonneg_right hbudget hp3
    convert hm using 1 <;> ring
  have hfirst : |-n*z^4/(4*(1-z^2/4))| ≤ D*z^3 := by
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg hn, abs_of_nonneg hp4,
      abs_of_pos (show 0 < 4*(1-z^2/4) by positivity)]
    have hb : n*z^4/(4*(1-z^2/4)) ≤ n*z^4 := by
      apply (div_le_iff₀ (show 0 < 4*(1-z^2/4) by positivity)).mpr
      have hm := mul_le_mul_of_nonneg_left (show 1 ≤ 4*(1-z^2/4) by linarith)
        (mul_nonneg hn hp4)
      nlinarith
    exact hb.trans hnz
  have hH := centered_h_linear_error (le_of_lt hz) hzh
  have hsecond : |-2*(centeredH z-z)| ≤ 4*z^3 := by rw [abs_mul]; norm_num; nlinarith
  have hsum : |theta*z+z^2/4| ≤ |theta| * z+z^2/4 := by
    have ha := abs_add_le (theta*z) (z^2/4)
    simpa only [abs_mul, abs_of_pos hz, abs_of_nonneg (show 0 ≤ z^2/4 by positivity)] using ha
  have hsum' : |theta*z+z^2/4| ≤ z := by
    have hm := mul_le_mul_of_nonneg_right ht (le_of_lt hz)
    have hzsmall : z^2 ≤ z := by nlinarith
    linarith
  have htheta : |2*theta| ≤ 1 := by rw [abs_mul]; norm_num; linarith
  have hnum : |2*theta*z^2*(theta*z+z^2/4)| ≤ z^3 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hp2]
    have h1 := mul_le_mul_of_nonneg_right htheta hp2
    have h2 := mul_le_mul h1 hsum' (abs_nonneg _) (by simpa only [one_mul] using hp2)
    nlinarith
  have hthird : |2*theta*z^2*(theta*z+z^2/4)/((1-z^2/4)*(1+theta*z))| ≤ 4*z^3 := by
    rw [abs_div, abs_of_pos hprodp]
    apply (div_le_iff₀ hprodp).mpr
    have hm := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 4*z^3 by positivity)
    nlinarith
  have htri := abs_add_le (-n*z^4/(4*(1-z^2/4))-2*(centeredH z-z))
    (2*theta*z^2*(theta*z+z^2/4)/((1-z^2/4)*(1+theta*z)))
  have htri2 : |-n*z^4/(4*(1-z^2/4))-2*(centeredH z-z)| ≤
      |-n*z^4/(4*(1-z^2/4))|+|-2*(centeredH z-z)| := by
    have he : -n*z^4/(4*(1-z^2/4))-2*(centeredH z-z) =
        -n*z^4/(4*(1-z^2/4))+(-2*(centeredH z-z)) := by ring
    rw [he]
    exact abs_add_le _ _
  nlinarith

/-- This is the manuscript's -n/C^2 plus a uniform cubic inverse-center error. -/
theorem phaseFixedLengthDerivative_remainder {n theta C D : ℝ} (hn : 0 ≤ n)
    (hC : 2 ≤ C) (ht : |theta| ≤ 1/2) (hbudget : n/C ≤ D) :
    |phaseFixedLengthDerivative n theta C+n/C^2| ≤ (D+8)*(1/C)^3 := by
  have hCp : 0 < C := by linarith
  have hz : 0 < 1/C := one_div_pos.mpr hCp
  have hzh : 1/C ≤ 1/2 := (div_le_iff₀ hCp).mpr (by linarith)
  have hb : n*(1/C) ≤ D := by simpa only [mul_one_div] using hbudget
  have he := phaseFixedLengthDerivative_error_identity (n := n) (theta := theta) (C := C) (by linarith) ht
  have hnid : n/C^2 = n*(1/C)^2 := by field_simp [ne_of_gt hCp]
  rw [hnid, he]
  exact centered_derivative_error_bound hn hz hzh ht hb

#print axioms phaseFixedLengthDerivative_remainder

run_cmd do
  for name in [``centered_h_linear_error, ``centered_derivative_error_bound,
      ``phaseFixedLengthDerivative_remainder] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "PHASE_FIXED_DERIVATIVE_REMAINDER_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

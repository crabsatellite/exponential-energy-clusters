import ExponentialEnergyKernel.CenteredElementaryRemainders
import ExponentialEnergyKernel.CenteredSpan

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

def centeredH (z : ℝ) : ℝ := Real.log ((1+z/2)/(1-z/2))
def centeredLength (n theta z : ℝ) : ℝ :=
  n*centeredH z-2/z*centeredH z+2*Real.log (1+theta*z)-Real.log (1-z^2/4)-2*theta*centeredH z
def centeredLengthPolynomial (n theta z : ℝ) : ℝ :=
  n*z+n*z^3/12+(1/12-theta^2)*z^2+theta*(4*theta^2-1)/6*z^3

/-- Exact coefficient identity behind the source's displayed centered expansion. -/
theorem centered_length_error_identity (n theta z : ℝ) (hz : z ≠ 0) :
    centeredLength n theta z+2-centeredLengthPolynomial n theta z =
      (n-2/z-2*theta)*(centeredH z-(z+z^3/12))+
      2*(Real.log (1+theta*z)-(theta*z-(theta*z)^2/2+(theta*z)^3/3))+
      (-Real.log (1-z^2/4)-z^2/4) := by
  unfold centeredLength centeredLengthPolynomial
  field_simp [hz] <;> ring

/-- The source n*z bound converts its actual weighted fifth-order remainder to fourth order. -/
theorem centered_h_weight_bound {n theta z D : ℝ} (hn : 0 ≤ n) (hz : 0 < z)
    (hzh : z ≤ 1/2) (ht : |theta| ≤ 1/2) (hbudget : n*z ≤ D) :
    |n-2/z-2*theta| * z^5 ≤ (D+3)*z^4 := by
  have htwoz : 0 < 2/z := div_pos (by norm_num) hz
  have hc : |n-2/z-2*theta| ≤ n+2/z+2*|theta| := by
    calc
      |n-2/z-2*theta| ≤ |n-2/z|+|2*theta| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (n-2/z) (-(2*theta))
      _ ≤ (|n|+|2/z|)+|2*theta| := by
        have hs : |n-2/z| ≤ |n|+|2/z| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le n (-(2/z))
        exact add_le_add hs le_rfl
      _ = n+2/z+2*|theta| := by rw [abs_of_nonneg hn, abs_of_pos htwoz, abs_mul]; norm_num
  have hp4 : 0 ≤ z^4 := pow_nonneg (le_of_lt hz) 4
  have hp5 : 0 ≤ z^5 := pow_nonneg (le_of_lt hz) 5
  have hpow : z^5 ≤ z^4 := by
    have hz1 : z ≤ 1 := by linarith
    have hm := mul_le_mul_of_nonneg_left hz1 hp4
    simpa only [← pow_succ, mul_one] using hm
  have hnterm : n*z^5 ≤ D*z^4 := by
    have hm := mul_le_mul_of_nonneg_right hbudget hp4
    convert hm using 1 <;> ring
  have hzterm : (2/z)*z^5 = 2*z^4 := by field_simp [ne_of_gt hz] <;> ring
  have htterm : (2*|theta|)*z^5 ≤ z^4 := by
    have ht1 : 2*|theta| ≤ 1 := by linarith
    have hm := mul_le_mul_of_nonneg_right ht1 hp5
    have hm' : (2*|theta|)*z^5 ≤ z^5 := by simpa only [one_mul] using hm
    exact hm'.trans hpow
  have hm := mul_le_mul_of_nonneg_right hc hp5
  nlinarith

/-- Source eq:lengthexpansion remainder, uniform in the literal bounded phase. -/
theorem uniform_centered_length_remainder {n theta z D : ℝ} (hn : 0 ≤ n) (hz : 0 < z)
    (hzh : z ≤ 1/2) (ht : |theta| ≤ 1/2) (hbudget : n*z ≤ D) :
    |centeredLength n theta z+2-centeredLengthPolynomial n theta z| ≤ (D+8)*z^4 := by
  have hH := uniform_centered_h_remainder (le_of_lt hz) hzh
  have hP := uniform_phase_log_cubic ht (le_of_lt hz) hzh
  have hQ := uniform_centered_square_log_remainder (le_of_lt hz) hzh
  have hweight := centered_h_weight_bound hn hz hzh ht hbudget
  rw [centered_length_error_identity _ _ _ (ne_of_gt hz)]
  have hfirst : |(n-2/z-2*theta)*(centeredH z-(z+z^3/12))| ≤ (D+3)*z^4 := by
    rw [abs_mul]
    have hm := mul_le_mul_of_nonneg_left hH (abs_nonneg (n-2/z-2*theta))
    exact hm.trans hweight
  have hsecond : |2*(Real.log (1+theta*z)-(theta*z-(theta*z)^2/2+(theta*z)^3/3))| ≤ 4*z^4 := by
    rw [abs_mul]
    norm_num
    nlinarith
  have htri := abs_add_le
    ((n-2/z-2*theta)*(centeredH z-(z+z^3/12))+
      2*(Real.log (1+theta*z)-(theta*z-(theta*z)^2/2+(theta*z)^3/3)))
    (-Real.log (1-z^2/4)-z^2/4)
  have htri2 := abs_add_le ((n-2/z-2*theta)*(centeredH z-(z+z^3/12)))
    (2*(Real.log (1+theta*z)-(theta*z-(theta*z)^2/2+(theta*z)^3/3)))
  nlinarith

#print axioms uniform_centered_length_remainder

run_cmd do
  for name in [``centered_length_error_identity, ``centered_h_weight_bound,
      ``uniform_centered_length_remainder] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "UNIFORM_CENTERED_LENGTH_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

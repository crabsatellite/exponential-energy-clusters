import ExponentialEnergyKernel.UniformLogRemainder
import Mathlib.Tactic.FieldSimp

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

theorem uniform_log_one_add_linear {x : ℝ} (hx : |x| ≤ 1/2) :
    |Real.log (1+x)-x| ≤ 2*|x|^2 := by
  have hlt : |-x| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hlt 1
  norm_num [Finset.sum_range_succ] at h
  have he : -x+Real.log (1+x) = Real.log (1+x)-x := by ring
  rw [he] at h
  have hden : 0 < 1-|x| := by linarith
  have hpow : 0 ≤ |x|^2 := sq_nonneg _
  have hb : |x|^2/(1-|x|) ≤ 2*|x|^2 := by
    apply (div_le_iff₀ hden).mpr
    have hc : 1 ≤ 2*(1-|x|) := by linarith
    have hm := mul_le_mul_of_nonneg_left hc hpow
    nlinarith
  rw [sq_abs] at hb ⊢
  exact h.trans hb

theorem uniform_log_ratio_cubic {t : ℝ} (ht : 0 ≤ t) (hth : t ≤ 1/2) :
    |Real.log ((1+t)/(1-t))-(2*t+2*t^3/3)| ≤ 4*t^5 := by
  have ha : |t| < 1 := by rw [abs_of_nonneg ht]; linarith
  have h := Real.sum_range_sub_log_div_le ha 2
  norm_num [Finset.sum_range_succ, abs_of_nonneg ht] at h
  have he : Real.log ((1+t)/(1-t))-(2*t+2*t^3/3) =
      2*(1/2*Real.log ((1+t)/(1-t))-(t+t^3/3)) := by ring
  rw [he, abs_mul]
  norm_num
  have hdhalf : 1/2 ≤ 1-t^2 := by
    have hp := mul_nonneg ht (show 0 ≤ 1/2-t by linarith)
    nlinarith
  have hd : 0 < 1-t^2 := by linarith
  have hp5 : 0 ≤ t^5 := pow_nonneg ht 5
  have hb : t^5/(1-t^2) ≤ 2*t^5 := by
    apply (div_le_iff₀ hd).mpr
    have hm := mul_le_mul_of_nonneg_left hdhalf (show 0 ≤ 2*t^5 by positivity)
    nlinarith
  nlinarith

/-- The source h=z+z^3/12 has a uniform fifth-order remainder on 0<=z<=1/2. -/
theorem uniform_centered_h_remainder {z : ℝ} (hz : 0 ≤ z) (hzh : z ≤ 1/2) :
    |Real.log ((1+z/2)/(1-z/2))-(z+z^3/12)| ≤ z^5 := by
  have ht : 0 ≤ z/2 := by linarith
  have hth : z/2 ≤ 1/2 := by linarith
  have h := uniform_log_ratio_cubic ht hth
  have he : 2*(z/2)+2*(z/2)^3/3 = z+z^3/12 := by ring
  rw [he] at h
  have hp5 : 0 ≤ z^5 := pow_nonneg hz 5
  have hb : 4*(z/2)^5 ≤ z^5 := by nlinarith
  exact h.trans hb

/-- The source -log(1-z^2/4) has a uniform fourth-order remainder. -/
theorem uniform_centered_square_log_remainder {z : ℝ} (hz : 0 ≤ z) (hzh : z ≤ 1/2) :
    |-Real.log (1-z^2/4)-z^2/4| ≤ z^4 := by
  have hx : |-z^2/4| ≤ 1/2 := by
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg z)]
    norm_num
    nlinarith
  have h := uniform_log_one_add_linear hx
  have he : -Real.log (1-z^2/4)-z^2/4 = -(Real.log (1+(-z^2/4))-(-z^2/4)) := by
    congr 1 <;> ring
  rw [he, abs_neg]
  have hp4 : 0 ≤ z^4 := pow_nonneg hz 4
  have hb : 2*|-z^2/4|^2 ≤ z^4 := by
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg z)]
    norm_num
    nlinarith
  exact h.trans hb

#print axioms uniform_centered_h_remainder
#print axioms uniform_centered_square_log_remainder

run_cmd do
  for name in [``uniform_centered_h_remainder, ``uniform_centered_square_log_remainder] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "CENTERED_ELEMENTARY_REMAINDERS_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

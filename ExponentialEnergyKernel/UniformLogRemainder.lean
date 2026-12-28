import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- Uniform source logarithmic-series remainder on the literal |x|<=1/2 range. -/
theorem uniform_log_one_add_cubic {x : ℝ} (hx : |x| ≤ 1/2) :
    |Real.log (1+x)-(x-x^2/2+x^3/3)| ≤ 2*|x|^4 := by
  have hlt : |-x| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hlt 3
  have he : (∑ i ∈ Finset.range 3, (-x)^(i+1)/((i : ℝ)+1)) + Real.log (1-(-x)) =
      Real.log (1+x)-(x-x^2/2+x^3/3) := by
    norm_num [Finset.sum_range_succ] <;> ring
  rw [he] at h
  simp only [abs_neg] at h
  have hden : 0 < 1-|x| := by linarith
  have hpower : 0 ≤ |x|^4 := pow_nonneg (abs_nonneg x) 4
  have hcoef : 1 ≤ 2*(1-|x|) := by linarith
  have hbound : |x|^4/(1-|x|) ≤ 2*|x|^4 := by
    apply (div_le_iff₀ hden).mpr
    have hm := mul_le_mul_of_nonneg_left hcoef hpower
    nlinarith
  exact h.trans hbound

/-- The source's bounded phase gives a z^4 remainder uniformly in theta. -/
theorem uniform_phase_log_cubic {theta z : ℝ} (ht : |theta| ≤ 1/2)
    (hz : 0 ≤ z) (hzhalf : z ≤ 1/2) :
    |Real.log (1+theta*z)-(theta*z-(theta*z)^2/2+(theta*z)^3/3)| ≤ 2*z^4 := by
  have htone : |theta| ≤ 1 := by linarith
  have habs : |theta*z| ≤ z := by
    rw [abs_mul, abs_of_nonneg hz]
    have hm := mul_le_mul_of_nonneg_right htone hz
    simpa only [one_mul] using hm
  have hx : |theta*z| ≤ 1/2 := habs.trans hzhalf
  have h := uniform_log_one_add_cubic hx
  have hpow : |theta*z|^4 ≤ z^4 := pow_le_pow_left₀ (abs_nonneg _) habs 4
  exact h.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))

#print axioms uniform_phase_log_cubic

run_cmd do
  for name in [``uniform_log_one_add_cubic, ``uniform_phase_log_cubic] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "UNIFORM_LOG_CUBIC_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

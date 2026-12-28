import ExponentialEnergyKernel.PowerWeightLogDerivative
import Mathlib.Analysis.Calculus.MeanValue

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set

theorem critical_left_interval_inverse_power_bound {q a d : ℝ} (hq : (1/2 : ℝ) ≤ q) (hq1 : q ≤ 1)
    (ha : 0 < a) (hd : a/2 ≤ d) (hA : a^(q-1) ≤ 2) : d^(q-1) ≤ 4 := by
  have hhalf : 0 < a/2 := by positivity
  have he : (a/2)^(q-1) = a^(q-1)*(2 : ℝ)^(1-q) := by
    rw [Real.div_rpow (le_of_lt ha) (by norm_num : (0 : ℝ) ≤ 2),div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (q-1)]
    congr 2
    ring
  have htwo : (2 : ℝ)^(1-q) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 1-q ≤ 1)
  calc
    d^(q-1) ≤ (a/2)^(q-1) := Real.rpow_le_rpow_of_nonpos hhalf hd (by linarith)
    _ = a^(q-1)*(2 : ℝ)^(1-q) := he
    _ ≤ 2*2 := mul_le_mul hA htwo (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)) (by norm_num)
    _ = 4 := by norm_num

/-- Literal source logarithmic-derivative control on [a/2,a]. -/
theorem critical_left_weight_log_derivative_bound {q a d : ℝ} (hq : (1/2 : ℝ) ≤ q) (hq1 : q ≤ 1)
    (ha : 0 < a) (hd : a/2 ≤ d) (hA : a^(q-1) ≤ 2) :
    |(q-1)/d-q*d^(q-1)| ≤ 2*(1-q)/a+4 := by
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity : 0 < a/2) hd
  have heps : 0 ≤ 1-q := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hD0 : 0 ≤ d^(q-1) := le_of_lt (Real.rpow_pos_of_pos hd0 _)
  have hsum0 : 0 ≤ (1-q)/d+q*d^(q-1) := add_nonneg (div_nonneg heps (le_of_lt hd0)) (mul_nonneg hq0 hD0)
  have hid : (q-1)/d-q*d^(q-1) = -((1-q)/d+q*d^(q-1)) := by ring
  rw [hid,abs_neg,abs_of_nonneg hsum0]
  have hrec : 1/d ≤ 2/a := by
    have h := one_div_le_one_div_of_le (by positivity : 0 < a/2) hd
    convert h using 1
    field_simp [ne_of_gt ha]
    <;> ring
  have he : (1-q)/d ≤ 2*(1-q)/a := by
    convert mul_le_mul_of_nonneg_left hrec heps using 1 <;> ring
  have hD := critical_left_interval_inverse_power_bound hq hq1 ha hd hA
  have hQ : q*d^(q-1) ≤ 4 := by
    simpa only [one_mul] using mul_le_mul hq1 hD hD0 (by norm_num : (0 : ℝ) ≤ 1)
  exact add_le_add he hQ

/-- True source summand derivative is controlled without smoothness at zero. -/
theorem critical_left_weight_derivative_bound {q a d : ℝ} (hq : (1/2 : ℝ) ≤ q) (hq1 : q ≤ 1)
    (ha : 0 < a) (hd : a/2 ≤ d) (hA : a^(q-1) ≤ 2) :
    |deriv (powerPairWeight q) d| ≤ 8*(1-q)/a+16 := by
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity : 0 < a/2) hd
  have hD := critical_left_interval_inverse_power_bound hq hq1 ha hd hA
  have hW : powerPairWeight q d ≤ 4 := by
    have hExp : Real.exp (-(d^q)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt (Real.rpow_pos_of_pos hd0 q)))
    unfold powerPairWeight
    simpa only [mul_one] using mul_le_mul hD hExp (Real.exp_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
  have hlog := critical_left_weight_log_derivative_bound hq hq1 ha hd hA
  rw [(hasDerivAt_powerPairWeight (q := q) hd0).deriv,abs_mul,abs_of_pos (powerPairWeight_positive hd0)]
  calc
    _ ≤ 4*(2*(1-q)/a+4) := mul_le_mul hW hlog (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
    _ = 8*(1-q)/a+16 := by ring

theorem critical_left_weight_derivative_le_reciprocal {q a d : ℝ} (hq : (1/2 : ℝ) ≤ q) (hq1 : q ≤ 1)
    (ha : 0 < a) (ha1 : a ≤ 1) (hd : a/2 ≤ d) (hA : a^(q-1) ≤ 2) :
    |deriv (powerPairWeight q) d| ≤ 24/a := by
  apply (critical_left_weight_derivative_bound hq hq1 ha hd hA).trans
  apply (le_div_iff₀ ha).mpr
  calc
    (8*(1-q)/a+16)*a = 8*(1-q)+16*a := by field_simp [ne_of_gt ha] <;> ring
    _ ≤ 24 := by linarith

/-- Original source mean-value estimate for a single force on [a-rho,a], contained in [a/2,a]. -/
theorem critical_left_weight_mean_value_bound {q a d : ℝ} (hq : (1/2 : ℝ) ≤ q) (hq1 : q ≤ 1)
    (ha : 0 < a) (ha1 : a ≤ 1) (hd : a/2 ≤ d) (hda : d ≤ a) (hA : a^(q-1) ≤ 2) :
    |powerPairWeight q d-powerPairWeight q a| ≤ (24/a)*(a-d) := by
  have hf : ∀ x ∈ Set.Icc d a, HasDerivWithinAt (powerPairWeight q) (deriv (powerPairWeight q) x) (Set.Icc d a) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity : 0 < a/2) (hd.trans hx.1)
    exact (hasDerivAt_powerPairWeight (q := q) hx0).differentiableAt.hasDerivAt.hasDerivWithinAt
  have hb : ∀ x ∈ Set.Ico d a, ‖deriv (powerPairWeight q) x‖ ≤ 24/a := by
    intro x hx
    rw [Real.norm_eq_abs]
    exact critical_left_weight_derivative_le_reciprocal hq hq1 ha ha1 (hd.trans hx.1) hA
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hf hb a (show a ∈ Set.Icc d a from ⟨hda,le_rfl⟩)
  rw [Real.norm_eq_abs,abs_sub_comm] at h
  exact h

#print axioms critical_left_weight_mean_value_bound

run_cmd do
  for name in [``critical_left_interval_inverse_power_bound, ``critical_left_weight_log_derivative_bound,
      ``critical_left_weight_derivative_bound, ``critical_left_weight_derivative_le_reciprocal,
      ``critical_left_weight_mean_value_bound] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ORIGINAL_CRITICAL_LEFT_DERIVATIVE_BOUND_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

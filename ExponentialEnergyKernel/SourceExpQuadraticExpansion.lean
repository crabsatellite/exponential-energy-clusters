import ExponentialEnergyKernel.CriticalSourceSummandIdentity
import Mathlib.Analysis.SpecialFunctions.Exp

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

/-- Literal real exponential has a quadratic Taylor remainder at zero. -/
theorem source_exp_quadratic_remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ in nhds 0, |Real.exp z-1-z| ≤ C*z^2 := by
  obtain ⟨C,hC,hbig⟩ := (Real.exp_sub_sum_range_isBigO_pow 2).exists_pos
  refine ⟨C,hC,?_⟩
  have hbig' : ∀ᶠ x : ℝ in nhds 0, |Real.exp x-(1+x)| ≤ C*x^2 := by
    simpa only [Asymptotics.IsBigOWith,Real.norm_eq_abs,Finset.sum_range_succ,Finset.sum_range_zero,
    Finset.sum_singleton,Nat.factorial_zero,Nat.factorial_one,pow_zero,pow_one,
    Nat.cast_zero,Nat.cast_one,zero_add,one_div,div_one,abs_sq] using hbig
  filter_upwards [hbig'] with x hx
  convert hx using 1 <;> ring

/-- The original product a*exp(t) has the same quadratic source error after separating the exact a and t terms. -/
theorem source_a_exp_t_quadratic_remainder {a : ℝ} (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in nhds 0, |a*Real.exp t-a-a*t| ≤ C*a*t^2 := by
  obtain ⟨C,hC,hbound⟩ := source_exp_quadratic_remainder
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with t hnear
  calc
    _ = a*|Real.exp t-1-t| := by
      rw [show a*Real.exp t-a-a*t = a*(Real.exp t-1-t) by ring,abs_mul,abs_of_nonneg ha]
    _ ≤ C*a*t^2 := by
      have hh := mul_le_mul_of_nonneg_left hnear ha
      simpa [mul_assoc, mul_left_comm, mul_comm] using hh

#print axioms source_a_exp_t_quadratic_remainder

run_cmd do
  for name in [``source_exp_quadratic_remainder, ``source_a_exp_t_quadratic_remainder] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "SOURCE_EXP_QUADRATIC_EXPANSION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

import ExponentialEnergyKernel.CriticalBalanceAbsorption

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- Coarse source absorption: sufficiently small a and epsilon<=t imply a<=M*t. -/
theorem critical_coarse_ratio_bound {a t eps D r K : ℝ}
    (hD : 0 < D) (hr : 0 ≤ r) (hK : 0 < K)
    (hbal : |D*a-r*t| ≤ K*(eps+a^2+t^2))
    (ha : 0 ≤ a) (ht : 0 ≤ t) (heps : 0 ≤ eps)
    (heps_t : eps ≤ t) (ht1 : t ≤ 1) (ha_small : a ≤ D/(2*K)) :
    a ≤ (2*(r+2*K)/D)*t := by
  have hupper : D*a ≤ r*t+K*(eps+a^2+t^2) := by
    have h := le_abs_self (D*a-r*t)
    have hh : D*a-r*t ≤ K*(eps+a^2+t^2) := h.trans hbal
    linarith
  have hsq : a^2 ≤ (D/(2*K))*a := by
    have hnon : 0 ≤ D/(2*K) := by positivity
    nlinarith only [ha_small,ha]
  have ht2 : t^2 ≤ t := by nlinarith only [ht,ht1]
  have hterm : K*(eps+a^2+t^2) ≤ K*t+K*((D/(2*K))*a)+K*t := by
    have hsum := add_le_add (add_le_add heps_t hsq) ht2
    have hh := mul_le_mul_of_nonneg_left hsum (le_of_lt hK)
    simpa [mul_add,add_assoc,add_comm,add_left_comm] using hh
  have hmain : D*a ≤ (r+2*K)*t+(D/2)*a := by
    calc
      _ ≤ r*t+K*(eps+a^2+t^2) := hupper
      _ ≤ r*t+(K*t+K*((D/(2*K))*a)+K*t) := add_le_add le_rfl hterm
      _ = (r+2*K)*t+(D/2)*a := by field_simp [ne_of_gt hD,ne_of_gt hK]; ring
  have hsolve : (D/2)*a ≤ (r+2*K)*t := by nlinarith only [hmain]
  calc
    _ ≤ (2*(r+2*K)*t)/D := by
      apply (le_div_iff₀ hD).mpr
      nlinarith only [hsolve]
    _ = (2*(r+2*K)/D)*t := by ring

#print axioms critical_coarse_ratio_bound

run_cmd do
  for name in [``critical_coarse_ratio_bound] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "CRITICAL_COARSE_RATIO_BOUND_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

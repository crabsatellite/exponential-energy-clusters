import ExponentialEnergyKernel.CriticalBalanceAbsorption

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- Pointwise source algebra after dividing the absorbed balance by positive t and D. -/
theorem critical_ratio_error_bound {a t eps D r C M delta : ℝ}
    (ht : 0 < t) (hD : 0 < D) (hC : 0 ≤ C) (hM : 0 ≤ M) (hdelta : 0 ≤ delta)
    (hbal : |D*a-r*t| ≤ C*(eps+a^2+t^2))
    (heps : eps ≤ delta*t) (ha : 0 ≤ a) (haM : a ≤ M*t) (htdelta : t ≤ delta) :
    |a/t-r/D| ≤ (C/D)*(delta*(1+M^2+1)) := by
  have hdiv : |D*a-r*t|/t ≤ C*(delta+a^2/t+t) := by
    calc
      _ ≤ (C*(eps+a^2+t^2))/t := div_le_div_of_nonneg_right hbal (le_of_lt ht)
      _ = C*(eps/t+a^2/t+t) := by field_simp [ne_of_gt ht]
      _ ≤ C*(delta+a^2/t+t) := by
        have heps' : eps/t ≤ delta := (div_le_iff₀ ht).mpr heps
        exact mul_le_mul_of_nonneg_left (by linarith) hC
  have hsq : a^2/t ≤ M^2*delta := by
    have hmul : a^2 ≤ (M*t)^2 := by nlinarith [ha,haM,hM]
    apply (div_le_iff₀ ht).mpr
    calc
      a^2 ≤ (M*t)^2 := hmul
      _ = M^2*t^2 := by ring
      _ ≤ M^2*delta*t := by
        have hh := mul_le_mul_of_nonneg_left htdelta (mul_nonneg hM (le_of_lt ht))
        nlinarith
  have hscaled : |D*a-r*t|/t ≤ C*(delta*(1+M^2+1)) := by
    calc
      _ ≤ C*(delta+a^2/t+t) := hdiv
      _ ≤ C*(delta+M^2*delta+delta) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hsq) htdelta) hC
      _ = C*(delta*(1+M^2+1)) := by ring
  have hratio : |D*(a/t-r/D)| = |D*a-r*t|/t := by
    have hlin : D*(a/t-r/D) = (D*a-r*t)/t := by
      field_simp [ne_of_gt hD,ne_of_gt ht]
      <;> ring
    rw [hlin,abs_div,abs_of_pos ht]
  calc
    _ = |D*(a/t-r/D)|/D := by rw [abs_mul,abs_of_pos hD]; field_simp [ne_of_gt hD]
    _ = (|D*a-r*t|/t)/D := by rw [hratio]
    _ ≤ (C*(delta*(1+M^2+1)))/D := div_le_div_of_nonneg_right hscaled (le_of_lt hD)
    _ = (C/D)*(delta*(1+M^2+1)) := by ring

#print axioms critical_ratio_error_bound

run_cmd do
  for name in [``critical_ratio_error_bound] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "CRITICAL_RATIO_ALGEBRA_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

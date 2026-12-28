import ExponentialEnergyKernel.ActualEndpointDisplacements

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- Literal original endpoint/old-coordinate chart has the exact same-coordinate max-norm sensitivity. -/
theorem endpointInteriorConfiguration_norm_difference_le {N : ℕ} {T : ℝ}
    (zx zy : FreeEndpointIndex N T → ℝ) (yx yy : OldInteriorIndex N T → ℝ) :
    ‖endpointInteriorConfiguration N T zx yx-endpointInteriorConfiguration N T zy yy‖ ≤
      max ‖zx-zy‖ ‖yx-yy‖ := by
  apply (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg (zx-zy)) (le_max_left _ _))).mpr
  intro j
  unfold endpointInteriorConfiguration
  by_cases hj : 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T
  · simp only [dif_pos hj,Pi.sub_apply]
    exact (norm_le_pi_norm (yx-yy) ⟨j,hj⟩).trans (le_max_right _ _)
  · simp only [dif_neg hj,Pi.sub_apply]
    by_cases hjf : (actualPowerMinimizer N T 1 j = 0 ∨ actualPowerMinimizer N T 1 j = T) ∧ j ≠ 0 ∧ j ≠ Fin.last N
    · rw [dif_pos hjf,dif_pos hjf]
      by_cases hj0 : actualPowerMinimizer N T 1 j = 0
      · rw [if_pos hj0,if_pos hj0]
        exact (norm_le_pi_norm (zx-zy) ⟨j,hjf⟩).trans (le_max_left _ _)
      · rw [if_neg hj0,if_neg hj0]
        rw [show (T-zx ⟨j,hjf⟩)-(T-zy ⟨j,hjf⟩) = -(zx ⟨j,hjf⟩-zy ⟨j,hjf⟩) by ring,norm_neg]
        exact (norm_le_pi_norm (zx-zy) ⟨j,hjf⟩).trans (le_max_left _ _)
    · rw [dif_neg hjf,dif_neg hjf,sub_self,norm_zero]
      exact le_trans (norm_nonneg (zx-zy)) (le_max_left _ _)

#print axioms endpointInteriorConfiguration_norm_difference_le

run_cmd do
  for name in [``endpointInteriorConfiguration_norm_difference_le] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ORIGINAL_ENDPOINT_INTERIOR_SENSITIVITY_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

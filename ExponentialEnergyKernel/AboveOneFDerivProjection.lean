import ExponentialEnergyKernel.AboveOneRegularBranchDerivative

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Project a full coupled-parameter fderiv Lipschitz bound onto the q direction;
the product norm gives exactly the displacement norm. -/
theorem fderiv_q_projection_lipschitz {F : (ℝ×E) → ℝ}
    {K : ℝ≥0} {s : Set (ℝ×E)} {q : ℝ} {z : E}
    (hLip : LipschitzOnWith K (fderiv ℝ F) s)
    (hqz : (q,z) ∈ s) (hq0 : (q,0) ∈ s) :
    ‖(fderiv ℝ F (q,z)) (1,0)-(fderiv ℝ F (q,0)) (1,0)‖ ≤
      (K : ℝ)*‖z‖ := by
  have hdist : dist (q,z) (q,0) = ‖z‖ := by
    rw [Prod.dist_eq]
    simp only [dist_self, dist_zero_right, max_eq_right (norm_nonneg z)]
  have hmap := hLip.dist_le_mul (q,z) hqz (q,0) hq0
  have happ := (fderiv ℝ F (q,z)-fderiv ℝ F (q,0)).le_opNorm (1,0)
  calc
    ‖(fderiv ℝ F (q,z)) (1,0)-(fderiv ℝ F (q,0)) (1,0)‖ =
        ‖(fderiv ℝ F (q,z)-fderiv ℝ F (q,0)) (1,0)‖ := by simp
    _ ≤ ‖fderiv ℝ F (q,z)-fderiv ℝ F (q,0)‖ * ‖(1,0)‖ := happ
    _ = dist (fderiv ℝ F (q,z)) (fderiv ℝ F (q,0)) := by
      rw [dist_eq_norm]
      simp only [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, mul_one]
    _ ≤ (K : ℝ)*dist (q,z) (q,0) := hmap
    _ = (K : ℝ)*‖z‖ := by rw [hdist]

#print axioms fderiv_q_projection_lipschitz

run_cmd do
  for name in [``fderiv_q_projection_lipschitz] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ABOVE_ONE_FDERIV_PROJECTION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

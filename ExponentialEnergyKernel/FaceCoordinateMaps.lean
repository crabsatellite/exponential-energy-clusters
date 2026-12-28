import ExponentialEnergyKernel.ActualFaceAnalytic
import Mathlib.Analysis.Calculus.FDeriv.Add

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- Exact original coordinate functional of an old-interior direction, zero at pinned points. -/
def oldInteriorCoordinateMap (N : ℕ) (T : ℝ) (j : Fin (N+1)) : (OldInteriorIndex N T → ℝ) →L[ℝ] ℝ :=
  if hj : 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T then
    ContinuousLinearMap.proj (⟨j,hj⟩ : OldInteriorIndex N T) else 0

theorem oldInteriorCoordinateMap_apply (N : ℕ) (T : ℝ) (j : Fin (N+1)) (v : OldInteriorIndex N T → ℝ) :
    oldInteriorCoordinateMap N T j v = oldInteriorDirection N T v j := by
  unfold oldInteriorCoordinateMap oldInteriorDirection
  split_ifs <;> rfl

theorem oldInteriorFace_coordinate_affine (N : ℕ) (T : ℝ) (j : Fin (N+1))
    (y : OldInteriorIndex N T → ℝ) :
    oldInteriorFaceConfiguration N T y j = oldInteriorCoordinateMap N T j y+
      (actualPowerMinimizer N T 1 j-oldInteriorCoordinateMap N T j (actualOldInteriorCoordinates N T)) := by
  unfold oldInteriorFaceConfiguration oldInteriorCoordinateMap actualOldInteriorCoordinates
  by_cases hj : 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T
  · simp only [dif_pos hj]
    change y ⟨j,hj⟩ = y ⟨j,hj⟩+(actualPowerMinimizer N T 1 j-actualPowerMinimizer N T 1 j)
    ring
  · simp only [dif_neg hj]
    change actualPowerMinimizer N T 1 j = (0 : ℝ)+(actualPowerMinimizer N T 1 j-0)
    ring

/-- Actual original face coordinate derivative, before differentiating the stationary equation. -/
theorem hasFDerivAt_oldInteriorFace_coordinate (N : ℕ) (T : ℝ) (j : Fin (N+1))
    (y : OldInteriorIndex N T → ℝ) :
    HasFDerivAt (fun v : OldInteriorIndex N T → ℝ => oldInteriorFaceConfiguration N T v j)
      (oldInteriorCoordinateMap N T j) y := by
  have h : HasFDerivAt (fun v : OldInteriorIndex N T → ℝ => oldInteriorCoordinateMap N T j v+
      (actualPowerMinimizer N T 1 j-oldInteriorCoordinateMap N T j (actualOldInteriorCoordinates N T)))
      (oldInteriorCoordinateMap N T j) y :=
    (oldInteriorCoordinateMap N T j).hasFDerivAt.add_const
      (actualPowerMinimizer N T 1 j-oldInteriorCoordinateMap N T j (actualOldInteriorCoordinates N T))
  have he : (fun v : OldInteriorIndex N T → ℝ => oldInteriorFaceConfiguration N T v j) =
      fun v => oldInteriorCoordinateMap N T j v+
        (actualPowerMinimizer N T 1 j-oldInteriorCoordinateMap N T j (actualOldInteriorCoordinates N T)) := by
    funext v
    exact oldInteriorFace_coordinate_affine N T j v
  rw [he]
  exact h

theorem oldInteriorFace_coordinate_at_index (N : ℕ) (T : ℝ) (y : OldInteriorIndex N T → ℝ)
    (i : OldInteriorIndex N T) : oldInteriorFaceConfiguration N T y i.val = y i := by
  unfold oldInteriorFaceConfiguration
  rw [dif_pos i.property]
  rfl

#print axioms hasFDerivAt_oldInteriorFace_coordinate

run_cmd do
  for name in [``oldInteriorCoordinateMap_apply, ``oldInteriorFace_coordinate_affine,
      ``hasFDerivAt_oldInteriorFace_coordinate, ``oldInteriorFace_coordinate_at_index] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_FACE_COORDINATE_MAPS_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

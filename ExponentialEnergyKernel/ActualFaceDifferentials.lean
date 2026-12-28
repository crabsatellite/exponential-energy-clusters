import ExponentialEnergyKernel.ActualInteriorFace

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

noncomputable instance oldInteriorIndexFintype (N : ℕ) (T : ℝ) : Fintype (OldInteriorIndex N T) := by
  classical
  unfold OldInteriorIndex
  infer_instance

/-- The face dimension is the actual source p, including its empty p=0 branch. -/
theorem oldInteriorIndex_card (N : ℕ) (T : ℝ) :
    Nat.card (OldInteriorIndex N T) = interiorCount T (actualPowerMinimizer N T 1) := by
  classical
  unfold OldInteriorIndex interiorCount interiorIndices
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Exact original face energy, before any local analytic or stationary claim. -/
def oldInteriorFaceEnergy (N : ℕ) (T q : ℝ) (y : OldInteriorIndex N T → ℝ) : ℝ :=
  positionalPowerEnergy q (oldInteriorFaceConfiguration N T y)

theorem oldInteriorFaceEnergy_at_one (N : ℕ) (T : ℝ) (y : OldInteriorIndex N T → ℝ) :
    oldInteriorFaceEnergy N T 1 y = positionalEnergy (oldInteriorFaceConfiguration N T y) :=
  positionalPowerEnergy_at_one _

/-- First derivative of the actual face energy consumes its exact original direction transport. -/
theorem hasDerivAt_oldInteriorFaceEnergy (N : ℕ) (T : ℝ) (v : OldInteriorIndex N T → ℝ) :
    HasDerivAt (fun t : ℝ => oldInteriorFaceEnergy N T 1
      (fun i => actualOldInteriorCoordinates N T i+t*v i))
      (positionalDirectionDerivative (actualPowerMinimizer N T 1) (oldInteriorDirection N T v) 0) 0 := by
  have he : (fun t : ℝ => oldInteriorFaceEnergy N T 1 (fun i => actualOldInteriorCoordinates N T i+t*v i)) =
      fun t : ℝ => positionalEnergy (positionalDirectionMove (actualPowerMinimizer N T 1) (oldInteriorDirection N T v) t) := by
    funext t
    rw [oldInteriorFaceEnergy_at_one, oldInteriorFace_direction_transport]
  rw [he]
  exact hasDerivAt_positionalDirectionEnergy _ _

/-- Actual face second directional derivative is its literal positive source Hessian quadratic. -/
theorem hasDerivAt_oldInteriorFaceDirectionDerivative (N : ℕ) (T : ℝ) (v : OldInteriorIndex N T → ℝ) :
    HasDerivAt (positionalDirectionDerivative (actualPowerMinimizer N T 1) (oldInteriorDirection N T v))
      (oldInteriorHessianQuadratic N T v) 0 := hasDerivAt_positionalDirectionDerivative _ _

theorem actualFace_second_direction_positive {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (v : OldInteriorIndex N T → ℝ) (hv : v ≠ 0) :
    HasDerivAt (fun t : ℝ => oldInteriorFaceEnergy N T 1
      (fun i => actualOldInteriorCoordinates N T i+t*v i))
      (positionalDirectionDerivative (actualPowerMinimizer N T 1) (oldInteriorDirection N T v) 0) 0 ∧
    HasDerivAt (positionalDirectionDerivative (actualPowerMinimizer N T 1) (oldInteriorDirection N T v))
      (oldInteriorHessianQuadratic N T v) 0 ∧ 0 < oldInteriorHessianQuadratic N T v := by
  exact ⟨hasDerivAt_oldInteriorFaceEnergy N T v, hasDerivAt_oldInteriorFaceDirectionDerivative N T v,
    actualOldInteriorHessian_positive hN hT v hv⟩

#print axioms actualFace_second_direction_positive

run_cmd do
  for name in [``oldInteriorIndex_card, ``oldInteriorFaceEnergy_at_one, ``hasDerivAt_oldInteriorFaceEnergy,
      ``hasDerivAt_oldInteriorFaceDirectionDerivative, ``actualFace_second_direction_positive] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_FACE_DIFFERENTIALS_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

import ExponentialEnergyKernel.ActualFaceAnalytic

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- The original interior stationary equation, with the common derivative factor q removed. -/
def oldInteriorStationaryEquation (N : ℕ) (T : ℝ)
    (z : ℝ×(OldInteriorIndex N T → ℝ)) (k : OldInteriorIndex N T) : ℝ :=
  powerRightForce z.1 (oldInteriorFaceConfiguration N T z.2) k.val-
    powerLeftForce z.1 (oldInteriorFaceConfiguration N T z.2) k.val

theorem powerRightForce_at_one {N : ℕ} (x : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    powerRightForce 1 x i = rightForce x i := by
  unfold powerRightForce
  simpa only [powerPairWeight, sub_self, Real.rpow_zero, Real.rpow_one, one_mul] using rightForce_pair_incidence x i

theorem powerLeftForce_at_one {N : ℕ} (x : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    powerLeftForce 1 x i = leftForce x i := by
  unfold powerLeftForce
  simpa only [powerPairWeight, sub_self, Real.rpow_zero, Real.rpow_one, one_mul] using leftForce_pair_incidence x i

theorem oldInteriorStationaryEquation_pairing (N : ℕ) (T : ℝ)
    (z : ℝ×(OldInteriorIndex N T → ℝ)) (k : OldInteriorIndex N T) :
    oldInteriorStationaryEquation N T z k =
      ∑ p ∈ pairs N, powerPairWeight z.1
        (oldInteriorFaceConfiguration N T z.2 p.2-oldInteriorFaceConfiguration N T z.2 p.1)*
        ((if p.1 = k.val then 1 else 0)-(if p.2 = k.val then 1 else 0)) := by
  exact (powerPoint_gradient_pairing z.1 (oldInteriorFaceConfiguration N T z.2) k.val).symm

/-- Actual original q=1 stationarity supplies the base equation without an assumed gradient gate. -/
theorem actualOldInteriorStationaryEquation_zero {N : ℕ} {T : ℝ} (hT : 0 < T) :
    oldInteriorStationaryEquation N T (1, actualOldInteriorCoordinates N T) = 0 := by
  funext k
  have h := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hb := minimizer_interior_force_balance h.1 h.2 k.val k.property.1 k.property.2
  unfold oldInteriorStationaryEquation
  rw [oldInteriorFace_at_critical, powerRightForce_at_one, powerLeftForce_at_one, hb, sub_self]
  rfl

#print axioms actualOldInteriorStationaryEquation_zero

run_cmd do
  for name in [``powerRightForce_at_one, ``powerLeftForce_at_one,
      ``oldInteriorStationaryEquation_pairing, ``actualOldInteriorStationaryEquation_zero] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_FACE_STATIONARY_EQUATION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

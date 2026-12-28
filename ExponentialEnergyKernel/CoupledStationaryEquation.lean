import ExponentialEnergyKernel.ActualEndpointDisplacements
import ExponentialEnergyKernel.FaceStationaryEquation

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- Actual source smooth old-interior stationary equation with endpoint displacements included. -/
def coupledOldInteriorStationaryEquation (N : ℕ) (T : ℝ)
    (w : (ℝ×(FreeEndpointIndex N T → ℝ))×(OldInteriorIndex N T → ℝ)) (k : OldInteriorIndex N T) : ℝ :=
  powerRightForce w.1.1 (endpointInteriorConfiguration N T w.1.2 w.2) k.val-
    powerLeftForce w.1.1 (endpointInteriorConfiguration N T w.1.2 w.2) k.val

/-- Zero actual endpoint displacement recovers the checked literal fixed-face equation exactly. -/
theorem coupledStationaryEquation_at_zero (N : ℕ) (T q : ℝ) (y : OldInteriorIndex N T → ℝ) :
    coupledOldInteriorStationaryEquation N T ((q,0),y) = oldInteriorStationaryEquation N T (q,y) := by
  unfold coupledOldInteriorStationaryEquation oldInteriorStationaryEquation
  rw [endpointInteriorConfiguration_at_zero]

theorem coupledStationaryEquation_critical_zero {N : ℕ} {T : ℝ} (hT : 0 < T) :
    coupledOldInteriorStationaryEquation N T (((1 : ℝ),0),actualOldInteriorCoordinates N T) = 0 := by
  rw [coupledStationaryEquation_at_zero]
  exact actualOldInteriorStationaryEquation_zero hT

theorem coupledStationaryEquation_pairing (N : ℕ) (T : ℝ)
    (w : (ℝ×(FreeEndpointIndex N T → ℝ))×(OldInteriorIndex N T → ℝ)) (k : OldInteriorIndex N T) :
    coupledOldInteriorStationaryEquation N T w k = ∑ p ∈ pairs N,
      powerPairWeight w.1.1 (endpointInteriorConfiguration N T w.1.2 w.2 p.2-endpointInteriorConfiguration N T w.1.2 w.2 p.1)*
        ((if p.1 = k.val then 1 else 0)-(if p.2 = k.val then 1 else 0)) := by
  exact (powerPoint_gradient_pairing w.1.1 (endpointInteriorConfiguration N T w.1.2 w.2) k.val).symm

#print axioms coupledStationaryEquation_critical_zero

run_cmd do
  for name in [``coupledStationaryEquation_at_zero, ``coupledStationaryEquation_critical_zero,
      ``coupledStationaryEquation_pairing] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_COUPLED_STATIONARY_EQUATION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

import ExponentialEnergyKernel.CoupledStationaryAnalytic
import ExponentialEnergyKernel.FaceStationaryJacobian
import ExponentialEnergyKernel.FaceHessianInvertible

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- Exact actual source partial Jacobian is unchanged by introducing its endpoint displacement parameters. -/
theorem actualCoupledStationaryJacobian_eq {N : ℕ} {T : ℝ} (hT : 0 < T) :
    (fderiv ℝ (coupledOldInteriorStationaryEquation N T) (((1 : ℝ),0),actualOldInteriorCoordinates N T)).comp
      (ContinuousLinearMap.inr ℝ (ℝ×(FreeEndpointIndex N T → ℝ)) (OldInteriorIndex N T → ℝ)) =
      oldInteriorHessianOperator N T := by
  have hdiff := (actualCoupledStationaryEquation_analyticAt (N := N) hT).differentiableAt.hasFDerivAt
  have hin : HasFDerivAt (fun y : OldInteriorIndex N T → ℝ => (((1 : ℝ), (0 : FreeEndpointIndex N T → ℝ)),y))
      (ContinuousLinearMap.inr ℝ (ℝ×(FreeEndpointIndex N T → ℝ)) (OldInteriorIndex N T → ℝ))
      (actualOldInteriorCoordinates N T) :=
    (hasFDerivAt_const (((1 : ℝ),(0 : FreeEndpointIndex N T → ℝ))) (actualOldInteriorCoordinates N T)).prodMk
      (hasFDerivAt_id _)
  have hcomp := hdiff.comp (actualOldInteriorCoordinates N T) hin
  have hsource := hasFDerivAt_oldInteriorStationaryEquation_at_one N T
  have he : (fun y : OldInteriorIndex N T → ℝ => coupledOldInteriorStationaryEquation N T (((1 : ℝ),0),y)) =
      fun y : OldInteriorIndex N T → ℝ => oldInteriorStationaryEquation N T (1,y) := by
    funext y
    exact coupledStationaryEquation_at_zero N T 1 y
  change HasFDerivAt (fun y : OldInteriorIndex N T → ℝ => coupledOldInteriorStationaryEquation N T (((1 : ℝ),0),y))
    _ (actualOldInteriorCoordinates N T) at hcomp
  rw [he] at hcomp
  exact hcomp.unique hsource

theorem actualCoupledStationaryJacobian_isInvertible {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ((fderiv ℝ (coupledOldInteriorStationaryEquation N T) (((1 : ℝ),0),actualOldInteriorCoordinates N T)).comp
      (ContinuousLinearMap.inr ℝ (ℝ×(FreeEndpointIndex N T → ℝ)) (OldInteriorIndex N T → ℝ))).IsInvertible := by
  rw [actualCoupledStationaryJacobian_eq hT]
  exact oldInteriorHessianOperator_isInvertible hN hT

#print axioms actualCoupledStationaryJacobian_isInvertible

run_cmd do
  for name in [``actualCoupledStationaryJacobian_eq, ``actualCoupledStationaryJacobian_isInvertible] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_COUPLED_STATIONARY_JACOBIAN_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

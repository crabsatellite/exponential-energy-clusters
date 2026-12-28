import ExponentialEnergyKernel.FaceHessianOperator
import ExponentialEnergyKernel.FaceStationaryAnalytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- The actual original stationary equation's old-coordinate derivative is the source Hessian operator. -/
theorem hasFDerivAt_oldInteriorStationaryEquation_at_one (N : ℕ) (T : ℝ) :
    HasFDerivAt (fun y : OldInteriorIndex N T → ℝ => oldInteriorStationaryEquation N T (1,y))
      (oldInteriorHessianOperator N T) (actualOldInteriorCoordinates N T) := by
  classical
  have he : (fun y : OldInteriorIndex N T → ℝ => oldInteriorStationaryEquation N T (1,y)) =
      fun y k => ∑ p ∈ pairs N, Real.exp (-(oldInteriorFaceConfiguration N T y p.2-oldInteriorFaceConfiguration N T y p.1))*
        ((if p.1 = k.val then 1 else 0)-(if p.2 = k.val then 1 else 0)) := by
    funext y k
    rw [oldInteriorStationaryEquation_pairing]
    simp only [powerPairWeight, sub_self, Real.rpow_zero, Real.rpow_one, one_mul]
  rw [he]
  unfold oldInteriorHessianOperator
  apply hasFDerivAt_pi.mpr
  intro k
  apply HasFDerivAt.fun_sum
  intro p _
  have hdiff := (hasFDerivAt_oldInteriorFace_coordinate N T p.2 (actualOldInteriorCoordinates N T)).sub
    (hasFDerivAt_oldInteriorFace_coordinate N T p.1 (actualOldInteriorCoordinates N T))
  have h := hdiff.neg.exp.mul_const
    ((if p.1 = k.val then (1 : ℝ) else 0)-(if p.2 = k.val then 1 else 0))
  have heval : oldInteriorFaceConfiguration N T (actualOldInteriorCoordinates N T) p.2-
      oldInteriorFaceConfiguration N T (actualOldInteriorCoordinates N T) p.1 =
      actualPowerMinimizer N T 1 p.2-actualPowerMinimizer N T 1 p.1 := by rw [oldInteriorFace_at_critical]
  simp only [Pi.neg_apply, Pi.sub_apply] at h
  rw [heval] at h
  convert h using 1
  ext v
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.sub_apply, oldInteriorPairDirectionMap]
  ring

/-- Exact partial derivative of the joint actual source stationary equation, consumed before implicit inversion. -/
theorem actualOldInteriorStationaryJacobian_eq {N : ℕ} {T : ℝ} (hT : 0 < T) :
    (fderiv ℝ (oldInteriorStationaryEquation N T) (1, actualOldInteriorCoordinates N T)).comp
      (ContinuousLinearMap.inr ℝ ℝ (OldInteriorIndex N T → ℝ)) = oldInteriorHessianOperator N T := by
  have hdiff := (actualOldInteriorStationaryEquation_analyticAt (N := N) hT).differentiableAt.hasFDerivAt
  have hin : HasFDerivAt (fun y : OldInteriorIndex N T → ℝ => ((1 : ℝ),y))
      (ContinuousLinearMap.inr ℝ ℝ (OldInteriorIndex N T → ℝ)) (actualOldInteriorCoordinates N T) :=
    (hasFDerivAt_const (1 : ℝ) (actualOldInteriorCoordinates N T)).prodMk (hasFDerivAt_id _)
  have hcomp := hdiff.comp (actualOldInteriorCoordinates N T) hin
  have hsource := hasFDerivAt_oldInteriorStationaryEquation_at_one N T
  exact hcomp.unique hsource

#print axioms actualOldInteriorStationaryJacobian_eq

run_cmd do
  for name in [``hasFDerivAt_oldInteriorStationaryEquation_at_one, ``actualOldInteriorStationaryJacobian_eq] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_FACE_STATIONARY_JACOBIAN_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

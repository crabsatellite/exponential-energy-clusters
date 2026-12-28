import ExponentialEnergyKernel.ActualEndpointDisplacements
import ExponentialEnergyKernel.FaceHessianOperator
import ExponentialEnergyKernel.CoupledStationaryEquation

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- Varying only actual old coordinates is precisely the original pinned-endpoint direction. -/
theorem endpointInteriorConfiguration_old_difference (N : ℕ) (T : ℝ)
    (z : FreeEndpointIndex N T → ℝ) (ya yx : OldInteriorIndex N T → ℝ) :
    endpointInteriorConfiguration N T z ya-endpointInteriorConfiguration N T z yx =
      oldInteriorDirection N T (ya-yx) := by
  funext j
  unfold endpointInteriorConfiguration oldInteriorDirection
  by_cases hj : 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T
  · simp only [dif_pos hj,Pi.sub_apply]
  · simp only [dif_neg hj,Pi.sub_apply,sub_self]

/-- Actual original old-coordinate gradient pairing, with all original pairs retained. -/
theorem originalOldInterior_gradient_pairing (N : ℕ) (T : ℝ)
    (x : Fin (N+1) → ℝ) (v : OldInteriorIndex N T → ℝ) :
    (∑ k : OldInteriorIndex N T, v k*(rightForce x k.val-leftForce x k.val)) =
      ∑ p ∈ pairs N, Real.exp (-(x p.2-x p.1))*
        (oldInteriorDirection N T v p.1-oldInteriorDirection N T v p.2) := by
  simp_rw [← point_gradient_pairing]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  have he : (∑ k : OldInteriorIndex N T, v k*(Real.exp (-(x p.2-x p.1))*
      ((if p.1 = k.val then 1 else 0)-(if p.2 = k.val then 1 else 0)))) =
      Real.exp (-(x p.2-x p.1))*
        ((∑ k : OldInteriorIndex N T, if p.1 = k.val then v k else 0)-
          (∑ k : OldInteriorIndex N T, if p.2 = k.val then v k else 0)) := by
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  rw [he,oldInteriorDirection_incidence_sum,oldInteriorDirection_incidence_sum]

/-- Original exponential convexity makes a genuinely stationary old-coordinate branch an optimizer. -/
theorem endpointInterior_stationary_old_minimum (N : ℕ) (T : ℝ)
    (z : FreeEndpointIndex N T → ℝ) (yx : OldInteriorIndex N T → ℝ)
    (hstat : coupledOldInteriorStationaryEquation N T ((1,z),yx) = 0)
    (ya : OldInteriorIndex N T → ℝ) :
    positionalEnergy (endpointInteriorConfiguration N T z yx) ≤
      positionalEnergy (endpointInteriorConfiguration N T z ya) := by
  let x := endpointInteriorConfiguration N T z yx
  let y := endpointInteriorConfiguration N T z ya
  let v := ya-yx
  have hd : ∀ j : Fin (N+1), y j-x j = oldInteriorDirection N T v j := by
    intro j
    exact congrFun (endpointInteriorConfiguration_old_difference N T z ya yx) j
  have hsum : (∑ p ∈ pairs N, (Real.exp (-(x p.2-x p.1))+
      Real.exp (-(x p.2-x p.1))*(oldInteriorDirection N T v p.1-oldInteriorDirection N T v p.2))) ≤
      positionalEnergy y := by
    unfold positionalEnergy
    apply Finset.sum_le_sum
    intro p _
    have h := exp_tangent (-(x p.2-x p.1)) (-(y p.2-y p.1))
    have he : -(y p.2-y p.1)-(-(x p.2-x p.1)) =
        oldInteriorDirection N T v p.1-oldInteriorDirection N T v p.2 := by linarith only [hd p.1,hd p.2]
    rwa [he] at h
  have hgrad : (∑ p ∈ pairs N, Real.exp (-(x p.2-x p.1))*
      (oldInteriorDirection N T v p.1-oldInteriorDirection N T v p.2)) = 0 := by
    rw [← originalOldInterior_gradient_pairing N T x v]
    apply Finset.sum_eq_zero
    intro k _
    have he := congrFun hstat k
    change powerRightForce 1 x k.val-powerLeftForce 1 x k.val = 0 at he
    rw [powerRightForce_at_one,powerLeftForce_at_one] at he
    rw [he,mul_zero]
  rw [Finset.sum_add_distrib,hgrad,add_zero] at hsum
  exact hsum

#print axioms endpointInterior_stationary_old_minimum

run_cmd do
  for name in [``endpointInteriorConfiguration_old_difference, ``originalOldInterior_gradient_pairing,
      ``endpointInterior_stationary_old_minimum] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ORIGINAL_ENDPOINT_INTERIOR_OPTIMIZATION_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

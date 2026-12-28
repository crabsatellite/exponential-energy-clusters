import ExponentialEnergyKernel.FaceCoordinateMaps

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

def oldInteriorPairDirectionMap (N : ℕ) (T : ℝ) (p : Fin (N+1) × Fin (N+1)) :
    (OldInteriorIndex N T → ℝ) →L[ℝ] ℝ := oldInteriorCoordinateMap N T p.2-oldInteriorCoordinateMap N T p.1

/-- Literal source Hessian linear operator on the actual old-interior space, in original pair coordinates. -/
def oldInteriorHessianOperator (N : ℕ) (T : ℝ) :
    (OldInteriorIndex N T → ℝ) →L[ℝ] (OldInteriorIndex N T → ℝ) :=
  ContinuousLinearMap.pi fun k : OldInteriorIndex N T =>
    ∑ p ∈ pairs N, (Real.exp (-(actualPowerMinimizer N T 1 p.2-actualPowerMinimizer N T 1 p.1))*
      ((if p.2 = k.val then 1 else 0)-(if p.1 = k.val then 1 else 0))) • oldInteriorPairDirectionMap N T p

theorem oldInteriorPairDirectionMap_apply (N : ℕ) (T : ℝ) (p : Fin (N+1) × Fin (N+1))
    (v : OldInteriorIndex N T → ℝ) :
    oldInteriorPairDirectionMap N T p v = oldInteriorDirection N T v p.2-oldInteriorDirection N T v p.1 := by
  simp only [oldInteriorPairDirectionMap, ContinuousLinearMap.sub_apply, oldInteriorCoordinateMap_apply]

theorem oldInteriorHessianOperator_apply (N : ℕ) (T : ℝ) (v : OldInteriorIndex N T → ℝ)
    (k : OldInteriorIndex N T) :
    oldInteriorHessianOperator N T v k = ∑ p ∈ pairs N,
      Real.exp (-(actualPowerMinimizer N T 1 p.2-actualPowerMinimizer N T 1 p.1))*
        (oldInteriorDirection N T v p.2-oldInteriorDirection N T v p.1)*
        ((if p.2 = k.val then 1 else 0)-(if p.1 = k.val then 1 else 0)) := by
  simp only [oldInteriorHessianOperator, ContinuousLinearMap.pi_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, oldInteriorPairDirectionMap_apply]
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- The original face direction is exactly the sum of its incidence at original old-interior indices. -/
theorem oldInteriorDirection_incidence_sum (N : ℕ) (T : ℝ) (v : OldInteriorIndex N T → ℝ)
    (j : Fin (N+1)) :
    (∑ k : OldInteriorIndex N T, if j = k.val then v k else 0) = oldInteriorDirection N T v j := by
  classical
  by_cases hj : 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T
  · let k : OldInteriorIndex N T := ⟨j,hj⟩
    have he : ∀ i : OldInteriorIndex N T, j = i.val ↔ i = k := by
      intro i
      constructor
      · intro h
        apply Subtype.ext
        exact h.symm
      · intro h
        subst i
        rfl
    simp only [he, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    unfold oldInteriorDirection
    rw [dif_pos hj]
  · have he : (∑ k : OldInteriorIndex N T, if j = k.val then v k else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hn : j ≠ k.val := by intro h; rw [h] at hj; exact hj k.property
      rw [if_neg hn]
    rw [he]
    unfold oldInteriorDirection
    rw [dif_neg hj]

/-- Exact source Hessian pairing equals the checked original weighted-square quadratic form. -/
theorem oldInteriorHessianOperator_pairing (N : ℕ) (T : ℝ) (v : OldInteriorIndex N T → ℝ) :
    (∑ k : OldInteriorIndex N T, v k*(oldInteriorHessianOperator N T v k)) = oldInteriorHessianQuadratic N T v := by
  simp only [oldInteriorHessianOperator_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold oldInteriorHessianQuadratic positionalHessianQuadratic
  apply Finset.sum_congr rfl
  intro p _
  have hinner : (∑ k : OldInteriorIndex N T, v k*
      (Real.exp (-(actualPowerMinimizer N T 1 p.2-actualPowerMinimizer N T 1 p.1))*
        (oldInteriorDirection N T v p.2-oldInteriorDirection N T v p.1)*
        ((if p.2 = k.val then 1 else 0)-(if p.1 = k.val then 1 else 0)))) =
      Real.exp (-(actualPowerMinimizer N T 1 p.2-actualPowerMinimizer N T 1 p.1))*
        (oldInteriorDirection N T v p.2-oldInteriorDirection N T v p.1)*
        ((∑ k : OldInteriorIndex N T, if p.2 = k.val then v k else 0)-
          (∑ k : OldInteriorIndex N T, if p.1 = k.val then v k else 0)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  rw [hinner, oldInteriorDirection_incidence_sum, oldInteriorDirection_incidence_sum]
  ring

#print axioms oldInteriorHessianOperator_pairing

run_cmd do
  for name in [``oldInteriorPairDirectionMap_apply, ``oldInteriorHessianOperator_apply,
      ``oldInteriorDirection_incidence_sum, ``oldInteriorHessianOperator_pairing] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_FACE_HESSIAN_OPERATOR_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

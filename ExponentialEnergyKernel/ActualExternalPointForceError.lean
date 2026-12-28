import ExponentialEnergyKernel.ActualPositivePairForceError
import ExponentialEnergyKernel.AnalyticFaceExternalForceIdentity
import ExponentialEnergyKernel.SourceExponentialErrorSum

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter Finset
open scoped Topology

/-- Actual external total force on every source left-cluster point equals constructed B(q) with exponential error. -/
theorem actual_external_point_force_eventual_exponential_error {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T)
    (hstrict : (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1) < criticalLambda hN hT)
    (i : Fin (N+1)) (hi : i.val < criticalMultiplicity N T) :
    SourceExponentialError (fun q : ℝ =>
      sourceClusterExternalPointForce q (actualPowerMinimizer N T q) (criticalMultiplicity N T) i-
        analyticBranchExternalForce hN hT q) := by
  classical
  let f : Fin (N+1) → ℝ → ℝ := fun j q => if criticalMultiplicity N T ≤ j.val then
    powerPairWeight q (actualPairDistance N T q i j)-powerPairWeight q
      (oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT q) j-
        oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT q) i) else 0
  have hf : ∀ j ∈ (Finset.univ : Finset (Fin (N+1))), SourceExponentialError (f j) := by
    intro j _
    by_cases hj : criticalMultiplicity N T ≤ j.val
    · have hi0 := (actualCritical_zero_iff hN hT i).mpr hi
      have hd : 0 < actualPairDistance N T 1 i j := by
        rw [actualPairDistance,hi0,sub_zero]
        exact actualCritical_external_positive hN hT j hj
      simpa only [f,if_pos hj] using actual_positive_pair_force_eventual_exponential_face_error hN hT hm hstrict i j hd
    · simpa only [f,if_neg hj] using SourceExponentialError.zero
  have hsum := source_exponential_error_sum Finset.univ f hf
  have he : (fun q : ℝ => ∑ j : Fin (N+1), f j q) = fun q : ℝ =>
      sourceClusterExternalPointForce q (actualPowerMinimizer N T q) (criticalMultiplicity N T) i-
        analyticBranchExternalForce hN hT q := by
    funext q
    rw [← analyticFace_external_point_force_eq_B hN hT i hi q]
    unfold sourceClusterExternalPointForce
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [f,actualPairDistance]
    split_ifs <;> ring
  rw [he] at hsum
  exact hsum

#print axioms actual_external_point_force_eventual_exponential_error

run_cmd do
  for name in [``actual_external_point_force_eventual_exponential_error] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_EXTERNAL_POINT_FORCE_ERROR_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

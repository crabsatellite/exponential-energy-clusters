import ExponentialEnergyKernel.FaceStationaryEquation

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- Actual removed-q stationary equations are jointly analytic, using each original positive incident distance. -/
theorem actualOldInteriorStationaryEquation_analyticAt {N : ℕ} {T : ℝ} (hT : 0 < T) :
    AnalyticAt ℝ (oldInteriorStationaryEquation N T) (1, actualOldInteriorCoordinates N T) := by
  classical
  apply AnalyticAt.pi
  intro k
  have he : (fun z : ℝ×(OldInteriorIndex N T → ℝ) => oldInteriorStationaryEquation N T z k) =
      fun z => ∑ p ∈ pairs N, powerPairWeight z.1
        (oldInteriorFaceConfiguration N T z.2 p.2-oldInteriorFaceConfiguration N T z.2 p.1)*
        ((if p.1 = k.val then 1 else 0)-(if p.2 = k.val then 1 else 0)) := by
    funext z
    exact oldInteriorStationaryEquation_pairing N T z k
  rw [he]
  apply Finset.analyticAt_fun_sum
  intro p hp
  let z : ℝ×(OldInteriorIndex N T → ℝ) := (1, actualOldInteriorCoordinates N T)
  by_cases hinc : p.1 = k.val ∨ p.2 = k.val
  · have hI :
        (0 < actualPowerMinimizer N T 1 p.1 ∧ actualPowerMinimizer N T 1 p.1 < T) ∨
        (0 < actualPowerMinimizer N T 1 p.2 ∧ actualPowerMinimizer N T 1 p.2 < T) := by
      rcases hinc with hi | hj
      · exact Or.inl (by rw [hi]; exact k.property)
      · exact Or.inr (by rw [hj]; exact k.property)
    have hd := actualCritical_pair_positive_of_interior hT hp hI
    have hface : 0 < oldInteriorFaceConfiguration N T z.2 p.2-oldInteriorFaceConfiguration N T z.2 p.1 := by
      dsimp [z]
      rw [oldInteriorFace_at_critical]
      exact hd
    have hdist := (oldInteriorFaceCoordinate_analyticAt N T p.2 z).sub
      (oldInteriorFaceCoordinate_analyticAt N T p.1 z)
    have harg : AnalyticAt ℝ (fun w : ℝ×(OldInteriorIndex N T → ℝ) =>
        (w.1,oldInteriorFaceConfiguration N T w.2 p.2-oldInteriorFaceConfiguration N T w.2 p.1)) z :=
      analyticAt_fst.prod hdist
    have hweight := (powerPairWeight_analyticAt_positive (q := z.1) hface).comp_of_eq harg rfl
    exact hweight.mul analyticAt_const
  · have hi : p.1 ≠ k.val := fun h => hinc (Or.inl h)
    have hj : p.2 ≠ k.val := fun h => hinc (Or.inr h)
    simp only [if_neg hi, if_neg hj, sub_self, mul_zero]
    exact analyticAt_const

#print axioms actualOldInteriorStationaryEquation_analyticAt

run_cmd do
  for name in [``actualOldInteriorStationaryEquation_analyticAt] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_FACE_STATIONARY_ANALYTIC_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

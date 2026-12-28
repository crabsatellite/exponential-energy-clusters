import ExponentialEnergyKernel.CoupledStationaryEquation
import ExponentialEnergyKernel.FaceStationaryAnalytic

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

theorem endpointInteriorCoordinate_analyticAt (N : ℕ) (T : ℝ) (j : Fin (N+1))
    (w : (ℝ×(FreeEndpointIndex N T → ℝ))×(OldInteriorIndex N T → ℝ)) :
    AnalyticAt ℝ (fun v : (ℝ×(FreeEndpointIndex N T → ℝ))×(OldInteriorIndex N T → ℝ) =>
      endpointInteriorConfiguration N T v.1.2 v.2 j) w := by
  classical
  have hparam : AnalyticAt ℝ (fun v : (ℝ×(FreeEndpointIndex N T → ℝ))×(OldInteriorIndex N T → ℝ) => v.1.2) w :=
    (analyticAt_snd (p := w.1)).comp_of_eq (analyticAt_fst (p := w)) rfl
  unfold endpointInteriorConfiguration
  by_cases hj : 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T
  · simp only [dif_pos hj]
    exact ((ContinuousLinearMap.proj (R := ℝ) (⟨j,hj⟩ : OldInteriorIndex N T)).analyticAt w.2).comp_of_eq
      (analyticAt_snd (p := w)) rfl
  · simp only [dif_neg hj]
    by_cases hjf : (actualPowerMinimizer N T 1 j = 0 ∨ actualPowerMinimizer N T 1 j = T) ∧ j ≠ 0 ∧ j ≠ Fin.last N
    · simp only [dif_pos hjf]
      have hproj : AnalyticAt ℝ (fun v : (ℝ×(FreeEndpointIndex N T → ℝ))×(OldInteriorIndex N T → ℝ) => v.1.2 ⟨j,hjf⟩) w :=
        (analyticAt_pi_iff.mp hparam) (⟨j,hjf⟩ : FreeEndpointIndex N T)
      by_cases hleft : actualPowerMinimizer N T 1 j = 0
      · simp only [if_pos hleft]
        exact hproj
      · simp only [if_neg hleft]
        exact analyticAt_const.sub hproj
    · simp only [dif_neg hjf]
      exact analyticAt_const

/-- Original smooth old-interior equations are analytic jointly in q, actual endpoint displacements and old points. -/
theorem actualCoupledStationaryEquation_analyticAt {N : ℕ} {T : ℝ} (hT : 0 < T) :
    AnalyticAt ℝ (coupledOldInteriorStationaryEquation N T) (((1 : ℝ),0),actualOldInteriorCoordinates N T) := by
  classical
  apply AnalyticAt.pi
  intro k
  have he : (fun w : (ℝ×(FreeEndpointIndex N T → ℝ))×(OldInteriorIndex N T → ℝ) => coupledOldInteriorStationaryEquation N T w k) =
      fun w => ∑ p ∈ pairs N, powerPairWeight w.1.1
        (endpointInteriorConfiguration N T w.1.2 w.2 p.2-endpointInteriorConfiguration N T w.1.2 w.2 p.1)*
        ((if p.1 = k.val then 1 else 0)-(if p.2 = k.val then 1 else 0)) := by
    funext w
    exact coupledStationaryEquation_pairing N T w k
  rw [he]
  apply Finset.analyticAt_fun_sum
  intro p hp
  let w : (ℝ×(FreeEndpointIndex N T → ℝ))×(OldInteriorIndex N T → ℝ) := (((1 : ℝ),0),actualOldInteriorCoordinates N T)
  by_cases hinc : p.1 = k.val ∨ p.2 = k.val
  · have hI :
        (0 < actualPowerMinimizer N T 1 p.1 ∧ actualPowerMinimizer N T 1 p.1 < T) ∨
        (0 < actualPowerMinimizer N T 1 p.2 ∧ actualPowerMinimizer N T 1 p.2 < T) := by
      rcases hinc with hi | hj
      · exact Or.inl (by rw [hi]; exact k.property)
      · exact Or.inr (by rw [hj]; exact k.property)
    have hd := actualCritical_pair_positive_of_interior hT hp hI
    have hface : 0 < endpointInteriorConfiguration N T w.1.2 w.2 p.2-endpointInteriorConfiguration N T w.1.2 w.2 p.1 := by
      dsimp [w]
      rw [endpointInteriorConfiguration_at_zero, oldInteriorFace_at_critical]
      exact hd
    have hdist := (endpointInteriorCoordinate_analyticAt N T p.2 w).sub (endpointInteriorCoordinate_analyticAt N T p.1 w)
    have hq : AnalyticAt ℝ (fun v : (ℝ×(FreeEndpointIndex N T → ℝ))×(OldInteriorIndex N T → ℝ) => v.1.1) w :=
      (analyticAt_fst (p := w.1)).comp_of_eq (analyticAt_fst (p := w)) rfl
    have harg := hq.prod hdist
    have hweight := (powerPairWeight_analyticAt_positive (q := w.1.1) hface).comp_of_eq harg rfl
    exact hweight.mul analyticAt_const
  · have hi : p.1 ≠ k.val := fun h => hinc (Or.inl h)
    have hj : p.2 ≠ k.val := fun h => hinc (Or.inr h)
    simp only [if_neg hi, if_neg hj, sub_self, mul_zero]
    exact analyticAt_const

#print axioms actualCoupledStationaryEquation_analyticAt

run_cmd do
  for name in [``endpointInteriorCoordinate_analyticAt, ``actualCoupledStationaryEquation_analyticAt] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_COUPLED_STATIONARY_ANALYTIC_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

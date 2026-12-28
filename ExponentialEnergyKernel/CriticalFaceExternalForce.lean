import ExponentialEnergyKernel.ActualFaceAnalytic
import ExponentialEnergyKernel.GeneralReflection

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- Original right endpoint term has the actual source critical multiplicity. -/
theorem critical_right_endpoint_exp_sum {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    (∑ j : Fin (N+1), if actualPowerMinimizer N T 1 j = T then Real.exp (-actualPowerMinimizer N T 1 j) else 0) =
      (criticalMultiplicity N T : ℝ)*Real.exp (-T) := by
  classical
  have h := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hcard := ordered_minimizer_endpoint_multiplicities hN h.1 h.2
  have he : (∑ j : Fin (N+1), if actualPowerMinimizer N T 1 j = T then Real.exp (-actualPowerMinimizer N T 1 j) else 0) =
      ∑ j : Fin (N+1), if actualPowerMinimizer N T 1 j = T then Real.exp (-T) else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with hj
    · rw [hj]
    · rfl
  rw [he, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilter : (Finset.univ.filter fun j : Fin (N+1) => actualPowerMinimizer N T 1 j = T).card = criticalMultiplicity N T := by
    have hsub : Nat.card {j : Fin (N+1) // actualPowerMinimizer N T 1 j = T} =
        (Finset.univ.filter fun j : Fin (N+1) => actualPowerMinimizer N T 1 j = T).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← hsub, ← hcard]
    rfl
  rw [hfilter]

/-- True old-interior finite sum equals its original-index subtype sum. -/
theorem critical_old_interior_exp_sum (N : ℕ) (T : ℝ) :
    (∑ j : Fin (N+1), if 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T then
      Real.exp (-actualPowerMinimizer N T 1 j) else 0) =
      ∑ k : OldInteriorIndex N T, Real.exp (-actualOldInteriorCoordinates N T k) := by
  classical
  rw [← Finset.sum_filter]
  unfold OldInteriorIndex actualOldInteriorCoordinates
  simpa only [Finset.subtype_univ] using
    (Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (Fin (N+1))))
      (p := fun j : Fin (N+1) => 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T)
      (fun j : Fin (N+1) => Real.exp (-actualPowerMinimizer N T 1 j))).symm

/-- Literal source B(1) decomposition keeps both original endpoint face and actual old interior coordinates. -/
theorem criticalExternalForce_eq_old_face_sum {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    criticalExternalForce N T = (criticalMultiplicity N T : ℝ)*Real.exp (-T)+
      ∑ k : OldInteriorIndex N T, Real.exp (-actualOldInteriorCoordinates N T k) := by
  classical
  have h := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have he : criticalExternalForce N T =
      (∑ j : Fin (N+1), if actualPowerMinimizer N T 1 j = T then Real.exp (-actualPowerMinimizer N T 1 j) else 0)+
      (∑ j : Fin (N+1), if 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T then
        Real.exp (-actualPowerMinimizer N T 1 j) else 0) := by
    unfold criticalExternalForce
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hzero : actualPowerMinimizer N T 1 j = 0
    · have hj : j.val < criticalMultiplicity N T := (actualCritical_zero_iff hN hT j).mp hzero
      simp only [if_neg (not_le.mpr hj), hzero, not_lt_zero, false_and, if_false]
      have hn : (0 : ℝ) ≠ T := ne_of_lt hT
      simp only [hn, if_false, zero_add, lt_self_iff_false, false_and]
    · have hj : criticalMultiplicity N T ≤ j.val := by
        have hnot : ¬ j.val < criticalMultiplicity N T := fun he => hzero ((actualCritical_zero_iff hN hT j).mpr he)
        exact le_of_not_gt hnot
      have hp : 0 < actualPowerMinimizer N T 1 j := actualCritical_external_positive hN hT j hj
      rw [if_pos hj]
      by_cases hright : actualPowerMinimizer N T 1 j = T
      · simp only [hright, if_true, lt_self_iff_false, and_false, if_false, add_zero]
      · have hinner : actualPowerMinimizer N T 1 j < T := lt_of_le_of_ne (h.1.1 j).2 hright
        simp only [if_neg hright, hp, hinner, and_self, if_true, zero_add]
  rw [he, critical_right_endpoint_exp_sum hN hT, critical_old_interior_exp_sum]

#print axioms criticalExternalForce_eq_old_face_sum

run_cmd do
  for name in [``critical_right_endpoint_exp_sum, ``critical_old_interior_exp_sum,
      ``criticalExternalForce_eq_old_face_sum] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_FACE_EXTERNAL_FORCE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

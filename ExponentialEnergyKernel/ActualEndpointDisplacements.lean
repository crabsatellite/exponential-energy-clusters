import ExponentialEnergyKernel.ActualFaceDifferentials

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section

/-- Literal free endpoint displacement indices of the source, excluding its pinned outermost points. -/
def FreeEndpointIndex (N : ℕ) (T : ℝ) : Type :=
  {i : Fin (N+1) // (actualPowerMinimizer N T 1 i = 0 ∨ actualPowerMinimizer N T 1 i = T) ∧
    i ≠ 0 ∧ i ≠ Fin.last N}

noncomputable instance freeEndpointIndexFintype (N : ℕ) (T : ℝ) : Fintype (FreeEndpointIndex N T) := by
  classical
  unfold FreeEndpointIndex
  infer_instance

/-- Source right displacements are measured from T; every free original index is retained. -/
def actualEndpointDisplacements (N : ℕ) (T q : ℝ) (i : FreeEndpointIndex N T) : ℝ :=
  if actualPowerMinimizer N T 1 i.val = 0 then actualPowerMinimizer N T q i.val else T-actualPowerMinimizer N T q i.val

def actualCurrentOldCoordinates (N : ℕ) (T q : ℝ) (i : OldInteriorIndex N T) : ℝ :=
  actualPowerMinimizer N T q i.val

/-- Literal source separation into endpoint displacements and old interior coordinates. -/
def endpointInteriorConfiguration (N : ℕ) (T : ℝ) (z : FreeEndpointIndex N T → ℝ)
    (y : OldInteriorIndex N T → ℝ) (j : Fin (N+1)) : ℝ :=
  if hj : 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T then y ⟨j,hj⟩
  else if hj : (actualPowerMinimizer N T 1 j = 0 ∨ actualPowerMinimizer N T 1 j = T) ∧ j ≠ 0 ∧ j ≠ Fin.last N then
    if actualPowerMinimizer N T 1 j = 0 then z ⟨j,hj⟩ else T-z ⟨j,hj⟩
  else actualPowerMinimizer N T 1 j

/-- At zero source displacement this is the exact original fixed endpoint face. -/
theorem endpointInteriorConfiguration_at_zero (N : ℕ) (T : ℝ) (y : OldInteriorIndex N T → ℝ) :
    endpointInteriorConfiguration N T 0 y = oldInteriorFaceConfiguration N T y := by
  funext j
  unfold endpointInteriorConfiguration oldInteriorFaceConfiguration
  split_ifs with hj hjf hj0
  · rfl
  · exact hj0.symm
  · have hjT : actualPowerMinimizer N T 1 j = T := hjf.1.resolve_left hj0
    change T-(0 : ℝ) = actualPowerMinimizer N T 1 j
    simpa only [sub_zero] using hjT.symm
  · rfl

theorem critical_nonInterior_isEndpoint {N : ℕ} {T : ℝ} (hT : 0 < T) (j : Fin (N+1))
    (hj : ¬ (0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T)) :
    actualPowerMinimizer N T 1 j = 0 ∨ actualPowerMinimizer N T 1 j = T := by
  have h := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  by_cases h0 : actualPowerMinimizer N T 1 j = 0
  · exact Or.inl h0
  · have hp : 0 < actualPowerMinimizer N T 1 j := lt_of_le_of_ne (h.1.1 j).1 (Ne.symm h0)
    right
    have hnot : ¬ actualPowerMinimizer N T 1 j < T := fun hlt => hj ⟨hp,hlt⟩
    exact le_antisymm (h.1.1 j).2 (le_of_not_gt hnot)

/-- Actual original q-minimum coordinates reconstruct exactly under the source displacement convention. -/
theorem endpointInteriorConfiguration_actual {N : ℕ} (hN : 0 < N) {T q : ℝ} (hT : 0 < T) (hq : 0 < q) :
    endpointInteriorConfiguration N T (actualEndpointDisplacements N T q) (actualCurrentOldCoordinates N T q) =
      actualPowerMinimizer N T q := by
  classical
  have h := actualPowerMinimizer_spec N (le_of_lt hT) hq
  have hspan := positionalPower_minimizer_full_span hN hq h.1 h.2
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hspancrit := minimizer_full_span hN hcrit.1 hcrit.2
  funext j
  unfold endpointInteriorConfiguration actualCurrentOldCoordinates
  by_cases hj : 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T
  · rw [dif_pos hj]
  · rw [dif_neg hj]
    by_cases hjf : (actualPowerMinimizer N T 1 j = 0 ∨ actualPowerMinimizer N T 1 j = T) ∧ j ≠ 0 ∧ j ≠ Fin.last N
    · rw [dif_pos hjf]
      unfold actualEndpointDisplacements
      split_ifs <;> simp
    · rw [dif_neg hjf]
      have hend := critical_nonInterior_isEndpoint hT j hj
      have hout : j = 0 ∨ j = Fin.last N := by
        by_cases h0 : j = 0
        · exact Or.inl h0
        · right
          by_contra hn
          exact hjf ⟨hend,h0,hn⟩
      rcases hout with rfl | rfl
      · rw [hspancrit.1, hspan.1]
      · rw [hspancrit.2, hspan.2]

theorem actualEndpointDisplacements_nonnegative {N : ℕ} {T q : ℝ} (hT : 0 < T) (hq : 0 < q)
    (i : FreeEndpointIndex N T) : 0 ≤ actualEndpointDisplacements N T q i := by
  have h := actualPowerMinimizer_spec N (le_of_lt hT) hq
  unfold actualEndpointDisplacements
  split_ifs
  · exact (h.1.1 i.val).1
  · exact sub_nonneg.mpr (h.1.1 i.val).2

#print axioms endpointInteriorConfiguration_actual

run_cmd do
  for name in [``endpointInteriorConfiguration_at_zero, ``critical_nonInterior_isEndpoint,
      ``endpointInteriorConfiguration_actual, ``actualEndpointDisplacements_nonnegative] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_ENDPOINT_DISPLACEMENTS_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

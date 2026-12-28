import ExponentialEnergyKernel.ActualCriticalReducedBranch

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

def actualCriticalReducedConfiguration {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (a : ℝ) : Fin (N+1) → ℝ :=
  endpointInteriorConfiguration N T (criticalReducedEndpointDisplacements hN hT a)
    (actualCriticalReducedOldCoordinates hN hT a)

theorem actualCriticalReducedConfiguration_at_zero {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    actualCriticalReducedConfiguration hN hT 0 = actualPowerMinimizer N T 1 := by
  unfold actualCriticalReducedConfiguration
  rw [criticalReducedEndpointDisplacements_zero,endpointInteriorConfiguration_at_zero,
    actualCriticalReducedOldCoordinates_at_zero,oldInteriorFace_at_critical]

theorem actualCriticalReducedConfiguration_analyticAt {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    AnalyticAt ℝ (actualCriticalReducedConfiguration hN hT) 0 := by
  have hmap : AnalyticAt ℝ (fun a : ℝ =>
      (((1 : ℝ),criticalReducedEndpointDisplacements hN hT a),actualCriticalReducedOldCoordinates hN hT a)) 0 :=
    (analyticAt_const.prod (criticalReducedEndpointDisplacements_analyticAt hN hT)).prod
      (actualCriticalReducedOldCoordinates_analyticAt hN hT)
  apply analyticAt_pi_iff.mpr
  intro j
  exact (endpointInteriorCoordinate_analyticAt N T j _).comp_of_eq hmap rfl

/-- Exact original reduced shape: a,T-a are the two true outer cluster points; every other endpoint remains pinned. -/
theorem actualCriticalReducedConfiguration_shape {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (a : ℝ) (j : Fin (N+1)) :
    actualCriticalReducedConfiguration hN hT a j =
      if j = criticalOuterIndex hN hT then a else if j = (criticalOuterIndex hN hT).rev then T-a else
        oldInteriorFaceConfiguration N T (actualCriticalReducedOldCoordinates hN hT a) j := by
  classical
  have houter0 := criticalOuterIndex_positive hN hT hm
  have houterN : criticalOuterIndex hN hT < Fin.last N := by
    change criticalMultiplicity N T-1 < N
    have hM := (criticalMultiplicity_bounds hN hT).2
    omega
  have hzero := (actualCritical_zero_iff hN hT _).mpr (criticalOuterIndex_in_cluster hN hT)
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hsym := ordered_minimizer_coordinate_symmetry hN hcrit.1 hcrit.2 (criticalOuterIndex hN hT)
  have hright : actualPowerMinimizer N T 1 (criticalOuterIndex hN hT).rev = T := by linarith
  have hrev0 : (0 : Fin (N+1)) < (criticalOuterIndex hN hT).rev := by
    change 0 < (criticalOuterIndex hN hT).rev.val
    rw [Fin.val_rev]
    dsimp [criticalOuterIndex]
    have hM := (criticalMultiplicity_bounds hN hT).2
    omega
  have hrevN : (criticalOuterIndex hN hT).rev < Fin.last N := by
    change (criticalOuterIndex hN hT).rev.val < N
    rw [Fin.val_rev]
    dsimp [criticalOuterIndex]
    have hM := (criticalMultiplicity_bounds hN hT).2
    omega
  have hfree : (actualPowerMinimizer N T 1 (criticalOuterIndex hN hT) = 0 ∨
      actualPowerMinimizer N T 1 (criticalOuterIndex hN hT) = T) ∧
      criticalOuterIndex hN hT ≠ 0 ∧ criticalOuterIndex hN hT ≠ Fin.last N :=
    ⟨Or.inl hzero,ne_of_gt houter0,ne_of_lt houterN⟩
  have hfrev : (actualPowerMinimizer N T 1 (criticalOuterIndex hN hT).rev = 0 ∨
      actualPowerMinimizer N T 1 (criticalOuterIndex hN hT).rev = T) ∧
      (criticalOuterIndex hN hT).rev ≠ 0 ∧ (criticalOuterIndex hN hT).rev ≠ Fin.last N :=
    ⟨Or.inr hright,ne_of_gt hrev0,ne_of_lt hrevN⟩
  by_cases hj : j = criticalOuterIndex hN hT
  · subst j
    rw [if_pos rfl]
    have hni : ¬ (0 < actualPowerMinimizer N T 1 (criticalOuterIndex hN hT) ∧
        actualPowerMinimizer N T 1 (criticalOuterIndex hN hT) < T) := by rw [hzero]; simp
    unfold actualCriticalReducedConfiguration endpointInteriorConfiguration
    rw [dif_neg hni,dif_pos hfree,if_pos hzero]
    unfold criticalReducedEndpointDisplacements
    rw [if_pos (Or.inl rfl)]
  · rw [if_neg hj]
    by_cases hjr : j = (criticalOuterIndex hN hT).rev
    · subst j
      rw [if_pos rfl]
      have hni : ¬ (0 < actualPowerMinimizer N T 1 (criticalOuterIndex hN hT).rev ∧
          actualPowerMinimizer N T 1 (criticalOuterIndex hN hT).rev < T) := by rw [hright]; simp
      have hnzero : actualPowerMinimizer N T 1 (criticalOuterIndex hN hT).rev ≠ 0 := by rw [hright]; exact ne_of_gt hT
      unfold actualCriticalReducedConfiguration endpointInteriorConfiguration
      rw [dif_neg hni,dif_pos hfrev,if_neg hnzero]
      unfold criticalReducedEndpointDisplacements
      rw [if_pos (Or.inr rfl)]
    · rw [if_neg hjr,← endpointInteriorConfiguration_at_zero]
      unfold actualCriticalReducedConfiguration endpointInteriorConfiguration
      by_cases hi : 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T
      · rw [dif_pos hi,dif_pos hi]
      · rw [dif_neg hi,dif_neg hi]
        split_ifs with hjf hj0
        · unfold criticalReducedEndpointDisplacements
          rw [if_neg (show ¬ (j = criticalOuterIndex hN hT ∨ j = (criticalOuterIndex hN hT).rev) from not_or.mpr ⟨hj,hjr⟩)]
          rfl
        · unfold criticalReducedEndpointDisplacements
          rw [if_neg (show ¬ (j = criticalOuterIndex hN hT ∨ j = (criticalOuterIndex hN hT).rev) from not_or.mpr ⟨hj,hjr⟩)]
          rfl
        · rfl

#print axioms actualCriticalReducedConfiguration_shape

run_cmd do
  for name in [``actualCriticalReducedConfiguration_at_zero, ``actualCriticalReducedConfiguration_analyticAt,
      ``actualCriticalReducedConfiguration_shape] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_REDUCED_GEOMETRY_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

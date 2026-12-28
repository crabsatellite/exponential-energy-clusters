import ExponentialEnergyKernel.ActualCriticalReducedFeasibility
import ExponentialEnergyKernel.CriticalInnerRadius

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

theorem actualCriticalInnerRadius_nonnegative {N : ℕ} (hN : 0 < N) {T q : ℝ} (hT : 0 < T) (hq : 0 < q) :
    0 ≤ actualCriticalInnerRadius hN hT q := by
  have h := actualPowerMinimizer_spec N (le_of_lt hT) hq
  unfold actualCriticalInnerRadius
  split_ifs
  · exact (h.1.1 _).1
  · exact le_rfl

/-- The source right endpoint displacement is exactly its reflected actual coordinate. -/
theorem actualEndpointDisplacement_at_right_reflected {N : ℕ} (hN : 0 < N) {T q : ℝ} (hT : 0 < T)
    (hq : 0 < q) (hq1 : q < 1) (i : FreeEndpointIndex N T)
    (hiT : actualPowerMinimizer N T 1 i.val = T) :
    actualEndpointDisplacements N T q i = actualPowerMinimizer N T q i.val.rev := by
  have hn : actualPowerMinimizer N T 1 i.val ≠ 0 := by rw [hiT]; exact ne_of_gt hT
  unfold actualEndpointDisplacements
  rw [if_neg hn]
  have h := actualPowerMinimizer_spec N (le_of_lt hT) hq
  have hs := positionalPower_minimizer_coordinate_symmetry hN hq (le_of_lt hq1) h.1 h.2 i.val
  linarith

/-- Every other original free left point is at most the source inner radius, forcing m>2. -/
theorem actualCritical_other_left_free_le_inner {N : ℕ} (hN : 0 < N) {T q : ℝ} (hT : 0 < T)
    (hq : 0 < q) (i : FreeEndpointIndex N T)
    (hi0 : actualPowerMinimizer N T 1 i.val = 0) (hino : i.val ≠ criticalOuterIndex hN hT) :
    actualPowerMinimizer N T q i.val ≤ actualCriticalInnerRadius hN hT q := by
  have hiM := (actualCritical_zero_iff hN hT i.val).mp hi0
  have hip : 0 < i.val.val := by
    have hn : i.val.val ≠ 0 := by intro he; exact i.property.2.1 (Fin.ext he)
    omega
  have hine : i.val.val ≠ criticalMultiplicity N T-1 := by
    intro he
    apply hino
    exact Fin.ext he
  have hlarge : 2 < criticalMultiplicity N T := by omega
  have horder : i.val ≤ criticalInnerIndex hN hT := by change i.val.val ≤ criticalMultiplicity N T-2; omega
  rw [actualCriticalInnerRadius,if_pos hlarge]
  exact (actualPowerMinimizer_spec N (le_of_lt hT) hq).1.2 horder

/-- Original actual endpoint parameters differ from the q=1 reduced parameters by at most rho. -/
theorem actualCriticalEndpointDisplacements_coordinate_error_le_inner {N : ℕ} (hN : 0 < N) {T q : ℝ}
    (hT : 0 < T) (hq : 0 < q) (hq1 : q < 1) (i : FreeEndpointIndex N T) :
    ‖actualEndpointDisplacements N T q i-
      criticalReducedEndpointDisplacements hN hT (actualCriticalOuterCoordinate hN hT q) i‖ ≤
      actualCriticalInnerRadius hN hT q := by
  have hrho := actualCriticalInnerRadius_nonnegative hN hT hq
  by_cases hmove : i.val = criticalOuterIndex hN hT ∨ i.val = (criticalOuterIndex hN hT).rev
  · have hactual : actualEndpointDisplacements N T q i = actualCriticalOuterCoordinate hN hT q := by
      rcases hmove with hi | hi
      · have hi0 : actualPowerMinimizer N T 1 i.val = 0 := by
          rw [hi]
          exact (actualCritical_zero_iff hN hT _).mpr (criticalOuterIndex_in_cluster hN hT)
        unfold actualEndpointDisplacements
        rw [if_pos hi0,hi]
        rfl
      · have hiT : actualPowerMinimizer N T 1 i.val = T := by rw [hi]; exact criticalOuterIndex_reflected_at_T hN hT
        rw [actualEndpointDisplacement_at_right_reflected hN hT hq hq1 i hiT,hi,Fin.rev_rev]
        rfl
    have hreduced : criticalReducedEndpointDisplacements hN hT (actualCriticalOuterCoordinate hN hT q) i =
        actualCriticalOuterCoordinate hN hT q := by unfold criticalReducedEndpointDisplacements; rw [if_pos hmove]
    rw [hactual,hreduced,sub_self,norm_zero]
    exact hrho
  · have hne := not_or.mp hmove
    have hreduced : criticalReducedEndpointDisplacements hN hT (actualCriticalOuterCoordinate hN hT q) i = 0 := by
      unfold criticalReducedEndpointDisplacements
      rw [if_neg hmove]
    rw [hreduced,sub_zero,Real.norm_eq_abs,abs_of_nonneg (actualEndpointDisplacements_nonnegative hT hq i)]
    by_cases hi0 : actualPowerMinimizer N T 1 i.val = 0
    · rw [actualEndpointDisplacements,if_pos hi0]
      exact actualCritical_other_left_free_le_inner hN hT hq i hi0 hne.1
    · have hiT : actualPowerMinimizer N T 1 i.val = T := i.property.1.resolve_left hi0
      have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
      have hs := ordered_minimizer_coordinate_symmetry hN hcrit.1 hcrit.2 i.val
      have hrev0 : actualPowerMinimizer N T 1 i.val.rev = 0 := by linarith
      have hn0 : i.val.rev ≠ 0 := by
        intro he
        apply i.property.2.2
        simpa only [Fin.rev_rev,Fin.rev_zero] using congrArg Fin.rev he
      have hnN : i.val.rev ≠ Fin.last N := by
        intro he
        apply i.property.2.1
        simpa only [Fin.rev_rev,Fin.rev_last] using congrArg Fin.rev he
      let ir : FreeEndpointIndex N T := ⟨i.val.rev,Or.inl hrev0,hn0,hnN⟩
      have hnr : ir.val ≠ criticalOuterIndex hN hT := by
        intro he
        apply hne.2
        simpa only [ir,Fin.rev_rev] using congrArg Fin.rev he
      rw [actualEndpointDisplacement_at_right_reflected hN hT hq hq1 i hiT]
      exact actualCritical_other_left_free_le_inner hN hT hq ir hrev0 hnr

/-- Exact original parameter norm comparison, including m=2 where every remaining slot has zero error. -/
theorem actualCriticalEndpointDisplacements_norm_error_le_inner {N : ℕ} (hN : 0 < N) {T q : ℝ}
    (hT : 0 < T) (hq : 0 < q) (hq1 : q < 1) :
    ‖actualEndpointDisplacements N T q-
      criticalReducedEndpointDisplacements hN hT (actualCriticalOuterCoordinate hN hT q)‖ ≤
      actualCriticalInnerRadius hN hT q := by
  apply (pi_norm_le_iff_of_nonneg (actualCriticalInnerRadius_nonnegative hN hT hq)).mpr
  intro i
  exact actualCriticalEndpointDisplacements_coordinate_error_le_inner hN hT hq hq1 i

#print axioms actualCriticalEndpointDisplacements_norm_error_le_inner

run_cmd do
  for name in [``actualCriticalInnerRadius_nonnegative, ``actualEndpointDisplacement_at_right_reflected,
      ``actualCritical_other_left_free_le_inner, ``actualCriticalEndpointDisplacements_coordinate_error_le_inner,
      ``actualCriticalEndpointDisplacements_norm_error_le_inner] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_ENDPOINT_COMPARISON_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

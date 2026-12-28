import ExponentialEnergyKernel.AnalyticBranchExternalForce

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset

/-- Literal external force on one original left-cluster point, retaining every original external index. -/
def sourceClusterExternalPointForce {N : ℕ} (q : ℝ) (x : Fin (N+1) → ℝ) (m : ℕ) (i : Fin (N+1)) : ℝ :=
  ∑ j : Fin (N+1), if m ≤ j.val then powerPairWeight q (x j-x i) else 0

theorem critical_right_endpoint_card {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    (Finset.univ.filter fun j : Fin (N+1) => actualPowerMinimizer N T 1 j = T).card = criticalMultiplicity N T := by
  classical
  have h := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hcard := ordered_minimizer_endpoint_multiplicities hN h.1 h.2
  have hsub : Nat.card {j : Fin (N+1) // actualPowerMinimizer N T 1 j = T} =
      (Finset.univ.filter fun j : Fin (N+1) => actualPowerMinimizer N T 1 j = T).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [← hsub,← hcard]
  rfl

/-- Exact original-index endpoint/interior decomposition of a fixed-face external sum. -/
theorem oldInteriorFace_external_sum {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (y : OldInteriorIndex N T → ℝ) (f : ℝ → ℝ) :
    (∑ j : Fin (N+1), if criticalMultiplicity N T ≤ j.val then f (oldInteriorFaceConfiguration N T y j) else 0) =
      (criticalMultiplicity N T : ℝ)*f T+∑ k : OldInteriorIndex N T, f (y k) := by
  classical
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hsplit : (∑ j : Fin (N+1), if criticalMultiplicity N T ≤ j.val then f (oldInteriorFaceConfiguration N T y j) else 0) =
      (∑ j : Fin (N+1), if actualPowerMinimizer N T 1 j = T then f T else 0)+
      (∑ j : Fin (N+1), if 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T then
        f (oldInteriorFaceConfiguration N T y j) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hz : actualPowerMinimizer N T 1 j = 0
    · have hj := (actualCritical_zero_iff hN hT j).mp hz
      have hn : actualPowerMinimizer N T 1 j ≠ T := by rw [hz]; exact ne_of_lt hT
      have hni : ¬ (0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T) := by rw [hz]; simp
      simp only [if_neg (not_le.mpr hj),if_neg hn,if_neg hni,zero_add]
    · have hj : criticalMultiplicity N T ≤ j.val := by
        exact le_of_not_gt (fun he => hz ((actualCritical_zero_iff hN hT j).mpr he))
      have hp := actualCritical_external_positive hN hT j hj
      rw [if_pos hj]
      by_cases hTj : actualPowerMinimizer N T 1 j = T
      · have hni : ¬ (0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T) := by rw [hTj]; simp
        rw [if_pos hTj,if_neg hni,add_zero]
        unfold oldInteriorFaceConfiguration
        rw [dif_neg hni,hTj]
      · have hinner : 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T :=
          ⟨hp,lt_of_le_of_ne (hcrit.1.1 j).2 hTj⟩
        simp only [if_neg hTj,if_pos hinner,zero_add]
  have hright : (∑ j : Fin (N+1), if actualPowerMinimizer N T 1 j = T then f T else 0) =
      (criticalMultiplicity N T : ℝ)*f T := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,critical_right_endpoint_card hN hT]
  have hinner : (∑ j : Fin (N+1), if 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T then
      f (oldInteriorFaceConfiguration N T y j) else 0) = ∑ k : OldInteriorIndex N T, f (y k) := by
    rw [← Finset.sum_filter]
    have he := (Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (Fin (N+1))))
      (p := fun j : Fin (N+1) => 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T)
      (fun j : Fin (N+1) => f (oldInteriorFaceConfiguration N T y j))).symm
    simp only [Finset.subtype_univ] at he
    rw [he]
    apply Finset.sum_congr rfl
    intro k _
    simp only [oldInteriorFaceConfiguration,dif_pos k.property]
  rw [hsplit,hright,hinner]

/-- Every original fixed-face left-cluster external force equals the constructed literal B(q). -/
theorem analyticFace_external_point_force_eq_B {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (i : Fin (N+1)) (hi : i.val < criticalMultiplicity N T) (q : ℝ) :
    sourceClusterExternalPointForce q (oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT q))
      (criticalMultiplicity N T) i = analyticBranchExternalForce hN hT q := by
  have hi0 := (actualCritical_zero_iff hN hT i).mpr hi
  have hni : ¬ (0 < actualPowerMinimizer N T 1 i ∧ actualPowerMinimizer N T 1 i < T) := by rw [hi0]; simp
  have hface0 : oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT q) i = 0 := by
    unfold oldInteriorFaceConfiguration
    rw [dif_neg hni,hi0]
  unfold sourceClusterExternalPointForce analyticBranchExternalForce
  simp only [hface0,sub_zero]
  exact oldInteriorFace_external_sum hN hT (actualAnalyticFaceBranch hN hT q) (powerPairWeight q)

#print axioms analyticFace_external_point_force_eq_B

run_cmd do
  for name in [``critical_right_endpoint_card, ``oldInteriorFace_external_sum, ``analyticFace_external_point_force_eq_B] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ANALYTIC_FACE_EXTERNAL_FORCE_IDENTITY_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

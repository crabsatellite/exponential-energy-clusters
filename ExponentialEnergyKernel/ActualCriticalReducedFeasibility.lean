import ExponentialEnergyKernel.ActualCriticalReducedGeometry

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter Finset
open scoped Topology

theorem criticalOuterIndex_reflected_at_T {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    actualPowerMinimizer N T 1 (criticalOuterIndex hN hT).rev = T := by
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hsym := ordered_minimizer_coordinate_symmetry hN hcrit.1 hcrit.2 (criticalOuterIndex hN hT)
  have hz := (actualCritical_zero_iff hN hT _).mpr (criticalOuterIndex_in_cluster hN hT)
  linarith

theorem critical_right_endpoint_ge_outer_rev {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (i : Fin (N+1)) (hi : actualPowerMinimizer N T 1 i = T) :
    (criticalOuterIndex hN hT).rev ≤ i := by
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hsym := ordered_minimizer_coordinate_symmetry hN hcrit.1 hcrit.2 i
  have hz : actualPowerMinimizer N T 1 i.rev = 0 := by linarith
  have hm := (actualCritical_zero_iff hN hT i.rev).mp hz
  have hM := criticalMultiplicity_bounds hN hT
  change (criticalOuterIndex hN hT).rev.val ≤ i.val
  rw [Fin.val_rev] at hm ⊢
  dsimp [criticalOuterIndex]
  have hilt := i.isLt
  omega

theorem actualCriticalReducedConfiguration_at_critical_zero {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (a : ℝ) (j : Fin (N+1))
    (hj0 : actualPowerMinimizer N T 1 j = 0) :
    actualCriticalReducedConfiguration hN hT a j = if j = criticalOuterIndex hN hT then a else 0 := by
  have hnr : j ≠ (criticalOuterIndex hN hT).rev := by
    intro he
    rw [he,criticalOuterIndex_reflected_at_T hN hT] at hj0
    linarith
  have hni : ¬ (0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T) := by rw [hj0]; simp
  rw [actualCriticalReducedConfiguration_shape hN hT hm]
  by_cases hj : j = criticalOuterIndex hN hT
  · rw [if_pos hj,if_pos hj]
  · rw [if_neg hj,if_neg hnr,if_neg hj]
    unfold oldInteriorFaceConfiguration
    rw [dif_neg hni,hj0]

theorem actualCriticalReducedConfiguration_at_critical_T {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (a : ℝ) (j : Fin (N+1))
    (hjT : actualPowerMinimizer N T 1 j = T) :
    actualCriticalReducedConfiguration hN hT a j = if j = (criticalOuterIndex hN hT).rev then T-a else T := by
  have hn : j ≠ criticalOuterIndex hN hT := by
    intro he
    have hz := (actualCritical_zero_iff hN hT _).mpr (criticalOuterIndex_in_cluster hN hT)
    rw [he,hz] at hjT
    linarith
  have hni : ¬ (0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T) := by rw [hjT]; simp
  rw [actualCriticalReducedConfiguration_shape hN hT hm,if_neg hn]
  by_cases hj : j = (criticalOuterIndex hN hT).rev
  · rw [if_pos hj,if_pos hj]
  · rw [if_neg hj,if_neg hj]
    unfold oldInteriorFaceConfiguration
    rw [dif_neg hni,hjT]

theorem actualCriticalReducedConfiguration_tendsto_at_zero {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    Tendsto (actualCriticalReducedConfiguration hN hT) (nhds 0) (nhds (actualPowerMinimizer N T 1)) := by
  have h := (actualCriticalReducedConfiguration_analyticAt hN hT).continuousAt.tendsto
  rwa [actualCriticalReducedConfiguration_at_zero] at h

/-- Original reduced configuration is feasible on the source a>=0 side near zero. -/
theorem actualCriticalReducedConfiguration_eventually_feasible {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) :
    ∀ᶠ a : ℝ in nhds 0, 0 ≤ a → feasible T (actualCriticalReducedConfiguration hN hT a) := by
  classical
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hlim := actualCriticalReducedConfiguration_tendsto_at_zero hN hT
  have haT : ∀ᶠ a : ℝ in nhds 0, a ≤ T := (eventually_lt_nhds hT).mono (fun _ h => le_of_lt h)
  have hb : ∀ j : Fin (N+1), ∀ᶠ a : ℝ in nhds 0, 0 ≤ a →
      0 ≤ actualCriticalReducedConfiguration hN hT a j ∧ actualCriticalReducedConfiguration hN hT a j ≤ T := by
    intro j
    by_cases hj0 : actualPowerMinimizer N T 1 j = 0
    · filter_upwards [haT] with a haT ha
      rw [actualCriticalReducedConfiguration_at_critical_zero hN hT hm a j hj0]
      split_ifs
      · exact ⟨ha,haT⟩
      · exact ⟨le_rfl,le_of_lt hT⟩
    · by_cases hjT : actualPowerMinimizer N T 1 j = T
      · filter_upwards [haT] with a haT ha
        rw [actualCriticalReducedConfiguration_at_critical_T hN hT hm a j hjT]
        split_ifs
        · exact ⟨sub_nonneg.mpr haT,sub_le_self T ha⟩
        · exact ⟨le_of_lt hT,le_rfl⟩
      · have hp : 0 < actualPowerMinimizer N T 1 j := lt_of_le_of_ne (hcrit.1.1 j).1 (Ne.symm hj0)
        have hTj : actualPowerMinimizer N T 1 j < T := lt_of_le_of_ne (hcrit.1.1 j).2 hjT
        have hjlim := (continuous_apply j).continuousAt.tendsto.comp hlim
        have hins := (hjlim.eventually (eventually_gt_nhds hp)).and (hjlim.eventually (eventually_lt_nhds hTj))
        exact hins.mono (fun _ h _ => ⟨le_of_lt h.1,le_of_lt h.2⟩)
  have ho : ∀ i j : Fin (N+1), ∀ᶠ a : ℝ in nhds 0, 0 ≤ a → i ≤ j →
      actualCriticalReducedConfiguration hN hT a i ≤ actualCriticalReducedConfiguration hN hT a j := by
    intro i j
    by_cases hij : i ≤ j
    · by_cases he : i = j
      · subst j
        exact Eventually.of_forall (fun _ _ _ => le_rfl)
      · have hlt : i < j := lt_of_le_of_ne hij he
        by_cases hd : 0 < actualPowerMinimizer N T 1 j-actualPowerMinimizer N T 1 i
        · have hi := (continuous_apply i).continuousAt.tendsto.comp hlim
          have hj := (continuous_apply j).continuousAt.tendsto.comp hlim
          exact ((hj.sub hi).eventually (eventually_gt_nhds hd)).mono (fun _ h _ _ => le_of_lt (sub_pos.mp h))
        · have hd0 : actualPowerMinimizer N T 1 j-actualPowerMinimizer N T 1 i = 0 :=
            le_antisymm (le_of_not_gt hd) (sub_nonneg.mpr (hcrit.1.2 hij))
          have hni : ¬ (0 < actualPowerMinimizer N T 1 i ∧ actualPowerMinimizer N T 1 i < T) := by
            intro hi
            have hp : (i,j) ∈ pairs N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩
            have hpos := actualCritical_pair_positive_of_interior hT hp (Or.inl hi)
            linarith
          rcases critical_nonInterior_isEndpoint hT i hni with hi0 | hiT
          · have hj0 : actualPowerMinimizer N T 1 j = 0 := by linarith
            have hjM := (actualCritical_zero_iff hN hT j).mp hj0
            have hino : i ≠ criticalOuterIndex hN hT := by
              intro he
              have hiv := congrArg Fin.val he
              dsimp [criticalOuterIndex] at hiv
              have hijv : i.val < j.val := hlt
              omega
            exact Eventually.of_forall (fun a ha _ => by
              rw [actualCriticalReducedConfiguration_at_critical_zero hN hT hm a i hi0,
                actualCriticalReducedConfiguration_at_critical_zero hN hT hm a j hj0,if_neg hino]
              split_ifs
              · exact ha
              · exact le_rfl)
          · have hjT : actualPowerMinimizer N T 1 j = T := by linarith
            have hige := critical_right_endpoint_ge_outer_rev hN hT i hiT
            have hjno : j ≠ (criticalOuterIndex hN hT).rev := by intro he; rw [he] at hlt; exact (not_lt_of_ge hige) hlt
            exact Eventually.of_forall (fun a ha _ => by
              rw [actualCriticalReducedConfiguration_at_critical_T hN hT hm a i hiT,
                actualCriticalReducedConfiguration_at_critical_T hN hT hm a j hjT,if_neg hjno]
              split_ifs
              · exact sub_le_self T ha
              · exact le_rfl)
    · exact Eventually.of_forall (fun _ _ h => (hij h).elim)
  have hbounds := Filter.eventually_all.mpr hb
  have horder := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (ho i))
  filter_upwards [hbounds,horder] with a hb ho ha
  exact ⟨fun j => hb j ha,fun i j hij => ho i j ha hij⟩

#print axioms actualCriticalReducedConfiguration_eventually_feasible

run_cmd do
  for name in [``criticalOuterIndex_reflected_at_T, ``critical_right_endpoint_ge_outer_rev,
      ``actualCriticalReducedConfiguration_at_critical_zero, ``actualCriticalReducedConfiguration_at_critical_T,
      ``actualCriticalReducedConfiguration_tendsto_at_zero, ``actualCriticalReducedConfiguration_eventually_feasible] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_REDUCED_FEASIBILITY_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

import ExponentialEnergyKernel.ActualAnalyticFaceBranch
import ExponentialEnergyKernel.FaceCoordinateMaps

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

theorem continuous_oldInteriorFaceConfiguration (N : ℕ) (T : ℝ) :
    Continuous (oldInteriorFaceConfiguration N T) := by
  apply continuous_pi
  intro j
  apply continuous_iff_continuousAt.mpr
  intro y
  exact (hasFDerivAt_oldInteriorFace_coordinate N T j y).continuousAt

theorem actualAnalyticFaceConfiguration_tendsto_at_one {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun q : ℝ => oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT q))
      (nhds 1) (nhds (actualPowerMinimizer N T 1)) := by
  have h := (continuous_oldInteriorFaceConfiguration N T).continuousAt.tendsto.comp
    (actualAnalyticFaceBranch_tendsto_at_one hN hT)
  rwa [oldInteriorFace_at_critical] at h

/-- Actual source old interior coordinates remain strictly inside the original interval near q=1. -/
theorem actualAnalyticFaceBranch_eventually_interior {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ q : ℝ in nhds 1, ∀ k : OldInteriorIndex N T,
      0 < actualAnalyticFaceBranch hN hT q k ∧ actualAnalyticFaceBranch hN hT q k < T := by
  have hpoint : ∀ k : OldInteriorIndex N T, ∀ᶠ q : ℝ in nhds 1,
      0 < actualAnalyticFaceBranch hN hT q k ∧ actualAnalyticFaceBranch hN hT q k < T := by
    intro k
    have hlim : Tendsto (fun q : ℝ => actualAnalyticFaceBranch hN hT q k) (nhds 1)
        (nhds (actualOldInteriorCoordinates N T k)) :=
      (continuous_apply k).continuousAt.tendsto.comp (actualAnalyticFaceBranch_tendsto_at_one hN hT)
    exact (hlim.eventually (eventually_gt_nhds k.property.1)).and
      (hlim.eventually (eventually_lt_nhds k.property.2))
  exact Filter.eventually_all.mpr hpoint

/-- The actual fixed-endpoint stationary branch is feasible; pinned critical collisions remain pinned. -/
theorem actualAnalyticFaceConfiguration_eventually_feasible {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ q : ℝ in nhds 1, feasible T (oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT q)) := by
  classical
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hinside := actualAnalyticFaceBranch_eventually_interior hN hT
  have hbounds : ∀ᶠ q : ℝ in nhds 1, ∀ j : Fin (N+1),
      0 ≤ oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT q) j ∧
      oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT q) j ≤ T := by
    filter_upwards [hinside] with q hq
    intro j
    unfold oldInteriorFaceConfiguration
    split_ifs with hj
    · exact ⟨le_of_lt (hq ⟨j,hj⟩).1, le_of_lt (hq ⟨j,hj⟩).2⟩
    · exact hcrit.1.1 j
  have hordered : ∀ i j : Fin (N+1), ∀ᶠ q : ℝ in nhds 1,
      i ≤ j → oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT q) i ≤
        oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT q) j := by
    intro i j
    by_cases hij : i ≤ j
    · by_cases he : i = j
      · subst j
        exact Eventually.of_forall (fun _ _ => le_rfl)
      · have hlt : i < j := lt_of_le_of_ne hij he
        have hp : (i,j) ∈ pairs N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        by_cases hd : 0 < actualPowerMinimizer N T 1 j-actualPowerMinimizer N T 1 i
        · have hlim := actualAnalyticFaceConfiguration_tendsto_at_one hN hT
          have hi : Tendsto (fun q : ℝ => oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT q) i)
              (nhds 1) (nhds (actualPowerMinimizer N T 1 i)) := (continuous_apply i).continuousAt.tendsto.comp hlim
          have hj : Tendsto (fun q : ℝ => oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT q) j)
              (nhds 1) (nhds (actualPowerMinimizer N T 1 j)) := (continuous_apply j).continuousAt.tendsto.comp hlim
          have hpos := (hj.sub hi).eventually (eventually_gt_nhds hd)
          exact hpos.mono (fun _ h _ => le_of_lt (sub_pos.mp h))
        · have hz : actualPowerMinimizer N T 1 j-actualPowerMinimizer N T 1 i = 0 :=
            le_antisymm (le_of_not_gt hd) (sub_nonneg.mpr (hcrit.1.2 hij))
          exact Eventually.of_forall (fun q _ => le_of_eq (sub_eq_zero.mp
            (oldInteriorFace_pair_zero_constant hT hp hz (actualAnalyticFaceBranch hN hT q))).symm)
    · exact Eventually.of_forall (fun _ h => (hij h).elim)
  have hall := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hordered i))
  filter_upwards [hbounds, hall] with q hq horder
  exact ⟨hq, fun i j hij => horder i j hij⟩

#print axioms actualAnalyticFaceConfiguration_eventually_feasible

run_cmd do
  for name in [``continuous_oldInteriorFaceConfiguration, ``actualAnalyticFaceConfiguration_tendsto_at_one,
      ``actualAnalyticFaceBranch_eventually_interior, ``actualAnalyticFaceConfiguration_eventually_feasible] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_FACE_BRANCH_GEOMETRY_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

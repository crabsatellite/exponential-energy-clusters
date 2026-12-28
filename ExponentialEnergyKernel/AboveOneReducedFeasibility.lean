import ExponentialEnergyKernel.AboveOneReducedStrictComparison

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset Set Filter
open scoped Topology

theorem reducedBranchConfiguration_analyticAt {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    AnalyticAt ℝ (reducedBranchConfiguration hN hT)
      ((1 : ℝ),(0 : FreeEndpointIndex N T → ℝ)) := by
  let u₀ : ℝ×(FreeEndpointIndex N T → ℝ) := (1,0)
  let w₀ : (ℝ×(FreeEndpointIndex N T → ℝ))×(OldInteriorIndex N T → ℝ) :=
    (u₀,actualOldInteriorCoordinates N T)
  have hmap : AnalyticAt ℝ (fun u : ℝ×(FreeEndpointIndex N T → ℝ) =>
      (u,actualCoupledAnalyticBranch hN hT u)) u₀ :=
    analyticAt_id.prod (actualCoupledAnalyticBranch_analyticAt hN hT)
  have heq : (fun u : ℝ×(FreeEndpointIndex N T → ℝ) =>
      (u,actualCoupledAnalyticBranch hN hT u)) u₀ = w₀ := by
    dsimp [u₀,w₀]
    rw [actualCoupledAnalyticBranch_at_base hN hT]
  apply AnalyticAt.pi
  intro j
  exact (endpointInteriorCoordinate_analyticAt N T j w₀).comp_of_eq hmap heq

theorem reducedBranchConfiguration_tendsto_at_base {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    Tendsto (reducedBranchConfiguration hN hT) (nhds (1,0))
      (nhds (actualPowerMinimizer N T 1)) := by
  have h := (reducedBranchConfiguration_analyticAt hN hT).continuousAt.tendsto
  rwa [reducedBranchConfiguration_at_base hN hT] at h

/-- Local regular ordering and old-interior bounds lift any feasible original
endpoint chart with the same z to the actual coupled branch. This transports
the source endpoint admissibility without imposing a new minimizer premise. -/
theorem reducedBranchConfiguration_eventually_feasible_of_same_displacement {N : ℕ}
    (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ u : ℝ×(FreeEndpointIndex N T → ℝ) in nhds (1,0),
      ∀ y : OldInteriorIndex N T → ℝ,
      feasible T (endpointInteriorConfiguration N T u.2 y) →
      feasible T (reducedBranchConfiguration hN hT u) := by
  classical
  have hlim := reducedBranchConfiguration_tendsto_at_base hN hT
  have hinside : ∀ j : Fin (N+1), ∀ᶠ u : ℝ×(FreeEndpointIndex N T → ℝ) in nhds (1,0),
      (0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T) →
      0 ≤ reducedBranchConfiguration hN hT u j ∧ reducedBranchConfiguration hN hT u j ≤ T := by
    intro j
    by_cases hj : 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T
    · have hjlim := (continuous_apply j).continuousAt.tendsto.comp hlim
      have hev := (hjlim.eventually (eventually_gt_nhds hj.1)).and
        (hjlim.eventually (eventually_lt_nhds hj.2))
      exact hev.mono (fun _ hu _ => ⟨le_of_lt hu.1,le_of_lt hu.2⟩)
    · exact Eventually.of_forall (fun _ hu => (hj hu).elim)
  have hregular : ∀ p : Fin (N+1) × Fin (N+1),
      ∀ᶠ u : ℝ×(FreeEndpointIndex N T → ℝ) in nhds (1,0),
      p ∈ regularPairs N T → reducedBranchConfiguration hN hT u p.1 <
        reducedBranchConfiguration hN hT u p.2 := by
    intro p
    by_cases hp : p ∈ regularPairs N T
    · have hd := regular_pair_distance_positive_at_critical hN hT hp
      have hdl := ((continuous_apply p.2).continuousAt.tendsto.comp hlim).sub
        ((continuous_apply p.1).continuousAt.tendsto.comp hlim)
      exact (hdl.eventually (eventually_gt_nhds hd)).mono (fun _ hu _ => sub_pos.mp hu)
    · exact Eventually.of_forall (fun _ hu => (hp hu).elim)
  have hins := Filter.eventually_all.mpr hinside
  have hreg := Filter.eventually_all.mpr hregular
  filter_upwards [hins,hreg] with u hinside hregular
  intro y hy
  have hendpoint : ∀ j : Fin (N+1),
      (actualPowerMinimizer N T 1 j = 0 ∨ actualPowerMinimizer N T 1 j = T) →
      reducedBranchConfiguration hN hT u j = endpointInteriorConfiguration N T u.2 y j := by
    intro j hj
    exact endpointInteriorConfiguration_endpoint_independent u.2
      (actualCoupledAnalyticBranch hN hT u) y j hj
  constructor
  · intro j
    by_cases hj : 0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T
    · exact hinside j hj
    · rw [hendpoint j (critical_nonInterior_isEndpoint hT j hj)]
      exact hy.1 j
  · intro i j hij
    by_cases he : i = j
    · subst j
      exact le_rfl
    · have hij' : i < j := lt_of_le_of_ne hij he
      have hp : (i,j) ∈ pairs N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij'⟩
      by_cases hc : endpointClusterPair T (i,j)
      · have hi : actualPowerMinimizer N T 1 i = 0 ∨ actualPowerMinimizer N T 1 i = T :=
          hc.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
        have hj : actualPowerMinimizer N T 1 j = 0 ∨ actualPowerMinimizer N T 1 j = T :=
          hc.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
        rw [hendpoint i hi,hendpoint j hj]
        exact hy.2 hij
      · have hreg : (i,j) ∈ regularPairs N T := Finset.mem_filter.mpr ⟨hp,hc⟩
        exact le_of_lt (hregular (i,j) hreg)

#print axioms reducedBranchConfiguration_eventually_feasible_of_same_displacement

run_cmd do
  for name in [``reducedBranchConfiguration_analyticAt,
      ``reducedBranchConfiguration_tendsto_at_base,
      ``reducedBranchConfiguration_eventually_feasible_of_same_displacement] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ABOVE_ONE_REDUCED_FEASIBILITY_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

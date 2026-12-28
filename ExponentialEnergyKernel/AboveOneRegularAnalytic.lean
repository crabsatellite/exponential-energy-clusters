import ExponentialEnergyKernel.AboveOneEnergyPartition
import Mathlib.Analysis.Calculus.ContDiff.RCLike

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset Set Filter
open scoped Topology ContDiff NNReal

def regularPairEnergy {N : ℕ} (T : ℝ)
    (w : (ℝ×(FreeEndpointIndex N T → ℝ))×(OldInteriorIndex N T → ℝ)) : ℝ :=
  ∑ p ∈ regularPairs N T, powerKernel w.1.1
    (endpointInteriorConfiguration N T w.1.2 w.2 p.2-
      endpointInteriorConfiguration N T w.1.2 w.2 p.1)

theorem regular_pair_distance_positive_at_critical {N : ℕ} (hN : 0 < N)
    {T : ℝ} (hT : 0 < T) {p : Fin (N+1) × Fin (N+1)}
    (hp : p ∈ regularPairs N T) :
    0 < actualPowerMinimizer N T 1 p.2-actualPowerMinimizer N T 1 p.1 := by
  classical
  have hpair : p ∈ pairs N := (Finset.mem_filter.mp (show p ∈ (pairs N).filter
    (fun p => ¬ endpointClusterPair T p) from hp)).1
  have hord : p.1 < p.2 := (Finset.mem_filter.mp hpair).2
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hnonneg := (feasible_pair_distance_mem hcrit.1 hpair).1
  by_contra hn
  have hz : actualPowerMinimizer N T 1 p.2 = actualPowerMinimizer N T 1 p.1 :=
    sub_eq_zero.mp (le_antisymm (le_of_not_gt hn) hnonneg)
  have hleft : 0 < actualPowerMinimizer N T 1 p.1 := by
    by_cases h0 : actualPowerMinimizer N T 1 p.1 = 0
    · have hp2 : actualPowerMinimizer N T 1 p.2 = 0 := by linarith
      have hcluster : endpointClusterPair T p := Or.inl ⟨h0,hp2⟩
      exact False.elim ((Finset.mem_filter.mp hp).2 hcluster)
    · exact lt_of_le_of_ne (hcrit.1.1 p.1).1 (Ne.symm h0)
  have hright : actualPowerMinimizer N T 1 p.2 < T := by
    by_cases hT2 : actualPowerMinimizer N T 1 p.2 = T
    · have hp1 : actualPowerMinimizer N T 1 p.1 = T := by linarith
      have hcluster : endpointClusterPair T p := Or.inr ⟨hp1,hT2⟩
      exact False.elim ((Finset.mem_filter.mp hp).2 hcluster)
    · exact lt_of_le_of_ne (hcrit.1.1 p.2).2 hT2
  have hleftT : actualPowerMinimizer N T 1 p.1 < T :=
    lt_of_le_of_lt (hcrit.1.2 (le_of_lt hord)) hright
  have hsimple := minimizer_interior_simple hcrit.1 hcrit.2 p.1 hleft hleftT
  exact hsimple.2.2 p.2 (Ne.symm (ne_of_lt hord)) hz

theorem regularPairEnergy_analyticAt {N : ℕ} (hN : 0 < N)
    {T : ℝ} (hT : 0 < T) :
    AnalyticAt ℝ (regularPairEnergy T)
      (((1 : ℝ),0),actualOldInteriorCoordinates N T) := by
  classical
  unfold regularPairEnergy
  apply Finset.analyticAt_fun_sum
  intro p hp
  let w : (ℝ×(FreeEndpointIndex N T → ℝ))×(OldInteriorIndex N T → ℝ) :=
    (((1 : ℝ),0),actualOldInteriorCoordinates N T)
  have hd := regular_pair_distance_positive_at_critical hN hT hp
  have hcoord := (endpointInteriorCoordinate_analyticAt N T p.2 w).sub
    (endpointInteriorCoordinate_analyticAt N T p.1 w)
  have hq : AnalyticAt ℝ (fun v : (ℝ×(FreeEndpointIndex N T → ℝ))×
      (OldInteriorIndex N T → ℝ) => v.1.1) w :=
    (analyticAt_fst (p := w.1)).comp_of_eq (analyticAt_fst (p := w)) rfl
  have harg := hq.prod hcoord
  have heq : (fun v : (ℝ×(FreeEndpointIndex N T → ℝ))×
      (OldInteriorIndex N T → ℝ) =>
      (v.1.1, endpointInteriorConfiguration N T v.1.2 v.2 p.2-
        endpointInteriorConfiguration N T v.1.2 v.2 p.1)) w =
      (1, actualPowerMinimizer N T 1 p.2-actualPowerMinimizer N T 1 p.1) := by
    dsimp [w]
    rw [endpointInteriorConfiguration_at_zero, oldInteriorFace_at_critical]
  exact (powerKernel_analyticAt_positive (q := (1 : ℝ)) hd).comp_of_eq harg heq

theorem regularPairEnergy_local_lipschitz {N : ℕ} (hN : 0 < N)
    {T : ℝ} (hT : 0 < T) :
    ∃ K : ℝ≥0, ∃ s : Set ((ℝ×(FreeEndpointIndex N T → ℝ))×
      (OldInteriorIndex N T → ℝ)),
      s ∈ nhds (((1 : ℝ),0),actualOldInteriorCoordinates N T) ∧
      LipschitzOnWith K (regularPairEnergy T) s := by
  have hc : ContDiffAt ℝ 1 (regularPairEnergy T)
      (((1 : ℝ),0),actualOldInteriorCoordinates N T) :=
    (regularPairEnergy_analyticAt hN hT).contDiffAt
  exact hc.exists_lipschitzOnWith

#print axioms regularPairEnergy_local_lipschitz

run_cmd do
  for name in [``regular_pair_distance_positive_at_critical,
      ``regularPairEnergy_analyticAt, ``regularPairEnergy_local_lipschitz] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ABOVE_ONE_REGULAR_ANALYTIC_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

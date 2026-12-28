import ExponentialEnergyKernel.ActualCriticalReducedFeasibility
import ExponentialEnergyKernel.SourcePowerForceIncidence
import Mathlib.Analysis.Calculus.ContDiff.RCLike

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter Finset
open scoped Topology NNReal

/-- Every original force to the right of the true outer cluster point has positive critical distance. -/
theorem critical_outer_right_distance_positive {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (j : Fin (N+1)) (hj : criticalOuterIndex hN hT < j) :
    0 < actualPowerMinimizer N T 1 j-actualPowerMinimizer N T 1 (criticalOuterIndex hN hT) := by
  have hjM : criticalMultiplicity N T ≤ j.val := by
    have hm := (criticalMultiplicity_bounds hN hT).1
    change criticalMultiplicity N T-1 < j.val at hj
    omega
  rw [(actualCritical_zero_iff hN hT _).mpr (criticalOuterIndex_in_cluster hN hT),sub_zero]
  exact actualCritical_external_positive hN hT j hjM

/-- Literal original normalized right force is jointly analytic at the actual critical source configuration. -/
theorem critical_outer_right_force_analyticAt {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    AnalyticAt ℝ (fun w : ℝ×(Fin (N+1) → ℝ) => powerRightForce w.1 w.2 (criticalOuterIndex hN hT))
      (1,actualPowerMinimizer N T 1) := by
  classical
  have hcoord : ∀ j : Fin (N+1), AnalyticAt ℝ (fun w : ℝ×(Fin (N+1) → ℝ) => w.2 j)
      (1,actualPowerMinimizer N T 1) := by
    intro j
    exact ((ContinuousLinearMap.proj (R := ℝ) j).analyticAt (actualPowerMinimizer N T 1)).comp_of_eq
      (analyticAt_snd (p := ((1 : ℝ),actualPowerMinimizer N T 1))) rfl
  simp_rw [powerRightForce_eq_point_sum]
  apply Finset.analyticAt_fun_sum
  intro j _
  by_cases hj : criticalOuterIndex hN hT < j
  · simp only [if_pos hj]
    have hd := critical_outer_right_distance_positive hN hT j hj
    have harg : AnalyticAt ℝ (fun w : ℝ×(Fin (N+1) → ℝ) =>
        (w.1,w.2 j-w.2 (criticalOuterIndex hN hT))) (1,actualPowerMinimizer N T 1) :=
      analyticAt_fst.prod ((hcoord j).sub (hcoord (criticalOuterIndex hN hT)))
    exact (powerPairWeight_analyticAt_positive (q := (1 : ℝ)) hd).comp_of_eq harg rfl
  · simp only [if_neg hj]
    exact analyticAt_const

theorem critical_outer_right_force_local_lipschitz {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∃ K : ℝ≥0, ∃ s : Set (ℝ×(Fin (N+1) → ℝ)), s ∈ nhds (1,actualPowerMinimizer N T 1) ∧
      LipschitzOnWith K (fun w : ℝ×(Fin (N+1) → ℝ) => powerRightForce w.1 w.2 (criticalOuterIndex hN hT)) s := by
  have hc : ContDiffAt ℝ 1 (fun w : ℝ×(Fin (N+1) → ℝ) => powerRightForce w.1 w.2 (criticalOuterIndex hN hT))
      (1,actualPowerMinimizer N T 1) := (critical_outer_right_force_analyticAt hN hT).contDiffAt
  exact hc.exists_lipschitzOnWith

#print axioms critical_outer_right_force_local_lipschitz

run_cmd do
  for name in [``critical_outer_right_distance_positive, ``critical_outer_right_force_analyticAt,
      ``critical_outer_right_force_local_lipschitz] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ORIGINAL_CRITICAL_OUTER_RIGHT_ANALYTIC_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

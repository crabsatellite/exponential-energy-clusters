import ExponentialEnergyKernel.AboveOneClusterGeometry
import ExponentialEnergyKernel.AboveOneKernelPair

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset Set Filter
open scoped Topology

theorem left_endpoint_chart_bounds {N : ℕ} {T : ℝ}
    (z : FreeEndpointIndex N T → ℝ) (y : OldInteriorIndex N T → ℝ)
    (hz : ∀ k, 0 ≤ z k) (j : Fin (N+1)) (hj : actualPowerMinimizer N T 1 j = 0) :
    0 ≤ endpointInteriorConfiguration N T z y j ∧
      endpointInteriorConfiguration N T z y j ≤ ‖z‖ := by
  have hnot : ¬ (0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T) := by
    rw [hj]
    simp
  unfold endpointInteriorConfiguration
  rw [dif_neg hnot]
  by_cases hf : (actualPowerMinimizer N T 1 j = 0 ∨ actualPowerMinimizer N T 1 j = T) ∧
      j ≠ 0 ∧ j ≠ Fin.last N
  · rw [dif_pos hf,if_pos hj]
    exact ⟨hz ⟨j,hf⟩,nonnegative_displacement_le_norm z hz ⟨j,hf⟩⟩
  · rw [dif_neg hf,hj]
    exact ⟨le_rfl,norm_nonneg z⟩

theorem right_endpoint_chart_bounds {N : ℕ} {T : ℝ} (hT : 0 < T)
    (z : FreeEndpointIndex N T → ℝ) (y : OldInteriorIndex N T → ℝ)
    (hz : ∀ k, 0 ≤ z k) (j : Fin (N+1)) (hj : actualPowerMinimizer N T 1 j = T) :
    T-‖z‖ ≤ endpointInteriorConfiguration N T z y j ∧
      endpointInteriorConfiguration N T z y j ≤ T := by
  have hnot : ¬ (0 < actualPowerMinimizer N T 1 j ∧ actualPowerMinimizer N T 1 j < T) := by
    rw [hj]
    simp
  have hj0 : actualPowerMinimizer N T 1 j ≠ 0 := by rw [hj]; exact ne_of_gt hT
  unfold endpointInteriorConfiguration
  rw [dif_neg hnot]
  by_cases hf : (actualPowerMinimizer N T 1 j = 0 ∨ actualPowerMinimizer N T 1 j = T) ∧
      j ≠ 0 ∧ j ≠ Fin.last N
  · rw [dif_pos hf,if_neg hj0]
    have h0 := hz ⟨j,hf⟩
    have hbound := nonnegative_displacement_le_norm z hz ⟨j,hf⟩
    constructor <;> linarith
  · rw [dif_neg hf,hj]
    exact ⟨sub_le_self _ (norm_nonneg z),le_rfl⟩

/-- Each same-endpoint original pair has distance between zero and the maximum
original displacement, without a factor-two change of scale. -/
theorem endpoint_cluster_pair_distance_bounds {N : ℕ} {T : ℝ} (hT : 0 < T)
    (z : FreeEndpointIndex N T → ℝ) (y : OldInteriorIndex N T → ℝ)
    (hz : ∀ k, 0 ≤ z k) (hx : feasible T (endpointInteriorConfiguration N T z y))
    {p : Fin (N+1) × Fin (N+1)} (hp : p ∈ endpointClusterPairs N T) :
    0 ≤ endpointInteriorConfiguration N T z y p.2-endpointInteriorConfiguration N T z y p.1 ∧
      endpointInteriorConfiguration N T z y p.2-endpointInteriorConfiguration N T z y p.1 ≤ ‖z‖ := by
  classical
  have hpair : p ∈ pairs N := (Finset.mem_filter.mp hp).1
  have hc : endpointClusterPair T p := (Finset.mem_filter.mp hp).2
  have hn := sub_nonneg.mpr (hx.2 (le_of_lt (Finset.mem_filter.mp hpair).2))
  refine ⟨hn,?_⟩
  rcases hc with h | h
  · have hi := left_endpoint_chart_bounds z y hz p.1 h.1
    have hj := left_endpoint_chart_bounds z y hz p.2 h.2
    linarith
  · have hi := right_endpoint_chart_bounds hT z y hz p.1 h.1
    have hj := right_endpoint_chart_bounds hT z y hz p.2 h.2
    linarith

def endpointCuspConstant (d₀ : ℝ) : ℝ :=
  Real.exp (-d₀)*min (Real.exp (-1)) (1-Real.exp (-1))

theorem endpointCuspConstant_positive (d₀ : ℝ) : 0 < endpointCuspConstant d₀ := by
  unfold endpointCuspConstant
  exact mul_pos (Real.exp_pos _) (lt_min (Real.exp_pos _)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))))

/-- The manuscript's single pinned endpoint pair supplies a lower bound on the
whole literal H_q-H_1 sum; every other original pair correction is nonnegative. -/
theorem endpointClusterEnergy_cusp_lower_bound {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (z : FreeEndpointIndex N T → ℝ) (y : OldInteriorIndex N T → ℝ)
    (hz : ∀ k, 0 ≤ z k) (hx : feasible T (endpointInteriorConfiguration N T z y))
    {δ d₀ : ℝ} (hδ : 0 < δ) (hs : 0 < ‖z‖) (hsmall : ‖z‖ ≤ d₀) (hd₀ : d₀ < 1) :
    endpointCuspConstant d₀*‖z‖*min (δ*Real.log (1/‖z‖)) 1 ≤
      endpointClusterEnergy T (1+δ) z-endpointClusterEnergy T 1 z := by
  classical
  obtain ⟨p,hp,hpdist⟩ := endpoint_cluster_maximum_pair hN hT z y hz hs
  have hn : ∀ a ∈ endpointClusterPairs N T,
      0 ≤ powerKernel (1+δ) (endpointInteriorConfiguration N T z y a.2-
          endpointInteriorConfiguration N T z y a.1)-
        powerKernel 1 (endpointInteriorConfiguration N T z y a.2-
          endpointInteriorConfiguration N T z y a.1) := by
    intro a ha
    have hb := endpoint_cluster_pair_distance_bounds hT z y hz hx ha
    exact powerKernel_above_one_nonneg hb.1 (hb.2.trans (hsmall.trans (le_of_lt hd₀))) (le_of_lt hδ)
  have hsum := Finset.single_le_sum hn hp
  have hpair := powerKernel_above_one_cusp (d := ‖z‖) hs hsmall (hs.trans_le hsmall) hd₀ hδ
  rw [← hpdist] at hpair
  have hcombined := hpair.trans hsum
  rw [hpdist] at hcombined
  rw [Finset.sum_sub_distrib,
    endpointClusterEnergy_independent_old_coordinates,
    endpointClusterEnergy_independent_old_coordinates] at hcombined
  exact hcombined

#print axioms endpointClusterEnergy_cusp_lower_bound

run_cmd do
  for name in [``left_endpoint_chart_bounds, ``right_endpoint_chart_bounds,
      ``endpoint_cluster_pair_distance_bounds, ``endpointCuspConstant_positive,
      ``endpointClusterEnergy_cusp_lower_bound] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ABOVE_ONE_CLUSTER_CUSP_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

import ExponentialEnergyKernel.CoupledBranchConsumers
import Mathlib.Topology.MetricSpace.Lipschitz

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology NNReal

/-- Source bounded inverse/sensitivity estimate on the exact actual old-coordinate comparison. -/
theorem actualOldCoordinates_face_error_le_displacement {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∃ K : ℝ≥0, ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      ‖actualCurrentOldCoordinates N T q-actualAnalyticFaceBranch hN hT q‖ ≤
        (K : ℝ)*‖actualEndpointDisplacements N T q‖ := by
  obtain ⟨K,s,hs,hLip⟩ := actualCoupledAnalyticBranch_local_lipschitz hN hT
  have hq : Tendsto (fun q : ℝ => q) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := nhdsWithin_le_nhds
  have hz := actualEndpointDisplacements_tendsto_at_one hN hT
  have hactualIn := (hq.prodMk_nhds hz).eventually hs
  have hzero : Tendsto (fun q : ℝ => (q,(0 : FreeEndpointIndex N T → ℝ)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (1,0)) := hq.prodMk_nhds tendsto_const_nhds
  have hzeroIn := hzero.eventually hs
  have hactual := actualMinimum_oldCoordinates_eq_coupled_eventually hN hT
  have hface : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1),
      actualCoupledAnalyticBranch hN hT (q,0) = actualAnalyticFaceBranch hN hT q :=
    (actualCoupledBranch_at_zero_eq_face_eventually hN hT).filter_mono nhdsWithin_le_nhds
  refine ⟨K, ?_⟩
  filter_upwards [hactualIn,hzeroIn,hactual,hface] with q hactualIn hzeroIn hactual hface
  have h := hLip.dist_le_mul (q,actualEndpointDisplacements N T q) hactualIn (q,0) hzeroIn
  rw [← hactual, hface] at h
  have hparam : dist (q,actualEndpointDisplacements N T q) (q,0) = ‖actualEndpointDisplacements N T q‖ := by
    rw [Prod.dist_eq]
    simp only [dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]
  rw [hparam, dist_eq_norm] at h
  exact h

#print axioms actualOldCoordinates_face_error_le_displacement

run_cmd do
  for name in [``actualOldCoordinates_face_error_le_displacement] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_FACE_APPROXIMATION_BOUND_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

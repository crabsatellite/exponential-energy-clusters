import ExponentialEnergyKernel.AboveOneReducedFeasibility
import ExponentialEnergyKernel.CoupledBranchConsumers

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- The actual selected original q>1 global minimum has zero endpoint
displacements. All feasible comparison objects and cusp constants are produced
from the original source chart; no strict first-order margin is assumed. -/
theorem actualEndpointDisplacements_eventually_zero_above_one {N : ℕ}
    (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ q : ℝ in nhdsWithin 1 (Ioi 1), actualEndpointDisplacements N T q = 0 := by
  obtain ⟨η,s₀,hη,hs₀,hstrict⟩ := reducedBranch_uniform_strict_split hN hT
  have hwithin : nhdsWithin (1 : ℝ) (Ioi 1) ≤ nhds 1 := nhdsWithin_le_nhds
  have hq : Tendsto (fun q : ℝ => q) (nhdsWithin 1 (Ioi 1)) (nhds 1) := hwithin
  have hz := (actualEndpointDisplacements_tendsto_at_one_two_sided hN hT).mono_left hwithin
  have htraj := hq.prodMk_nhds hz
  have htraj1 : Tendsto (fun q : ℝ => ((1 : ℝ),actualEndpointDisplacements N T q))
      (nhdsWithin 1 (Ioi 1)) (nhds (1,0)) := tendsto_const_nhds.prodMk_nhds hz
  have htraj0 : Tendsto (fun q : ℝ => (q,(0 : FreeEndpointIndex N T → ℝ)))
      (nhdsWithin 1 (Ioi 1)) (nhds (1,0)) := hq.prodMk_nhds tendsto_const_nhds
  have hfeas := reducedBranchConfiguration_eventually_feasible_of_same_displacement hN hT
  have hfeas1 := htraj1.eventually hfeas
  have hfeas0 := htraj0.eventually hfeas
  have hsize : ∀ᶠ q : ℝ in nhdsWithin 1 (Ioi 1), ‖actualEndpointDisplacements N T q‖ ≤ s₀ := by
    have hn := (continuous_norm.tendsto (0 : FreeEndpointIndex N T → ℝ)).comp hz
    have hs' := hn.eventually (eventually_lt_nhds (by simpa only [norm_zero] using hs₀))
    exact hs'.mono (fun _ h => le_of_lt h)
  have hqsmall := hq.eventually (eventually_lt_nhds (by linarith : (1 : ℝ) < 1+η))
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Ioi 1), q ∈ Ioi 1 := self_mem_nhdsWithin
  have hbranch := actualMinimum_oldCoordinates_eq_coupled_eventually_above_one hN hT
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  filter_upwards [hfeas1,hfeas0,hsize,hqsmall,hq1,hbranch] with q hfeas1 hfeas0 hsize hqsmall hq1 hbranch
  have hqt : 1 < q := hq1
  have hqpos : 0 < q := by linarith
  have hmin := actualPowerMinimizer_spec N (le_of_lt hT) hqpos
  have hchart : feasible T (endpointInteriorConfiguration N T
      (actualEndpointDisplacements N T q) (actualCurrentOldCoordinates N T q)) := by
    rw [endpointInteriorConfiguration_actual hN hT hqpos]
    exact hmin.1
  have hx1 := hfeas1 (actualCurrentOldCoordinates N T q) hchart
  have hchart0 : feasible T (endpointInteriorConfiguration N T 0 (actualOldInteriorCoordinates N T)) := by
    rw [endpointInteriorConfiguration_at_zero,oldInteriorFace_at_critical]
    exact hcrit.1
  have hx0 := hfeas0 (actualOldInteriorCoordinates N T) hchart0
  have hactual : reducedBranchConfiguration hN hT (q,actualEndpointDisplacements N T q) =
      actualPowerMinimizer N T q := by
    unfold reducedBranchConfiguration
    rw [← hbranch,endpointInteriorConfiguration_actual hN hT hqpos]
  by_contra hnot
  have hn : 0 < ‖actualEndpointDisplacements N T q‖ := norm_pos_iff.mpr hnot
  have hqsum : 1+(q-1) = q := by ring
  have hsplit := hstrict (q-1) (sub_pos.mpr hqt) (by linarith)
    (actualEndpointDisplacements N T q) (actualEndpointDisplacements_nonnegative hT hqpos)
    hn hsize hx1 (by rw [hqsum,hactual]; exact hmin.1)
  rw [hqsum,hactual] at hsplit
  exact (not_lt_of_ge (hmin.2 _ hx0)) hsplit

/-- Actual q>1 minima equal the constructed original fixed-endpoint analytic
face after the source cusp comparison excludes every split. -/
theorem actualPowerMinimizer_eq_analytic_face_eventually_above_one {N : ℕ}
    (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ q : ℝ in nhdsWithin 1 (Ioi 1), actualPowerMinimizer N T q =
      oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT q) := by
  have hzero := actualEndpointDisplacements_eventually_zero_above_one hN hT
  have hy := actualMinimum_oldCoordinates_eq_coupled_eventually_above_one hN hT
  have hface := (actualCoupledBranch_at_zero_eq_face_eventually hN hT).filter_mono
    (show nhdsWithin (1 : ℝ) (Ioi 1) ≤ nhds 1 from nhdsWithin_le_nhds)
  have hq1 : ∀ᶠ q : ℝ in nhdsWithin 1 (Ioi 1), q ∈ Ioi 1 := self_mem_nhdsWithin
  filter_upwards [hzero,hy,hface,hq1] with q hzero hy hface hq1
  have hqt : 1 < q := hq1
  have hqpos : 0 < q := by linarith
  rw [← endpointInteriorConfiguration_actual hN hT hqpos,hzero,hy,hzero,hface,
    endpointInteriorConfiguration_at_zero]

#print axioms actualPowerMinimizer_eq_analytic_face_eventually_above_one

run_cmd do
  for name in [``actualEndpointDisplacements_eventually_zero_above_one,
      ``actualPowerMinimizer_eq_analytic_face_eventually_above_one] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ABOVE_ONE_ACTUAL_NO_SPLIT_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

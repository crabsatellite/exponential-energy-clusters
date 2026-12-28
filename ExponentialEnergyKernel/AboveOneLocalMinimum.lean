import ExponentialEnergyKernel.AboveOneOriginalChart

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Source neighborhood argument on every original configuration and every
global-minimum inequality, before the compactness consumer. -/
theorem original_minimum_near_critical_eq_face {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ w : ℝ×(Fin (N+1) → ℝ) in nhds (1,actualPowerMinimizer N T 1),
      1 < w.1 → feasible T w.2 →
      (∀ a : Fin (N+1) → ℝ, feasible T a → positionalPowerEnergy w.1 w.2 ≤ positionalPowerEnergy w.1 a) →
      w.2 = oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT w.1) := by
  obtain ⟨η,s₀,hη,hs₀,hstrict⟩ := reducedBranch_uniform_strict_split hN hT
  let b : ℝ×(Fin (N+1) → ℝ) := (1,actualPowerMinimizer N T 1)
  let Z : ℝ×(Fin (N+1) → ℝ) → (FreeEndpointIndex N T → ℝ) :=
    fun w => endpointDisplacementsOf N T w.2
  let Y : ℝ×(Fin (N+1) → ℝ) → (OldInteriorIndex N T → ℝ) :=
    fun w => oldCoordinatesOf N T w.2
  have hq : Tendsto (fun w : ℝ×(Fin (N+1) → ℝ) => w.1) (nhds b) (nhds 1) :=
    continuous_fst.continuousAt.tendsto
  have hz : Tendsto Z (nhds b) (nhds 0) := by
    have h := ((continuous_endpointDisplacementsOf N T).comp continuous_snd).continuousAt.tendsto (x := b)
    simpa only [b,Z,Function.comp_apply,endpointDisplacementsOf_at_critical] using h
  have hy : Tendsto Y (nhds b) (nhds (actualOldInteriorCoordinates N T)) :=
    ((continuous_oldCoordinatesOf N T).comp continuous_snd).continuousAt.tendsto
  have huni := ((hq.prodMk_nhds hz).prodMk_nhds hy).eventually
    (actualCoupledAnalyticBranch_eventually_unique hN hT)
  have hfeas := reducedBranchConfiguration_eventually_feasible_of_same_displacement hN hT
  have hfeas1 := (tendsto_const_nhds.prodMk_nhds hz).eventually hfeas
  have hfeas0 := (hq.prodMk_nhds tendsto_const_nhds).eventually hfeas
  have hsimple := (continuous_snd.continuousAt.tendsto (x := b)).eventually
    (original_oldInterior_simple_near_critical hN hT)
  have hsize : ∀ᶠ w : ℝ×(Fin (N+1) → ℝ) in nhds b, ‖Z w‖ ≤ s₀ := by
    have hn := (continuous_norm.tendsto (0 : FreeEndpointIndex N T → ℝ)).comp hz
    exact (hn.eventually (eventually_lt_nhds (by simpa only [norm_zero] using hs₀))).mono
      (fun _ h => le_of_lt h)
  have hsmall := hq.eventually (eventually_lt_nhds (by linarith : (1 : ℝ) < 1+η))
  have hface := hq.eventually (actualCoupledBranch_at_zero_eq_face_eventually hN hT)
  filter_upwards [huni,hfeas1,hfeas0,hsimple,hsize,hsmall,hface] with w huni hfeas1 hfeas0 hsimple hsize hsmall hface
  intro hw1 hx hm
  have hqpos : 0 < w.1 := by linarith
  have hspan := positionalPower_minimizer_full_span hN hqpos hx hm
  have hchart := endpointInteriorConfiguration_of_original hN hT w.2 hspan
  have hstat : coupledOldInteriorStationaryEquation N T ((w.1,Z w),Y w) = 0 := by
    funext k
    have hb := positionalPower_minimizer_simple_interior_balanced_above_one hT hqpos hx hm k.val (hsimple k)
    change powerRightForce w.1 (endpointInteriorConfiguration N T (Z w) (Y w)) k.val-
      powerLeftForce w.1 (endpointInteriorConfiguration N T (Z w) (Y w)) k.val = 0
    rw [hchart]
    linarith
  have hbranch : Y w = actualCoupledAnalyticBranch hN hT (w.1,Z w) := (huni.mp hstat).symm
  have hactual : reducedBranchConfiguration hN hT (w.1,Z w) = w.2 := by
    unfold reducedBranchConfiguration
    rw [← hbranch,hchart]
  have hchartfeas : feasible T (endpointInteriorConfiguration N T (Z w) (Y w)) := by
    rw [hchart]
    exact hx
  have hx1 := hfeas1 (Y w) hchartfeas
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hchart0 : feasible T (endpointInteriorConfiguration N T 0 (actualOldInteriorCoordinates N T)) := by
    rw [endpointInteriorConfiguration_at_zero,oldInteriorFace_at_critical]
    exact hcrit.1
  have hx0 := hfeas0 (actualOldInteriorCoordinates N T) hchart0
  have hzero : Z w = 0 := by
    by_contra hnot
    have hn : 0 < ‖Z w‖ := norm_pos_iff.mpr hnot
    have hqsum : 1+(w.1-1) = w.1 := by ring
    have hsplit := hstrict (w.1-1) (sub_pos.mpr hw1) (by linarith) (Z w)
      (endpointDisplacementsOf_nonnegative hx) hn hsize hx1
      (by rw [hqsum,hactual]; exact hx)
    rw [hqsum,hactual] at hsplit
    exact (not_lt_of_ge (hm _ hx0)) hsplit
  rw [hzero] at hbranch
  rw [hface] at hbranch
  calc
    w.2 = endpointInteriorConfiguration N T (Z w) (Y w) := hchart.symm
    _ = oldInteriorFaceConfiguration N T (actualAnalyticFaceBranch hN hT w.1) := by
      rw [hzero,hbranch,endpointInteriorConfiguration_at_zero]

#print axioms original_minimum_near_critical_eq_face

run_cmd do
  for name in [``original_minimum_near_critical_eq_face] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ABOVE_ONE_LOCAL_MINIMUM_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

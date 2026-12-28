import ExponentialEnergyKernel.AboveOneMixedBridge
import Mathlib.Analysis.Analytic.ChangeOrigin

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology NNReal

/-- Manuscript equation smoothpert on the literal reduced regular energy.
The radius and constant are produced from the actual coupled analytic branch,
uniformly for every original displacement vector, including the empty p=0 case. -/
theorem regularBranchEnergy_uniform_mixed_bound {N : ℕ} (hN : 0 < N)
    {T : ℝ} (hT : 0 < T) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ q : ℝ, 1 ≤ q → q-1 < r →
      ∀ z : FreeEndpointIndex N T → ℝ, ‖z‖ < r →
      |(regularBranchEnergy hN hT (q,z)-regularBranchEnergy hN hT (q,0))-
        (regularBranchEnergy hN hT (1,z)-regularBranchEnergy hN hT (1,0))| ≤
        C*(q-1)*‖z‖ := by
  obtain ⟨K,s,hs,hLip⟩ := regularBranchEnergy_fderiv_local_lipschitz hN hT
  have ha := (regularBranchEnergy_analyticAt hN hT).eventually_analyticAt
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hs ha)
  refine ⟨r,(K : ℝ)+1,hr,by positivity,?_⟩
  intro q hq hqr z hzr
  have hpath : ∀ u ∈ Icc (1 : ℝ) q,
      (u,z) ∈ s ∧ (u,(0 : FreeEndpointIndex N T → ℝ)) ∈ s ∧
      AnalyticAt ℝ (regularBranchEnergy hN hT) (u,z) ∧
      AnalyticAt ℝ (regularBranchEnergy hN hT) (u,0) := by
    intro u hu
    have hu0 : 0 ≤ u-1 := sub_nonneg.mpr hu.1
    have hur : |u-1| < r := by
      rw [abs_of_nonneg hu0]
      linarith [hu.2]
    have huz : (u,z) ∈ Metric.ball ((1 : ℝ),(0 : FreeEndpointIndex N T → ℝ)) r := by
      change dist (u,z) (1,(0 : FreeEndpointIndex N T → ℝ)) < r
      rw [Prod.dist_eq,Real.dist_eq,dist_zero_right]
      exact max_lt hur hzr
    have huzero : (u,(0 : FreeEndpointIndex N T → ℝ)) ∈
        Metric.ball ((1 : ℝ),(0 : FreeEndpointIndex N T → ℝ)) r := by
      change dist (u,(0 : FreeEndpointIndex N T → ℝ)) (1,0) < r
      rw [Prod.dist_eq,Real.dist_eq,dist_self]
      exact max_lt hur hr
    exact ⟨(hball huz).1,(hball huzero).1,(hball huz).2,(hball huzero).2⟩
  have hbound := mixed_increment_bound_from_fderiv_projection hq hLip hpath
  exact hbound.trans (by
    have hnonneg : 0 ≤ (q-1)*‖z‖ := mul_nonneg (sub_nonneg.mpr hq) (norm_nonneg z)
    nlinarith)

#print axioms regularBranchEnergy_uniform_mixed_bound

run_cmd do
  for name in [``regularBranchEnergy_uniform_mixed_bound] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ABOVE_ONE_REGULAR_MIXED_BOUND_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

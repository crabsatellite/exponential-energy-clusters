import ExponentialEnergyKernel.ActualInversePowerVector

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset Set Filter
open scoped Topology

def originalLimitCutSum {N : ℕ} (a : (Fin (N+1) × Fin (N+1)) → ℝ) (r m : ℕ) : ℝ :=
  ∑ p ∈ pairs N, if p.1.val < r ∧ r ≤ p.2.val ∧ p.2.val < m then a p else 0

/-- Actual simultaneous inverse-power limits are actual pair-force limits on the original cluster. -/
theorem actualInversePowerVector_limit_weight {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (ψ : ℕ → ℝ) (hψ : Tendsto ψ atTop (nhdsWithin 1 (Set.Iio 1)))
    (a : (Fin (N+1) × Fin (N+1)) → ℝ)
    (ha : Tendsto (fun n => actualInversePowerVector N T (ψ n)) atTop (nhds a))
    (i j : Fin (N+1)) (hij : i < j) (hj : j.val < criticalMultiplicity N T) :
    Tendsto (fun n => powerPairWeight (ψ n) (actualPairDistance N T (ψ n) i j)) atTop (nhds (a (i,j))) := by
  have hp : i < j ∧ j.val < criticalMultiplicity N T := ⟨hij, hj⟩
  have hD : Tendsto (fun n => (actualPairDistance N T (ψ n) i j)^(ψ n-1)) atTop (nhds (a (i,j))) := by
    have h := (continuous_apply (i,j)).continuousAt.tendsto.comp ha
    simpa only [Function.comp_def, actualInversePowerVector, if_pos hp] using h
  have hi : i.val < criticalMultiplicity N T := lt_trans hij hj
  have hK := (actualCritical_inside_kernel_tendsto_one hN hT i j hi hj).comp hψ
  have h := hD.mul hK
  simpa only [Function.comp_def, powerPairWeight, powerKernel, mul_one] using h

/-- Every actual simultaneous cluster limit consumes the original finite cut equations with true B. -/
theorem actualInversePowerVector_limit_cut {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (ψ : ℕ → ℝ) (hψ : Tendsto ψ atTop (nhdsWithin 1 (Set.Iio 1)))
    (a : (Fin (N+1) × Fin (N+1)) → ℝ)
    (ha : Tendsto (fun n => actualInversePowerVector N T (ψ n)) atTop (nhds a))
    (r : ℕ) (hr : 0 < r) (hrm : r ≤ criticalMultiplicity N T) :
    originalLimitCutSum a r (criticalMultiplicity N T) =
      ((criticalMultiplicity N T-r : ℕ) : ℝ)*criticalExternalForce N T := by
  have hsum : Tendsto (fun n => clusterCutWeight (ψ n) (actualPowerMinimizer N T (ψ n)) r (criticalMultiplicity N T))
      atTop (nhds (originalLimitCutSum a r (criticalMultiplicity N T))) := by
    unfold clusterCutWeight originalLimitCutSum
    apply tendsto_finsetSum
    intro p hp
    by_cases hmask : p.1.val < r ∧ r ≤ p.2.val ∧ p.2.val < criticalMultiplicity N T
    · simp only [if_pos hmask]
      exact actualInversePowerVector_limit_weight hN hT ψ hψ a ha p.1 p.2
        (Finset.mem_filter.mp hp).2 hmask.2.2
    · simp only [if_neg hmask]
      exact tendsto_const_nhds
  have hExt := (actual_clusterExternalWeight_tendsto hN hT r hrm).comp hψ
  have hq := (tendsto_nhdsWithin_iff.mp hψ).1
  have hpos := hq.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))
  have hlt := (tendsto_nhdsWithin_iff.mp hψ).2
  have hEq : (fun n => clusterExternalWeight (ψ n) (actualPowerMinimizer N T (ψ n)) r (criticalMultiplicity N T)) =ᶠ[atTop]
      (fun n => clusterCutWeight (ψ n) (actualPowerMinimizer N T (ψ n)) r (criticalMultiplicity N T)) := by
    filter_upwards [hpos, hlt] with n hq hq1
    exact (actualCritical_cluster_cut hN hT hq hq1 r hr).symm
  exact tendsto_nhds_unique hsum (hExt.congr' hEq)

#print axioms actualInversePowerVector_limit_cut

run_cmd do
  for name in [``actualInversePowerVector_limit_weight, ``actualInversePowerVector_limit_cut] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_LIMIT_CUT_EQUATIONS_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

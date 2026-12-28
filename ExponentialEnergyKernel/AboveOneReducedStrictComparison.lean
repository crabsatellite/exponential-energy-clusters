import ExponentialEnergyKernel.AboveOneClusterCusp
import ExponentialEnergyKernel.AboveOneCuspDominance

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- The source neighborhood choice makes its logarithm dominate the fixed
smooth constant; this produces a radius rather than assuming that choice. -/
theorem cusp_small_neighborhood {c C r : ℝ} (hc : 0 < c) (hC : 0 < C) (hr : 0 < r) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < r ∧ s₀ ≤ (1/2 : ℝ) ∧
      2*C ≤ c*Real.log (1/s₀) := by
  let s₀ : ℝ := min (r/2) (min (1/4) (Real.exp (-(2*C/c))))
  have hs : 0 < s₀ := by dsimp [s₀]; positivity
  have hsr : s₀ < r := (min_le_left _ _).trans_lt (by linarith)
  have hshalf : s₀ ≤ (1/2 : ℝ) := by
    have h := (min_le_right (r/2) (min (1/4) (Real.exp (-(2*C/c))))).trans
      (min_le_left _ _)
    change s₀ ≤ _ at h
    linarith
  have he : s₀ ≤ Real.exp (-(2*C/c)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hlog := Real.log_le_log hs he
  rw [Real.log_exp] at hlog
  have hdiv : 2*C/c ≤ Real.log (1/s₀) := by
    rw [one_div,Real.log_inv]
    linarith
  refine ⟨s₀,hs,hsr,hshalf,?_⟩
  simpa only [mul_comm] using (div_le_iff₀ hc).mp hdiv

/-- The literal source strict split comparison, including threshold equality.
All constants and radii come from the actual R branch and H finite sum. The
feasibility hypotheses are on the original reconstructed configurations. -/
theorem reducedBranch_uniform_strict_split {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∃ η s₀ : ℝ, 0 < η ∧ 0 < s₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < η →
      ∀ z : FreeEndpointIndex N T → ℝ, (∀ k, 0 ≤ z k) → 0 < ‖z‖ → ‖z‖ ≤ s₀ →
      feasible T (reducedBranchConfiguration hN hT (1,z)) →
      feasible T (reducedBranchConfiguration hN hT (1+δ,z)) →
      positionalPowerEnergy (1+δ) (reducedBranchConfiguration hN hT (1+δ,0)) <
        positionalPowerEnergy (1+δ) (reducedBranchConfiguration hN hT (1+δ,z)) := by
  obtain ⟨r,C,hr,hC,hmixed⟩ := regularBranchEnergy_uniform_mixed_bound hN hT
  let c : ℝ := endpointCuspConstant (1/2)
  have hc : 0 < c := endpointCuspConstant_positive _
  obtain ⟨s₀,hs₀,hsr,hshalf,hlog⟩ := cusp_small_neighborhood hc hC hr
  let η : ℝ := min (r/2) (c/(2*C))
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η,s₀,hη,hs₀,?_⟩
  intro δ hδ hδη z hz hs hss hx1 hxq
  have hδr : δ < r := by
    have hle : η ≤ r/2 := min_le_left _ _
    linarith
  have hδsmall : 2*C*δ ≤ c := by
    have hle : η ≤ c/(2*C) := min_le_right _ _
    have hlt : δ < c/(2*C) := hδη.trans_le hle
    have hm := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp hlt
    nlinarith
  have herr := hmixed (1+δ) (by linarith) (by linarith) z (hss.trans_lt hsr)
  have hbase := reducedBranch_critical_energy_gap_nonneg hN hT z hx1
  have hcusp := endpointClusterEnergy_cusp_lower_bound hN hT z
    (actualCoupledAnalyticBranch hN hT (1+δ,z)) hz hxq hδ hs
    (hss.trans hshalf) (by norm_num : (1/2 : ℝ) < 1)
  have hstrict := above_one_cusp_dominates_smooth_error hs hs₀
    (hshalf.trans_lt (by norm_num : (1/2 : ℝ) < 1)) hss hc hC hδ hlog hδsmall
    hbase (by simpa only [add_sub_cancel_left] using herr) hcusp
  have hzero : endpointClusterEnergy (N := N) T (1+δ) 0 = endpointClusterEnergy (N := N) T 1 0 := by
    rw [endpointClusterEnergy_zero (by linarith : 0 < 1+δ),
      endpointClusterEnergy_zero (by norm_num : (0 : ℝ) < 1)]
  rw [reducedBranchConfiguration_energy,reducedBranchConfiguration_energy,hzero]
  linarith

#print axioms reducedBranch_uniform_strict_split

run_cmd do
  for name in [``cusp_small_neighborhood, ``reducedBranch_uniform_strict_split] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ABOVE_ONE_REDUCED_STRICT_COMPARISON_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

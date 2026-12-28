import ExponentialEnergyKernel.AboveOneCusp

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- The cusp lemma is exactly the original pair kernel, with no carrier change. -/
theorem powerKernel_above_one_cusp {d δ d₀ : ℝ}
    (hd : 0 < d) (hd₀ : d ≤ d₀) (hd₀pos : 0 < d₀) (hd₀lt : d₀ < 1)
    (hδ : 0 < δ) :
    powerKernel (1+δ) d-powerKernel 1 d ≥
      Real.exp (-d₀)*min (Real.exp (-1)) (1-Real.exp (-1))*d*
        min (δ*Real.log (1/d)) 1 := by
  unfold powerKernel
  rw [Real.rpow_one]
  exact exponential_power_cusp_lower_bound hd hd₀ hd₀pos hd₀lt hδ

/-- Every pair of distance at most one has a nonnegative q>1 correction. -/
theorem powerKernel_above_one_nonneg {d δ : ℝ}
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hδ : 0 ≤ δ) :
    0 ≤ powerKernel (1+δ) d-powerKernel 1 d := by
  unfold powerKernel
  by_cases hdz : d = 0
  · rw [hdz, Real.zero_rpow (by linarith : (1+δ : ℝ) ≠ 0), Real.zero_rpow (by norm_num : (1 : ℝ) ≠ 0)]
    simp
  · have hdp : 0 < d := lt_of_le_of_ne hd (Ne.symm hdz)
    have hpow : d^(1+δ) ≤ d^(1:ℝ) := by
      exact Real.rpow_le_rpow_of_exponent_ge (x := d) (y := (1+δ : ℝ)) (z := (1 : ℝ)) hdp hd1 (by linarith)
    have hexp : Real.exp (-(d^(1:ℝ))) ≤ Real.exp (-(d^(1+δ))) := by
      apply Real.exp_le_exp.mpr
      linarith
    change 0 ≤ Real.exp (-(d^(1+δ)))-Real.exp (-(d^(1:ℝ)))
    exact sub_nonneg.mpr hexp

#print axioms powerKernel_above_one_cusp
#print axioms powerKernel_above_one_nonneg

run_cmd do
  for name in [``powerKernel_above_one_cusp, ``powerKernel_above_one_nonneg] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ABOVE_ONE_KERNEL_PAIR_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

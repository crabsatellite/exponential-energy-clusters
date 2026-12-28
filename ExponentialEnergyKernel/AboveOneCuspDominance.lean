import ExponentialEnergyKernel.AboveOneCusp

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- The manuscript's threshold-inclusive cusp term dominates an O(delta*s) smooth error. -/
theorem above_one_cusp_dominates_smooth_error {s δ s₀ c C H K E : ℝ}
    (hs : 0 < s) (hs₀ : 0 < s₀) (hslt : s₀ < 1) (hsle : s ≤ s₀)
    (hc : 0 < c) (hC : 0 < C) (hδ : 0 < δ)
    (hlog : 2*C ≤ c*Real.log (1/s₀)) (hδsmall : 2*C*δ ≤ c)
    (hbase : 0 ≤ H)
    (herr : |E| ≤ C*δ*s)
    (hcusp : c*s*min (δ*Real.log (1/s)) 1 ≤ K) :
    0 < H+K+E := by
  have hslt' : s < 1 := lt_of_le_of_lt hsle hslt
  have hlog0 : 0 < Real.log (1/s₀) := Real.log_pos ((one_lt_div hs₀).mpr hslt)
  have hdiv : 1/s₀ ≤ 1/s := by
    apply (div_le_div_iff₀ hs₀ hs).mpr
    nlinarith
  have hlogs : Real.log (1/s₀) ≤ Real.log (1/s) := Real.log_le_log (by positivity) hdiv
  have hlogspos : 0 < Real.log (1/s) := Real.log_pos ((one_lt_div hs).mpr hslt')
  have herr' : -C*δ*s ≤ E ∧ E ≤ C*δ*s := by
    rw [abs_le] at herr
    constructor <;> nlinarith [herr.1, herr.2]
  have hmain : 2*C*δ*s ≤ c*s*min (δ*Real.log (1/s)) 1 := by
    by_cases hb : δ*Real.log (1/s) ≤ 1
    · rw [min_eq_left hb]
      have h1 := mul_le_mul_of_nonneg_right hlog
        (mul_nonneg (le_of_lt hδ) (le_of_lt hs))
      have h2 := mul_le_mul_of_nonneg_left hlogs (le_of_lt hc)
      have h2' := mul_le_mul_of_nonneg_right h2
        (mul_nonneg (le_of_lt hδ) (le_of_lt hs))
      nlinarith
    · rw [min_eq_right (le_of_not_ge hb)]
      nlinarith
  have hK : 2*C*δ*s ≤ K := le_trans hmain hcusp
  have hposprod : 0 < C*δ*s := mul_pos (mul_pos hC hδ) hs
  nlinarith

#print axioms above_one_cusp_dominates_smooth_error

run_cmd do
  for name in [``above_one_cusp_dominates_smooth_error] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ABOVE_ONE_CUSP_DOMINANCE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

import ExponentialEnergyKernel.AboveOneFDerivProjection
import ExponentialEnergyKernel.AboveOneMixedRemainderNorm
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bridge the actual analytic fderiv projection to the literal mixed Mean Value
consumer along a q segment. -/
theorem mixed_increment_bound_from_fderiv_projection
    {F : (ℝ×E) → ℝ} {K : ℝ≥0} {s : Set (ℝ×E)} {q : ℝ} {z : E}
    (hq : 1 ≤ q) (hLip : LipschitzOnWith K (fderiv ℝ F) s)
    (hpath : ∀ u ∈ Set.Icc 1 q,
      (u,z) ∈ s ∧ (u,0) ∈ s ∧
      AnalyticAt ℝ F (u,z) ∧ AnalyticAt ℝ F (u,0)) :
    |(F (q,z)-F (q,0))-(F (1,z)-F (1,0))| ≤ (K : ℝ)*(q-1)*‖z‖ := by
  apply mixed_increment_bound_of_deriv_lipschitz_norm
    (F := fun u z => F (u,z))
    (D := fun u z => (fderiv ℝ F (u,z)) (1,0)) hq K.coe_nonneg
  · intro u hu
    have hp := hpath u hu
    have hFz := (hp.2.2.1.contDiffAt (n := 1)).differentiableAt_one.hasFDerivAt
    have hF0 := (hp.2.2.2.contDiffAt (n := 1)).differentiableAt_one.hasFDerivAt
    have hlz : HasDerivAt (fun t : ℝ => (t,z)) (1,0) u := by
      simpa only [one_mul, zero_mul, add_zero] using
        (hasDerivAt_id u).prodMk (hasDerivAt_const (c := z) (x := u))
    have hl0 : HasDerivAt (fun t : ℝ => (t,(0 : E))) (1,(0 : E)) u := by
      simpa only [one_mul, zero_mul, add_zero] using
        (hasDerivAt_id u).prodMk (hasDerivAt_const (c := (0 : E)) (x := u))
    have hz := hFz.comp_hasDerivAt u hlz
    have h0 := hF0.comp_hasDerivAt u hl0
    have hz' : HasDerivWithinAt (fun t : ℝ => F (t,z))
        ((fderiv ℝ F (u,z)) (1,0)) (Set.Icc 1 q) u := by
      simpa only [Function.comp_apply] using hz.hasDerivWithinAt
    have h0' : HasDerivWithinAt (fun t : ℝ => F (t,0))
        ((fderiv ℝ F (u,0)) (1,0)) (Set.Icc 1 q) u := by
      simpa only [Function.comp_apply] using h0.hasDerivWithinAt
    exact hz'.sub h0'
  · intro u hu
    exact fderiv_q_projection_lipschitz hLip (hpath u (Ico_subset_Icc_self hu)).1
      (hpath u (Ico_subset_Icc_self hu)).2.1

#print axioms mixed_increment_bound_from_fderiv_projection

run_cmd do
  for name in [``mixed_increment_bound_from_fderiv_projection] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ABOVE_ONE_MIXED_BRIDGE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

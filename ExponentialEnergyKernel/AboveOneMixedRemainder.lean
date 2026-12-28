import ExponentialEnergyKernel.AboveOneRegularAnalytic
import Mathlib.Analysis.Calculus.MeanValue

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Exact mixed-remainder consumer used by the manuscript's regular energy:
if the q-derivative variation in the displacement variable is bounded by
C*|z|, the q/z mixed increment is bounded by C*(q-1)|z|. -/
theorem mixed_increment_bound_of_deriv_lipschitz {F D : ℝ → ℝ → ℝ}
    {q z C : ℝ} (hq : 1 ≤ q) (hC : 0 ≤ C)
    (hderiv : ∀ u ∈ Set.Icc 1 q,
      HasDerivWithinAt (fun t : ℝ => F t z-F t 0)
        (D u z-D u 0) (Set.Icc 1 q) u)
    (hbound : ∀ u ∈ Set.Ico 1 q,
      |D u z-D u 0| ≤ C*|z|) :
    |(F q z-F q 0)-(F 1 z-F 1 0)| ≤ C*(q-1)*|z| := by
  have hdiff := norm_image_sub_le_of_norm_deriv_le_segment' hderiv
    (fun u hu => by
      simpa only [Real.norm_eq_abs] using hbound u hu)
    q (right_mem_Icc.mpr hq)
  rw [show C * (abs z) * (q-1) = C*(q-1)*(abs z) by ring] at hdiff
  simpa only [Real.norm_eq_abs, sub_sub, one_mul] using hdiff

#print axioms mixed_increment_bound_of_deriv_lipschitz

run_cmd do
  for name in [``mixed_increment_bound_of_deriv_lipschitz] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ABOVE_ONE_MIXED_REMAINDER_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

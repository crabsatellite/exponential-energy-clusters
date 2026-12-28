import ExponentialEnergyKernel.AnalyticBranchExternalForce
import ExponentialEnergyKernel.SourceAnalyticPrefactor

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- The source scale uses the actual original analytic B(q) and original source level j. -/
def analyticBranchLevelScale {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) (j : Fin (N+1)) (q : ℝ) : ℝ :=
  ((criticalMultiplicity N T : ℝ)*analyticBranchExternalForce hN hT q/
    (((j.val+1 : ℕ) : ℝ)*(j.val : ℝ)))^(-1/(1-q))

def criticalLevelScale {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) (j : Fin (N+1)) (q : ℝ) : ℝ :=
  (criticalLambda hN hT/(((j.val+1 : ℕ) : ℝ)*(j.val : ℝ)))^(-1/(1-q))

/-- Actual source analytic-base scale ratio has the common prefactor at every original level. -/
theorem analyticBranchLevelScale_ratio_tendsto {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (j : Fin (N+1)) (hj : 0 < j) :
    Tendsto (fun q : ℝ => analyticBranchLevelScale hN hT j q/criticalLevelScale hN hT j q)
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (Real.exp (deriv (analyticBranchExternalForce hN hT) 1/analyticBranchExternalForce hN hT 1))) := by
  have hB := (analyticBranchExternalForce_analyticAt hN hT).differentiableAt.hasDerivAt
  have hm : (0 : ℝ) < (criticalMultiplicity N T : ℝ) := by exact_mod_cast (criticalMultiplicity_bounds hN hT).1
  have hjpos : 0 < j.val := hj
  have hjreal : (0 : ℝ) < (j.val : ℝ) := by exact_mod_cast hjpos
  have hC : 0 < (criticalMultiplicity N T : ℝ)/(((j.val+1 : ℕ) : ℝ)*(j.val : ℝ)) :=
    div_pos hm (mul_pos (by positivity) hjreal)
  have h := source_analytic_branch_scale_ratio_tendsto hB
    (analyticBranchExternalForce_positive_at_one hN hT) hC
  have hfun : (fun q : ℝ => analyticBranchLevelScale hN hT j q/criticalLevelScale hN hT j q) =
      fun q : ℝ =>
        (((criticalMultiplicity N T : ℝ)/(((j.val+1 : ℕ) : ℝ)*(j.val : ℝ)))*analyticBranchExternalForce hN hT q)^(-1/(1-q))/
        (((criticalMultiplicity N T : ℝ)/(((j.val+1 : ℕ) : ℝ)*(j.val : ℝ)))*analyticBranchExternalForce hN hT 1)^(-1/(1-q)) := by
    funext q
    unfold analyticBranchLevelScale criticalLevelScale
    rw [criticalLambda_eq_m_mul_B hN hT, analyticBranchExternalForce_at_one hN hT]
    congr 2 <;> ring
  rw [hfun]
  exact h

#print axioms analyticBranchLevelScale_ratio_tendsto

run_cmd do
  for name in [``analyticBranchLevelScale_ratio_tendsto] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_ANALYTIC_BRANCH_SCALE_PREFACTOR_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

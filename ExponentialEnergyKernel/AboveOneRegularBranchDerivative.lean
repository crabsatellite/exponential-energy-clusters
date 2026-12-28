import ExponentialEnergyKernel.AboveOneRegularAnalytic
import ExponentialEnergyKernel.ActualCoupledAnalyticBranch
import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff NNReal

def regularBranchEnergy {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (u : ℝ×(FreeEndpointIndex N T → ℝ)) : ℝ :=
  regularPairEnergy T (u,actualCoupledAnalyticBranch hN hT u)

theorem regularBranchEnergy_analyticAt {N : ℕ} (hN : 0 < N)
    {T : ℝ} (hT : 0 < T) :
    AnalyticAt ℝ (regularBranchEnergy hN hT)
      ((1 : ℝ),0) := by
  let u₀ : ℝ×(FreeEndpointIndex N T → ℝ) := ((1 : ℝ),0)
  let w₀ : (ℝ×(FreeEndpointIndex N T → ℝ))×(OldInteriorIndex N T → ℝ) :=
    (u₀,actualOldInteriorCoordinates N T)
  have hreg := regularPairEnergy_analyticAt hN hT
  have hbranch := actualCoupledAnalyticBranch_analyticAt hN hT
  have hmap : AnalyticAt ℝ
      (fun u : ℝ×(FreeEndpointIndex N T → ℝ) =>
        (u,actualCoupledAnalyticBranch hN hT u)) u₀ :=
    analyticAt_id.prod hbranch
  have heq : (fun u : ℝ×(FreeEndpointIndex N T → ℝ) =>
      (u,actualCoupledAnalyticBranch hN hT u)) u₀ = w₀ := by
    dsimp [u₀,w₀]
    rw [actualCoupledAnalyticBranch_at_base hN hT]
  exact hreg.comp_of_eq hmap heq

/-- The regular branch has a locally Lipschitz first derivative, the concrete
analytic input needed for the mixed q/displacement remainder. -/
theorem regularBranchEnergy_fderiv_local_lipschitz {N : ℕ} (hN : 0 < N)
    {T : ℝ} (hT : 0 < T) :
    ∃ K : ℝ≥0, ∃ s : Set (ℝ×(FreeEndpointIndex N T → ℝ)),
      s ∈ nhds ((1 : ℝ),0) ∧
      LipschitzOnWith K (fderiv ℝ (regularBranchEnergy hN hT)) s := by
  have hc2 : ContDiffAt ℝ 2 (regularBranchEnergy hN hT) ((1 : ℝ),0) :=
    (regularBranchEnergy_analyticAt hN hT).contDiffAt
  have hcf : ContDiffAt ℝ 1 (fderiv ℝ (regularBranchEnergy hN hT)) ((1 : ℝ),0) :=
    hc2.fderiv_right (by norm_num)
  exact hcf.exists_lipschitzOnWith

#print axioms regularBranchEnergy_fderiv_local_lipschitz

run_cmd do
  for name in [``regularBranchEnergy_analyticAt,
      ``regularBranchEnergy_fderiv_local_lipschitz] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ABOVE_ONE_REGULAR_BRANCH_DERIVATIVE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

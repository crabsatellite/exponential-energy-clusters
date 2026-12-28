import ExponentialEnergyKernel.CoupledStationaryJacobian
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff NNReal

theorem actualCoupledStationaryEquation_contDiffAt_omega {N : ℕ} {T : ℝ} (hT : 0 < T) :
    ContDiffAt ℝ ω (coupledOldInteriorStationaryEquation N T) (((1 : ℝ),0),actualOldInteriorCoordinates N T) :=
  (actualCoupledStationaryEquation_analyticAt hT).contDiffAt

/-- Actual source implicit old-interior branch as q and its original endpoint displacements vary. -/
def actualCoupledAnalyticBranch {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    (ℝ×(FreeEndpointIndex N T → ℝ)) → (OldInteriorIndex N T → ℝ) :=
  (actualCoupledStationaryEquation_contDiffAt_omega hT).implicitFunction (by simp)
    (actualCoupledStationaryJacobian_isInvertible hN hT)

theorem actualCoupledAnalyticBranch_at_base {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    actualCoupledAnalyticBranch hN hT (1,0) = actualOldInteriorCoordinates N T :=
  (actualCoupledStationaryEquation_contDiffAt_omega hT).implicitFunction_apply_self (by simp)
    (actualCoupledStationaryJacobian_isInvertible hN hT)

theorem actualCoupledAnalyticBranch_analyticAt {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    AnalyticAt ℝ (actualCoupledAnalyticBranch hN hT) (1,0) := by
  exact ((actualCoupledStationaryEquation_contDiffAt_omega hT).contDiffAt_implicitFunction
    (by simp) (actualCoupledStationaryJacobian_isInvertible hN hT)).analyticAt

theorem actualCoupledAnalyticBranch_eventually_stationary {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ u : ℝ×(FreeEndpointIndex N T → ℝ) in nhds (1,0),
      coupledOldInteriorStationaryEquation N T (u,actualCoupledAnalyticBranch hN hT u) = 0 := by
  have h := (actualCoupledStationaryEquation_contDiffAt_omega hT).eventually_apply_implicitFunction
    (by simp) (actualCoupledStationaryJacobian_isInvertible hN hT)
  rwa [coupledStationaryEquation_critical_zero hT] at h

theorem actualCoupledAnalyticBranch_eventually_unique {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ w : (ℝ×(FreeEndpointIndex N T → ℝ))×(OldInteriorIndex N T → ℝ)
      in nhds (((1 : ℝ),0),actualOldInteriorCoordinates N T),
      coupledOldInteriorStationaryEquation N T w = 0 ↔ actualCoupledAnalyticBranch hN hT w.1 = w.2 := by
  have h := (actualCoupledStationaryEquation_contDiffAt_omega hT).eventually_apply_eq_iff_implicitFunction
    (by simp) (actualCoupledStationaryJacobian_isInvertible hN hT)
  rwa [coupledStationaryEquation_critical_zero hT] at h

/-- The actual source branch has a bounded local sensitivity in its actual q/displacement parameters. -/
theorem actualCoupledAnalyticBranch_local_lipschitz {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∃ K : ℝ≥0, ∃ s : Set (ℝ×(FreeEndpointIndex N T → ℝ)), s ∈ nhds (1,0) ∧
      LipschitzOnWith K (actualCoupledAnalyticBranch hN hT) s := by
  have hC : ContDiffAt ℝ 1 (actualCoupledAnalyticBranch hN hT) (1,0) :=
    (actualCoupledAnalyticBranch_analyticAt hN hT).contDiffAt
  exact hC.exists_lipschitzOnWith

#print axioms actualCoupledAnalyticBranch_local_lipschitz

run_cmd do
  for name in [``actualCoupledStationaryEquation_contDiffAt_omega, ``actualCoupledAnalyticBranch_at_base,
      ``actualCoupledAnalyticBranch_analyticAt, ``actualCoupledAnalyticBranch_eventually_stationary,
      ``actualCoupledAnalyticBranch_eventually_unique, ``actualCoupledAnalyticBranch_local_lipschitz] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_COUPLED_ANALYTIC_BRANCH_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

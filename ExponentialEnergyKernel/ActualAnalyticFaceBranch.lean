import ExponentialEnergyKernel.FaceStationaryJacobian
import ExponentialEnergyKernel.FaceHessianInvertible
import Mathlib.Analysis.Calculus.ImplicitContDiff

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology ContDiff

theorem actualOldInteriorStationaryJacobian_isInvertible {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ((fderiv ℝ (oldInteriorStationaryEquation N T) (1, actualOldInteriorCoordinates N T)).comp
      (ContinuousLinearMap.inr ℝ ℝ (OldInteriorIndex N T → ℝ))).IsInvertible := by
  rw [actualOldInteriorStationaryJacobian_eq hT]
  exact oldInteriorHessianOperator_isInvertible hN hT

theorem actualOldInteriorStationaryEquation_contDiffAt_omega {N : ℕ} {T : ℝ} (hT : 0 < T) :
    ContDiffAt ℝ ω (oldInteriorStationaryEquation N T) (1, actualOldInteriorCoordinates N T) :=
  (actualOldInteriorStationaryEquation_analyticAt hT).contDiffAt

/-- Actual source analytic stationary branch on the same fixed endpoint face; no branch premise is assumed. -/
def actualAnalyticFaceBranch {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ℝ → (OldInteriorIndex N T → ℝ) :=
  (actualOldInteriorStationaryEquation_contDiffAt_omega hT).implicitFunction (by simp)
    (actualOldInteriorStationaryJacobian_isInvertible hN hT)

theorem actualAnalyticFaceBranch_at_one {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    actualAnalyticFaceBranch hN hT 1 = actualOldInteriorCoordinates N T :=
  (actualOldInteriorStationaryEquation_contDiffAt_omega hT).implicitFunction_apply_self (by simp)
    (actualOldInteriorStationaryJacobian_isInvertible hN hT)

/-- Actual source branch analyticity, not merely smoothness of an unspecified solution. -/
theorem actualAnalyticFaceBranch_analyticAt {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    AnalyticAt ℝ (actualAnalyticFaceBranch hN hT) 1 := by
  exact ((actualOldInteriorStationaryEquation_contDiffAt_omega hT).contDiffAt_implicitFunction
    (by simp) (actualOldInteriorStationaryJacobian_isInvertible hN hT)).analyticAt

theorem actualAnalyticFaceBranch_eventually_stationary {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ q : ℝ in nhds 1, oldInteriorStationaryEquation N T (q,actualAnalyticFaceBranch hN hT q) = 0 := by
  have h := (actualOldInteriorStationaryEquation_contDiffAt_omega hT).eventually_apply_implicitFunction
    (by simp) (actualOldInteriorStationaryJacobian_isInvertible hN hT)
  rwa [actualOldInteriorStationaryEquation_zero hT] at h

/-- Source stationary branch uniqueness is local on the actual original face. -/
theorem actualAnalyticFaceBranch_eventually_unique {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ z : ℝ×(OldInteriorIndex N T → ℝ) in nhds (1,actualOldInteriorCoordinates N T),
      oldInteriorStationaryEquation N T z = 0 ↔ actualAnalyticFaceBranch hN hT z.1 = z.2 := by
  have h := (actualOldInteriorStationaryEquation_contDiffAt_omega hT).eventually_apply_eq_iff_implicitFunction
    (by simp) (actualOldInteriorStationaryJacobian_isInvertible hN hT)
  rwa [actualOldInteriorStationaryEquation_zero hT] at h

theorem actualAnalyticFaceBranch_tendsto_at_one {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    Tendsto (actualAnalyticFaceBranch hN hT) (nhds 1) (nhds (actualOldInteriorCoordinates N T)) := by
  have h := (actualAnalyticFaceBranch_analyticAt hN hT).continuousAt.tendsto
  rwa [actualAnalyticFaceBranch_at_one hN hT] at h

#print axioms actualAnalyticFaceBranch_analyticAt
#print axioms actualAnalyticFaceBranch_eventually_unique

run_cmd do
  for name in [``actualOldInteriorStationaryJacobian_isInvertible,
      ``actualOldInteriorStationaryEquation_contDiffAt_omega, ``actualAnalyticFaceBranch_at_one,
      ``actualAnalyticFaceBranch_analyticAt, ``actualAnalyticFaceBranch_eventually_stationary,
      ``actualAnalyticFaceBranch_eventually_unique, ``actualAnalyticFaceBranch_tendsto_at_one] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_ANALYTIC_FACE_BRANCH_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

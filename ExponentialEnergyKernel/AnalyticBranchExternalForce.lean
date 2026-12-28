import ExponentialEnergyKernel.ActualAnalyticFaceBranch
import ExponentialEnergyKernel.CriticalFaceExternalForce

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Finset Filter
open scoped Topology

/-- Literal source analytic-face B(q), with common q factor removed and its empty sum retained. -/
def analyticBranchExternalForce {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) (q : ℝ) : ℝ :=
  (criticalMultiplicity N T : ℝ)*powerPairWeight q T+
    ∑ k : OldInteriorIndex N T, powerPairWeight q (actualAnalyticFaceBranch hN hT q k)

theorem analyticBranchExternalForce_at_one {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    analyticBranchExternalForce hN hT 1 = criticalExternalForce N T := by
  unfold analyticBranchExternalForce
  rw [actualAnalyticFaceBranch_at_one hN hT, criticalExternalForce_eq_old_face_sum hN hT]
  simp only [powerPairWeight, sub_self, Real.rpow_zero, Real.rpow_one, one_mul]

theorem analyticBranch_coordinate_analyticAt {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (k : OldInteriorIndex N T) : AnalyticAt ℝ (fun q : ℝ => actualAnalyticFaceBranch hN hT q k) 1 :=
  (analyticAt_pi_iff.mp (actualAnalyticFaceBranch_analyticAt hN hT)) k

/-- The actual B(q) is analytic, consuming the constructed actual branch and every true positive argument. -/
theorem analyticBranchExternalForce_analyticAt {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    AnalyticAt ℝ (analyticBranchExternalForce hN hT) 1 := by
  have hterm : AnalyticAt ℝ (fun q : ℝ => powerPairWeight q T) 1 := by
    have harg : AnalyticAt ℝ (fun q : ℝ => (q,T)) 1 := analyticAt_id.prod analyticAt_const
    exact (powerPairWeight_analyticAt_positive (q := (1 : ℝ)) hT).comp_of_eq harg rfl
  have hsum : AnalyticAt ℝ (fun q : ℝ => ∑ k : OldInteriorIndex N T,
      powerPairWeight q (actualAnalyticFaceBranch hN hT q k)) 1 := by
    apply Finset.analyticAt_fun_sum
    intro k _
    have hk := analyticBranch_coordinate_analyticAt hN hT k
    have harg : AnalyticAt ℝ (fun q : ℝ => (q,actualAnalyticFaceBranch hN hT q k)) 1 := analyticAt_id.prod hk
    have he : actualAnalyticFaceBranch hN hT 1 k = actualOldInteriorCoordinates N T k := by rw [actualAnalyticFaceBranch_at_one hN hT]
    have hp : 0 < actualOldInteriorCoordinates N T k := k.property.1
    apply (powerPairWeight_analyticAt_positive (q := (1 : ℝ)) hp).comp_of_eq harg
    exact Prod.ext rfl he
  exact (analyticAt_const.mul hterm).add hsum

theorem analyticBranchExternalForce_positive_at_one {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    0 < analyticBranchExternalForce hN hT 1 := by
  rw [analyticBranchExternalForce_at_one hN hT]
  exact criticalExternalForce_positive hN hT

theorem analyticBranchExternalForce_eventually_positive {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ q : ℝ in nhds 1, 0 < analyticBranchExternalForce hN hT q :=
  (analyticBranchExternalForce_analyticAt hN hT).continuousAt.tendsto.eventually
    (eventually_gt_nhds (analyticBranchExternalForce_positive_at_one hN hT))

#print axioms analyticBranchExternalForce_analyticAt

run_cmd do
  for name in [``analyticBranchExternalForce_at_one, ``analyticBranch_coordinate_analyticAt,
      ``analyticBranchExternalForce_analyticAt, ``analyticBranchExternalForce_positive_at_one,
      ``analyticBranchExternalForce_eventually_positive] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_ANALYTIC_BRANCH_EXTERNAL_FORCE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

import ExponentialEnergyKernel.CriticalLengthCoefficient
import ExponentialEnergyKernel.ActualCoupledAnalyticBranch

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Original critical reduction moves only x_m and its reflected partner by the same displacement a. -/
def criticalReducedEndpointDisplacements {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (a : ℝ) (i : FreeEndpointIndex N T) : ℝ :=
  if i.val = criticalOuterIndex hN hT ∨ i.val = (criticalOuterIndex hN hT).rev then a else 0

def actualCriticalReducedOldCoordinates {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (a : ℝ) : OldInteriorIndex N T → ℝ :=
  actualCoupledAnalyticBranch hN hT (1,criticalReducedEndpointDisplacements hN hT a)

theorem criticalReducedEndpointDisplacements_zero {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    criticalReducedEndpointDisplacements hN hT 0 = 0 := by
  funext i
  unfold criticalReducedEndpointDisplacements
  split_ifs <;> rfl

theorem criticalReducedEndpointDisplacements_analyticAt {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    AnalyticAt ℝ (criticalReducedEndpointDisplacements hN hT) 0 := by
  apply analyticAt_pi_iff.mpr
  intro i
  by_cases hi : i.val = criticalOuterIndex hN hT ∨ i.val = (criticalOuterIndex hN hT).rev
  · have hId : AnalyticAt ℝ (fun a : ℝ => a) 0 := analyticAt_id
    simpa only [criticalReducedEndpointDisplacements,if_pos hi] using hId
  · have hConst : AnalyticAt ℝ (fun _a : ℝ => (0 : ℝ)) 0 := analyticAt_const
    simpa only [criticalReducedEndpointDisplacements,if_neg hi] using hConst

/-- The actual original reduced q=1 old-interior branch is analytic in a, with its p=0 space retained. -/
theorem actualCriticalReducedOldCoordinates_analyticAt {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    AnalyticAt ℝ (actualCriticalReducedOldCoordinates hN hT) 0 := by
  have hmap : AnalyticAt ℝ (fun a : ℝ => ((1 : ℝ),criticalReducedEndpointDisplacements hN hT a)) 0 :=
    analyticAt_const.prod (criticalReducedEndpointDisplacements_analyticAt hN hT)
  exact (actualCoupledAnalyticBranch_analyticAt hN hT).comp_of_eq hmap
    (by rw [criticalReducedEndpointDisplacements_zero])

theorem actualCriticalReducedOldCoordinates_at_zero {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    actualCriticalReducedOldCoordinates hN hT 0 = actualOldInteriorCoordinates N T := by
  unfold actualCriticalReducedOldCoordinates
  rw [criticalReducedEndpointDisplacements_zero,actualCoupledAnalyticBranch_at_base hN hT]

/-- The reduced original old-interior equations are genuinely stationary near a=0. -/
theorem actualCriticalReducedOldCoordinates_eventually_stationary {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ a : ℝ in nhds 0, coupledOldInteriorStationaryEquation N T
      ((1,criticalReducedEndpointDisplacements hN hT a),actualCriticalReducedOldCoordinates hN hT a) = 0 := by
  have hmap : AnalyticAt ℝ (fun a : ℝ => ((1 : ℝ),criticalReducedEndpointDisplacements hN hT a)) 0 :=
    analyticAt_const.prod (criticalReducedEndpointDisplacements_analyticAt hN hT)
  have hlim := hmap.continuousAt.tendsto
  rw [criticalReducedEndpointDisplacements_zero] at hlim
  exact hlim.eventually (actualCoupledAnalyticBranch_eventually_stationary hN hT)

/-- Local uniqueness of the literal q=1 reduced old-interior stationary branch. -/
theorem actualCriticalReducedOldCoordinates_eventually_unique {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ w : ℝ×(OldInteriorIndex N T → ℝ) in nhds (0,actualOldInteriorCoordinates N T),
      coupledOldInteriorStationaryEquation N T ((1,criticalReducedEndpointDisplacements hN hT w.1),w.2) = 0 ↔
        actualCriticalReducedOldCoordinates hN hT w.1 = w.2 := by
  have hZ : AnalyticAt ℝ (fun w : ℝ×(OldInteriorIndex N T → ℝ) =>
      criticalReducedEndpointDisplacements hN hT w.1) (0,actualOldInteriorCoordinates N T) :=
    (criticalReducedEndpointDisplacements_analyticAt hN hT).comp_of_eq
      (analyticAt_fst (p := ((0 : ℝ),actualOldInteriorCoordinates N T))) rfl
  have hmap : AnalyticAt ℝ (fun w : ℝ×(OldInteriorIndex N T → ℝ) =>
      (((1 : ℝ),criticalReducedEndpointDisplacements hN hT w.1),w.2)) (0,actualOldInteriorCoordinates N T) :=
    (analyticAt_const.prod hZ).prod analyticAt_snd
  have hlim := hmap.continuousAt.tendsto
  rw [criticalReducedEndpointDisplacements_zero] at hlim
  exact hlim.eventually (actualCoupledAnalyticBranch_eventually_unique hN hT)

#print axioms actualCriticalReducedOldCoordinates_analyticAt

run_cmd do
  for name in [``criticalReducedEndpointDisplacements_zero, ``criticalReducedEndpointDisplacements_analyticAt,
      ``actualCriticalReducedOldCoordinates_analyticAt, ``actualCriticalReducedOldCoordinates_at_zero,
      ``actualCriticalReducedOldCoordinates_eventually_stationary, ``actualCriticalReducedOldCoordinates_eventually_unique] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_REDUCED_BRANCH_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

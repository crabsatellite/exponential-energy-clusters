import ExponentialEnergyKernel.ActualCriticalReducedForceDerivative
import ExponentialEnergyKernel.SourceReducedResidualDifferential

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology

/-- Literal original reduced outer right force minus left force, not an assumed scalar residual. -/
def actualCriticalReducedResidual {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) (a : ℝ) : ℝ :=
  rightForce (actualCriticalReducedConfiguration hN hT a) (criticalOuterIndex hN hT)-
    leftForce (actualCriticalReducedConfiguration hN hT a) (criticalOuterIndex hN hT)

/-- Literal source D with n=N+1 and actual original m. -/
def criticalResidualSlope (N : ℕ) (T : ℝ) : ℝ :=
  ((criticalMultiplicity N T : ℝ)-1)*(2*(criticalMultiplicity N T : ℝ)-1)*(((N+1 : ℕ) : ℝ)+1)/
    ((criticalMultiplicity N T : ℝ)*(((N+1 : ℕ) : ℝ)-1))

theorem criticalResidualSlope_positive {N : ℕ} (hN : 0 < N) {T : ℝ} (hm : 2 ≤ criticalMultiplicity N T) :
    0 < criticalResidualSlope N T := by
  have hmreal : (2 : ℝ) ≤ (criticalMultiplicity N T : ℝ) := by exact_mod_cast hm
  have hnreal : (2 : ℝ) ≤ ((N+1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ N+1 by omega)
  unfold criticalResidualSlope
  exact div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
    (mul_pos (by linarith) (by linarith))

theorem actualCriticalReducedResidual_analyticAt {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    AnalyticAt ℝ (actualCriticalReducedResidual hN hT) 0 := by
  classical
  have hcoords := analyticAt_pi_iff.mp (actualCriticalReducedConfiguration_analyticAt hN hT)
  have hL : AnalyticAt ℝ (fun a : ℝ => leftForce (actualCriticalReducedConfiguration hN hT a) (criticalOuterIndex hN hT)) 0 := by
    unfold leftForce
    apply Finset.analyticAt_fun_sum
    intro k _
    by_cases hk : k < criticalOuterIndex hN hT
    · simp only [if_pos hk]
      exact analyticAt_rexp.comp ((hcoords k).sub (hcoords (criticalOuterIndex hN hT)))
    · simp only [if_neg hk]
      exact analyticAt_const
  have hR : AnalyticAt ℝ (fun a : ℝ => rightForce (actualCriticalReducedConfiguration hN hT a) (criticalOuterIndex hN hT)) 0 := by
    unfold rightForce
    apply Finset.analyticAt_fun_sum
    intro k _
    by_cases hk : criticalOuterIndex hN hT < k
    · simp only [if_pos hk]
      exact analyticAt_rexp.comp ((hcoords (criticalOuterIndex hN hT)).sub (hcoords k))
    · simp only [if_neg hk]
      exact analyticAt_const
  exact hR.sub hL

theorem actualCriticalReducedResidual_zero_of_interior {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T)
    (hex : ∃ k : Fin (N+1), 0 < actualPowerMinimizer N T 1 k ∧ actualPowerMinimizer N T 1 k < T) :
    actualCriticalReducedResidual hN hT 0 = 0 := by
  have hEq : actualCriticalReducedResidual hN hT =ᶠ[nhds 0] (fun a : ℝ =>
      (actualCriticalReducedCommonForce hN hT a*(actualCriticalReducedCommonForce hN hT a+1)-
        criticalReducedEndpointWeight N T a*(criticalReducedEndpointWeight N T a+1))/(criticalReducedEndpointWeight N T a+1)) :=
    actualCriticalReduced_outer_residual_eventually hN hT hm hex
  have hzero := Filter.EventuallyEq.eq_of_nhds hEq
  simpa only [actualCriticalReducedCommonForce_at_zero hN hT hm hlength hex,
    criticalReducedEndpointWeight_at_zero,sub_self,zero_div] using hzero

/-- The actual original reduced residual has the displayed derivative D for every p>=1, including p=1. -/
theorem actualCriticalReducedResidual_hasDerivAt_of_interior {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T)
    (hex : ∃ k : Fin (N+1), 0 < actualPowerMinimizer N T 1 k ∧ actualPowerMinimizer N T 1 k < T) :
    HasDerivAt (actualCriticalReducedResidual hN hT) (criticalResidualSlope N T) 0 := by
  have hmreal : (2 : ℝ) ≤ (criticalMultiplicity N T : ℝ) := by exact_mod_cast hm
  have hr : 0 < (criticalMultiplicity N T : ℝ)-1 := by linarith
  have hEq : actualCriticalReducedResidual hN hT =ᶠ[nhds 0] (fun a : ℝ =>
      (actualCriticalReducedCommonForce hN hT a*(actualCriticalReducedCommonForce hN hT a+1)-
        criticalReducedEndpointWeight N T a*(criticalReducedEndpointWeight N T a+1))/(criticalReducedEndpointWeight N T a+1)) :=
    actualCriticalReduced_outer_residual_eventually hN hT hm hex
  have hformula := source_reduced_residual_derivative hr (criticalReducedEndpointWeight_at_zero N T)
    (actualCriticalReducedCommonForce_at_zero hN hT hm hlength hex) (criticalReducedEndpointWeight_hasDerivAt_zero N T)
    (actualCriticalReducedCommonForce_hasDerivAt_zero hN hT hm hlength hex)
  have hactual := hformula.congr_of_eventuallyEq hEq
  convert hactual using 1
  unfold criticalResidualSlope
  have hmne : (criticalMultiplicity N T : ℝ) ≠ 0 := by linarith
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hnne : ((N+1 : ℕ) : ℝ)-1 ≠ 0 := by simp only [Nat.cast_add,Nat.cast_one]; linarith
  simp only [sub_add_cancel]
  field_simp [hmne,hnne]
  <;> ring

#print axioms actualCriticalReducedResidual_hasDerivAt_of_interior

run_cmd do
  for name in [``criticalResidualSlope_positive, ``actualCriticalReducedResidual_analyticAt,
      ``actualCriticalReducedResidual_zero_of_interior, ``actualCriticalReducedResidual_hasDerivAt_of_interior] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_REDUCED_RESIDUAL_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

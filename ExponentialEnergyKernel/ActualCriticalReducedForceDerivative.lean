import ExponentialEnergyKernel.ActualCriticalReducedLength
import ExponentialEnergyKernel.SourceReducedLengthDifferential

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

theorem criticalReducedEndpointWeight_at_zero (N : ℕ) (T : ℝ) :
    criticalReducedEndpointWeight N T 0 = (criticalMultiplicity N T : ℝ)-1 := by
  simp only [criticalReducedEndpointWeight,neg_zero,Real.exp_zero,mul_one]

theorem criticalReducedEndpointWeight_hasDerivAt_zero (N : ℕ) (T : ℝ) :
    HasDerivAt (criticalReducedEndpointWeight N T) (-((criticalMultiplicity N T : ℝ)-1)) 0 := by
  have hExp : HasDerivAt (fun a : ℝ => Real.exp (-a)) (-1) 0 := by
    simpa only [id_eq,Pi.neg_apply,neg_zero,Real.exp_zero,mul_one,one_mul] using (hasDerivAt_id (0 : ℝ)).neg.exp
  simpa only [criticalReducedEndpointWeight,mul_neg,mul_one] using hExp.const_mul ((criticalMultiplicity N T : ℝ)-1)

/-- Original reduced length gives actual v'(0)=2r/(n-1), including the source singleton old-interior branch. -/
theorem actualCriticalReducedCommonForce_derivative_at_zero {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T)
    (hex : ∃ k : Fin (N+1), 0 < actualPowerMinimizer N T 1 k ∧ actualPowerMinimizer N T 1 k < T) :
    deriv (actualCriticalReducedCommonForce hN hT) 0 =
      2*((criticalMultiplicity N T : ℝ)-1)/(((N+1 : ℕ) : ℝ)-1) := by
  have hmreal : (2 : ℝ) ≤ (criticalMultiplicity N T : ℝ) := by exact_mod_cast hm
  have hr : 0 < (criticalMultiplicity N T : ℝ)-1 := by linarith
  have hv := (actualCriticalReducedCommonForce_analyticAt hN hT).differentiableAt.hasDerivAt
  have hidentity : ∀ᶠ a : ℝ in nhds 0,
      2*Real.log ((criticalReducedEndpointWeight N T a+1)/actualCriticalReducedCommonForce hN hT a)+
        ((interiorCount T (actualPowerMinimizer N T 1) : ℝ)-1)*Real.log (1+1/actualCriticalReducedCommonForce hN hT a) = T-2*a :=
    (actualCriticalReduced_length_eventually hN hT hm hex).mono (fun _ h => h.symm)
  have hsolve := source_reduced_length_force_derivative hr (criticalReducedEndpointWeight_at_zero N T)
    (actualCriticalReducedCommonForce_at_zero hN hT hm hlength hex) (criticalReducedEndpointWeight_hasDerivAt_zero N T) hv
    (interiorCount T (actualPowerMinimizer N T 1)) hidentity
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hi := critical_firstPositive_isInterior_of_exists hN hT hex
  have hcount := actual_interior_point_count hN hcrit.1 hcrit.2 hi
  have hcountreal : 2*(criticalMultiplicity N T : ℝ)+(interiorCount T (actualPowerMinimizer N T 1) : ℝ) = ((N+1 : ℕ) : ℝ) := by
    exact_mod_cast hcount
  have hden : 2*((criticalMultiplicity N T : ℝ)-1)+(interiorCount T (actualPowerMinimizer N T 1) : ℝ)+1 =
      ((N+1 : ℕ) : ℝ)-1 := by linarith
  rwa [hden] at hsolve

theorem actualCriticalReducedCommonForce_hasDerivAt_zero {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T)
    (hex : ∃ k : Fin (N+1), 0 < actualPowerMinimizer N T 1 k ∧ actualPowerMinimizer N T 1 k < T) :
    HasDerivAt (actualCriticalReducedCommonForce hN hT)
      (2*((criticalMultiplicity N T : ℝ)-1)/(((N+1 : ℕ) : ℝ)-1)) 0 := by
  rw [← actualCriticalReducedCommonForce_derivative_at_zero hN hT hm hlength hex]
  exact (actualCriticalReducedCommonForce_analyticAt hN hT).differentiableAt.hasDerivAt

#print axioms actualCriticalReducedCommonForce_hasDerivAt_zero

run_cmd do
  for name in [``criticalReducedEndpointWeight_at_zero, ``criticalReducedEndpointWeight_hasDerivAt_zero,
      ``actualCriticalReducedCommonForce_derivative_at_zero, ``actualCriticalReducedCommonForce_hasDerivAt_zero] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_REDUCED_FORCE_DERIVATIVE_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

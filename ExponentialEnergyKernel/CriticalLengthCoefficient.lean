import ExponentialEnergyKernel.CriticalOuterScale
import ExponentialEnergyKernel.GeneralScalarLength

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Literal manuscript critical length, evaluated at the actual original multiplicity. -/
def sourceCriticalLength (N : ℕ) (T : ℝ) : ℝ :=
  (((N+1 : ℕ) : ℝ)-2*(criticalMultiplicity N T : ℝ)+1)*
    Real.log ((criticalMultiplicity N T : ℝ)/((criticalMultiplicity N T : ℝ)-1))

/-- The original critical length produces the true zero-rate Lambda, including p=0. -/
theorem criticalLambda_eq_of_original_critical_length {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T) :
    criticalLambda hN hT = (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1) := by
  classical
  have hcrit := actualPowerMinimizer_at_one_spec N (le_of_lt hT)
  have hmreal : (2 : ℝ) ≤ (criticalMultiplicity N T : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (criticalMultiplicity N T : ℝ) := by linarith
  have hv : 0 < (criticalMultiplicity N T : ℝ)-1 := by linarith
  unfold sourceCriticalLength at hlength
  by_cases hex : ∃ k : Fin (N+1), 0 < actualPowerMinimizer N T 1 k ∧ actualPowerMinimizer N T 1 k < T
  · have hi := critical_firstPositive_isInterior_of_exists hN hT hex
    have hcount := actual_interior_point_count hN hcrit.1 hcrit.2 hi
    have hcountreal : 2*(criticalMultiplicity N T : ℝ)+(interiorCount T (actualPowerMinimizer N T 1) : ℝ) = ((N+1 : ℕ) : ℝ) := by
      exact_mod_cast hcount
    have hratio : 1+1/((criticalMultiplicity N T : ℝ)-1) =
        (criticalMultiplicity N T : ℝ)/((criticalMultiplicity N T : ℝ)-1) := by
      field_simp [ne_of_gt hv]
      <;> ring
    have hscalar : scalarLength (criticalMultiplicity N T) (interiorCount T (actualPowerMinimizer N T 1))
        ((criticalMultiplicity N T : ℝ)-1) = T := by
      calc
        _ = ((interiorCount T (actualPowerMinimizer N T 1) : ℝ)+1)*
            Real.log ((criticalMultiplicity N T : ℝ)/((criticalMultiplicity N T : ℝ)-1)) := by
          rw [scalarLength_at_m_sub_one _ _ hm,hratio]
        _ = (((N+1 : ℕ) : ℝ)-2*(criticalMultiplicity N T : ℝ)+1)*
            Real.log ((criticalMultiplicity N T : ℝ)/((criticalMultiplicity N T : ℝ)-1)) := by
          congr 1
          linarith
        _ = T := hlength.symm
    have hforce := firstInterior_scalar_solution_unique hN hcrit.1 hcrit.2 hi hv hscalar
    unfold criticalLambda
    rw [if_pos hex,← hforce]
    ring
  · have hcount := minimizer_noInterior_even_count hN hT hcrit.1 hcrit.2 hex (criticalFirstPositiveIndex_spec hN hT).1
    have hcountreal : 2*(criticalMultiplicity N T : ℝ) = ((N+1 : ℕ) : ℝ) := by exact_mod_cast hcount
    have hcoef : ((N+1 : ℕ) : ℝ)-2*(criticalMultiplicity N T : ℝ)+1 = 1 := by linarith
    rw [hcoef,one_mul] at hlength
    have he : Real.exp (-T) = ((criticalMultiplicity N T : ℝ)-1)/(criticalMultiplicity N T : ℝ) := by
      calc
        _ = Real.exp (-Real.log ((criticalMultiplicity N T : ℝ)/((criticalMultiplicity N T : ℝ)-1))) :=
          congrArg (fun t : ℝ => Real.exp (-t)) hlength
        _ = _ := by rw [Real.exp_neg,Real.exp_log (div_pos hmpos hv),inv_div]
    unfold criticalLambda
    rw [if_neg hex,he]
    field_simp [ne_of_gt hmpos]
    <;> ring

/-- Actual critical outer zero layer from the original length condition, with no coefficient premise. -/
theorem actual_original_critical_outer_scales {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T) :
    Tendsto (actualCriticalOuterCoordinate hN hT) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) ∧
    Tendsto (fun q : ℝ => (actualCriticalOuterCoordinate hN hT q)^(q-1))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) ∧
    Tendsto (fun q : ℝ => (1-q)*Real.log (1/actualCriticalOuterCoordinate hN hT q))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hLambda := criticalLambda_eq_of_original_critical_length hN hT hm hlength
  exact ⟨actualCriticalOuterCoordinate_tendsto_zero hN hT,
    actualCriticalOuterCoordinate_inverse_power_tendsto_one hN hT hm hLambda,
    actualCriticalOuterCoordinate_log_rate_tendsto_zero hN hT hm hLambda⟩

#print axioms actual_original_critical_outer_scales

run_cmd do
  for name in [``criticalLambda_eq_of_original_critical_length, ``actual_original_critical_outer_scales] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "ACTUAL_CRITICAL_LENGTH_COEFFICIENT_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

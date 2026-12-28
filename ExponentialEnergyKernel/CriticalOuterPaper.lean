import ExponentialEnergyKernel.ActualCriticalNormalization

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- The displayed Theorem 5.1 coefficient with the original n=N+1. -/
def sourceCriticalOuterCoefficient (N : ℕ) (T : ℝ) : ℝ :=
  (criticalMultiplicity N T : ℝ)*(((N+1 : ℕ) : ℝ)-1)/
    ((2*(criticalMultiplicity N T : ℝ)-1)*(((N+1 : ℕ) : ℝ)+1))

theorem sourceCriticalOuterCoefficient_positive {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hm : 2 ≤ criticalMultiplicity N T) : 0 < sourceCriticalOuterCoefficient N T := by
  unfold sourceCriticalOuterCoefficient
  rw [← critical_source_coefficient hN hm]
  have hmreal : (2 : ℝ) ≤ (criticalMultiplicity N T : ℝ) := by exact_mod_cast hm
  exact div_pos (by linarith) (criticalResidualSlope_positive hN hm)

/-- The actual outer asymptotic equivalence is expressed by the literal source ratio tending to one. -/
theorem actualCritical_outer_asymptotic_ratio {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T) :
    Tendsto (fun q : ℝ => actualCriticalOuterCoordinate hN hT q/
      (sourceCriticalOuterCoefficient N T*(1-q)*Real.log (1/(1-q))))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  have hc := sourceCriticalOuterCoefficient_positive hN hm
  have hlim := (actualCritical_outer_source_normalization hN hT hm hlength).div
    (tendsto_const_nhds (x := sourceCriticalOuterCoefficient N T)) (ne_of_gt hc)
  change Tendsto (fun q : ℝ =>
    (actualCriticalOuterCoordinate hN hT q/((1-q)*Real.log (1/(1-q))))/sourceCriticalOuterCoefficient N T)
    (nhdsWithin 1 (Set.Iio 1)) (nhds (sourceCriticalOuterCoefficient N T/sourceCriticalOuterCoefficient N T)) at hlim
  rw [div_self (ne_of_gt hc)] at hlim
  convert hlim using 1
  ext q
  simp only [div_div]
  congr 1
  ring

/-- Every original inner point retains its exact positive source logarithmic rate. -/
theorem actualCritical_inner_positive_rates {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T)
    (j : Fin (N+1)) (hj : 0 < j) (hjm : j.val+1 < criticalMultiplicity N T) :
    0 < Real.log ((criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1)/
      (((j.val+1 : ℕ) : ℝ)*(j.val : ℝ))) ∧
    Tendsto (fun q : ℝ => -(1-q)*Real.log (actualPowerMinimizer N T q j))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (Real.log ((criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1)/
        (((j.val+1 : ℕ) : ℝ)*(j.val : ℝ))))) := by
  have hjnat : 0 < j.val := hj
  have hjreal : 0 < (j.val : ℝ) := by exact_mod_cast hjnat
  have hjmreal : (j.val : ℝ)+1 < (criticalMultiplicity N T : ℝ) := by exact_mod_cast hjm
  have hprod : ((j.val : ℝ)+1)*(j.val : ℝ) <
      (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1) := by
    have h1 := mul_lt_mul_of_pos_right hjmreal hjreal
    have h2 := mul_pos (show 0 < (criticalMultiplicity N T : ℝ) by linarith)
      (show 0 < (criticalMultiplicity N T : ℝ)-1-(j.val : ℝ) by linarith)
    nlinarith
  constructor
  · apply Real.log_pos
    apply (lt_div_iff₀ (by positivity : 0 < ((j.val+1 : ℕ) : ℝ)*(j.val : ℝ))).mpr
    simpa only [Nat.cast_add,Nat.cast_one,one_mul] using hprod
  · have hlim := actual_logarithmic_rate_tendsto hN hT 0 j hj (by omega)
    rw [criticalLambda_eq_of_original_critical_length hN hT hm hlength] at hlim
    apply hlim.congr'
    have hq0 : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q :=
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hq0] with q hq
    rw [actualPairDistance_from_zero hN hT hq]

/-- Complete literal Theorem 5.1: actual outer ratio and every inner positive exponential rate. -/
theorem critical_outer_paper {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hm : 2 ≤ criticalMultiplicity N T) (hlength : T = sourceCriticalLength N T) :
    Tendsto (fun q : ℝ => actualCriticalOuterCoordinate hN hT q/
      (sourceCriticalOuterCoefficient N T*(1-q)*Real.log (1/(1-q))))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) ∧
    (∀ j : Fin (N+1), 0 < j → j.val+1 < criticalMultiplicity N T →
      0 < Real.log ((criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1)/
        (((j.val+1 : ℕ) : ℝ)*(j.val : ℝ))) ∧
      Tendsto (fun q : ℝ => -(1-q)*Real.log (actualPowerMinimizer N T q j))
        (nhdsWithin 1 (Set.Iio 1))
        (nhds (Real.log ((criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1)/
          (((j.val+1 : ℕ) : ℝ)*(j.val : ℝ)))))) := by
  exact ⟨actualCritical_outer_asymptotic_ratio hN hT hm hlength,
    fun j hj hjm => actualCritical_inner_positive_rates hN hT hm hlength j hj hjm⟩

#print axioms critical_outer_paper

run_cmd do
  for name in [``sourceCriticalOuterCoefficient_positive, ``actualCritical_outer_asymptotic_ratio,
      ``actualCritical_inner_positive_rates, ``critical_outer_paper] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "CRITICAL_OUTER_PAPER_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap

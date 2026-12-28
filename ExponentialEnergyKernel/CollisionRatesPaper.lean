import ExponentialEnergyKernel.ActualConsecutiveRatios

namespace ExponentialEnergyKernel.GeneralGap

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

/-- Full literal Theorem 4.1 on original minima and actual critical Lambda, including both endpoint clusters. -/
theorem collision_rates_paper {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    (∀ q : ℝ, 0 < q → q < 1 →
      ∃! x : Fin (N+1) → ℝ, feasible T x ∧
        (∀ y : Fin (N+1) → ℝ, feasible T y → positionalPowerEnergy q x ≤ positionalPowerEnergy q y) ∧
        x 0 = 0 ∧ x (Fin.last N) = T ∧ StrictMono x ∧ ∀ i, x i+x i.rev = T) ∧
    (∀ i : Fin (N+1), Tendsto (fun q : ℝ => actualPowerMinimizer N T q i)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (actualPowerMinimizer N T 1 i))) ∧
    (2 ≤ criticalMultiplicity N T → ∀ i j : Fin (N+1), i < j → j.val < criticalMultiplicity N T →
      Tendsto (fun q : ℝ => -(1-q)*Real.log (actualPairDistance N T q i j))
        (nhdsWithin 1 (Set.Iio 1))
        (nhds (Real.log (criticalLambda hN hT/(((j.val+1 : ℕ) : ℝ)*(j.val : ℝ))))) ∧
      Tendsto (fun q : ℝ => -(1-q)*Real.log (actualPairDistance N T q j.rev i.rev))
        (nhdsWithin 1 (Set.Iio 1))
        (nhds (Real.log (criticalLambda hN hT/(((j.val+1 : ℕ) : ℝ)*(j.val : ℝ)))))) ∧
    (∀ r : Fin N, 1 ≤ r.val → r.succ.val < criticalMultiplicity N T →
      Tendsto (fun q : ℝ => actualPowerMinimizer N T q r.castSucc/actualPowerMinimizer N T q r.succ)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq hq1
    exact subcritical_configuration_paper hN hT hq hq1
  · exact actualPowerMinimizer_coordinate_tendsto hN hT
  · intro hm i j hij hj
    exact ⟨actual_logarithmic_rate_tendsto hN hT i j hij hj,
      actual_right_logarithmic_rate_tendsto hN hT i j hij hj⟩
  · exact actual_consecutive_ratio_tendsto_zero hN hT

/-- The source coefficient is identified with both original critical energy-force branches. -/
theorem collision_rates_with_literal_Lambda {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    criticalExternalForce N T = criticalLambda hN hT/(criticalMultiplicity N T : ℝ) ∧
      (criticalMultiplicity N T : ℝ)*((criticalMultiplicity N T : ℝ)-1) ≤ criticalLambda hN hT ∧
      (∀ i j : Fin (N+1), i < j → j.val < criticalMultiplicity N T →
        Tendsto (fun q : ℝ => -(1-q)*Real.log (actualPairDistance N T q i j))
          (nhdsWithin 1 (Set.Iio 1))
          (nhds (Real.log (criticalLambda hN hT/(((j.val+1 : ℕ) : ℝ)*(j.val : ℝ)))))) := by
  exact ⟨criticalExternalForce_eq_Lambda_div_m hN hT, criticalLambda_lower hN hT,
    fun i j hij hj => actual_logarithmic_rate_tendsto hN hT i j hij hj⟩

#print axioms collision_rates_paper
#print axioms collision_rates_with_literal_Lambda

run_cmd do
  for name in [``collision_rates_paper, ``collision_rates_with_literal_Lambda] do
    let axioms := (← Lean.collectAxioms name).toList
    for axiomName in axioms do
      unless axiomName ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "COLLISION_RATES_PAPER_ONLY=true ALLOWED_AXIOM_AUDIT_OK=true"

end
end ExponentialEnergyKernel.GeneralGap
